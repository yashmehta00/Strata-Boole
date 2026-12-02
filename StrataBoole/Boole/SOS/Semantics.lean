/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Language

/-! Relational, event-producing small steps for the source fragment. Assertions
and assumptions capture conditions; their ordered interpretation is separate
from execution. Loops have no fuel or fabricated result for divergence. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open StrataDDM

/-- One local declaration. Multiple-name declarations require separate scope
analysis of the actual lowering and remain outside this fragment. -/
def localDeclaration : BooleDDM.DeclList SourceRange → Option VarDecl
  | .declAtom _ (.bind_mk _ name _ ty) =>
      (sourceSort ty).map fun sort => ⟨name.val, sort⟩
  | _ => none

def Block.statements : Block → List Statement
  | .block _ statements => statements.val.toList

def elseStatements : BooleDDM.Else SourceRange → List Statement
  | .else0 _ => []
  | .else1 _ body => Block.statements body

def GuardInFragment : BooleDDM.ExprOrNondet SourceRange → Prop
  | .condDet _ e => ExprInFragment e
  | .condNondet _ => True

def MeasureInFragment : Option (BooleDDM.Measure SourceRange) → Prop
  | none => True
  | some (.measure_mk _ e) => ExprInFragment e

def InvariantsInFragment : BooleDDM.Invariants SourceRange → Prop
  | .nilInvariants _ => True
  | .consInvariants _ _ e rest => ExprInFragment e ∧ InvariantsInFragment rest

/-- The command fragment is a restriction of the real AST, not a new language.
Block/else support is expressed by quantifying over the existing statement lists. -/
inductive StatementInFragment : Statement → Prop where
  | declare : localDeclaration ds = some binding → StatementInFragment (.varStatement r ann ds)
  | initialize : sourceSort ty = some sort → ExprInFragment e →
      StatementInFragment (.initStatement r ann ty name e)
  | assign : ExprInFragment e →
      StatementInFragment (.assign r ann ty (.lhsIdent lr name) e)
  | assert : ExprInFragment e → StatementInFragment (.assert r ann label e)
  | assume : ExprInFragment e → StatementInFragment (.assume r ann label e)
  | branch : GuardInFragment g →
      (∀ s ∈ Block.statements yes, StatementInFragment s) →
      (∀ s ∈ elseStatements no, StatementInFragment s) →
      StatementInFragment (.if_statement r ann g yes no)
  | loop : GuardInFragment g → MeasureInFragment decr.val → InvariantsInFragment invs →
      (∀ s ∈ Block.statements body, StatementInFragment s) →
      StatementInFragment (.while_statement r ann g decr invs body)
  | block : (∀ s ∈ Block.statements body, StatementInFragment s) →
      StatementInFragment (.block_statement r ann name body)

def BlockInFragment (body : Block) : Prop :=
  ∀ s ∈ Block.statements body, StatementInFragment s

/-- A predicate, not an execution function: either Boolean is permitted for `*`. -/
def EvalGuard (state : State) :
    BooleDDM.ExprOrNondet SourceRange → Bool → Prop
  | .condDet _ e, b => EvalExpr state e (.bool b)
  | .condNondet _, _ => True

/-- What must be remembered to interpret a check after subsequent updates.
Builtin meanings are fixed; this snapshot needs no runtime or interpretation. -/
structure Condition where
  state : State
  expression : Boole.Expr
  label : Option String

def sourceLabel (label : Option (BooleDDM.Label SourceRange)) : Option String :=
  label.map fun | .label _ name => name.val

inductive Event where
  | assert (condition : Condition)
  | assume (condition : Condition)

abbrev Trace := List Event

/-- Configurations contain actual source statements and their pending work.
There are no call/return or global-state rules in this first fragment. -/
inductive Config where
  | statement (statement : Statement) (state : State)
  | statements (statements : List Statement) (state : State)
  | terminal (state : State)
  | scope (entryNames : List String) (inner : Config)
  | seq (inner : Config) (rest : List Statement)

/-- Begin a procedure/block body with a scope boundary, so locals do not become
part of the procedure's result. Parameters and output bindings are already present. -/
def entryConfig (body : Block) (state : State) : Config :=
  .scope state.names (.statements (Block.statements body) state)

/-- The operative state, including while inside sequencing and scope contexts. -/
def Config.state : Config → State
  | .statement _ state | .statements _ state | .terminal state => state
  | .scope _ inner | .seq inner _ => inner.state

inductive Step : Config → Trace → Config → Prop where
  | nil : Step (.statements [] state) [] (.terminal state)
  | cons : Step (.statements (s :: rest) state) []
      (.seq (.statement s state) rest)
  | seqStep : Step inner events next →
      Step (.seq inner rest) events (.seq next rest)
  | seqDone : Step (.seq (.terminal state) rest) [] (.statements rest state)
  | scopeStep : Step inner events next →
      Step (.scope entryNames inner) events (.scope entryNames next)
  | scopeDone : Step (.scope entryNames (.terminal state)) []
      (.terminal (state.leaveScope entryNames))
  | declare : localDeclaration ds = some binding → state.lookup binding.name = none →
      value.sort = binding.sort →
      Step (.statement (.varStatement r ann ds) state) []
        (.terminal (state.declare binding.name value))
  | initialize : sourceSort ty = some sort → state.lookup name.val = none →
      EvalExpr state e value → value.sort = sort →
      Step (.statement (.initStatement r ann ty name e) state) []
        (.terminal (state.declare name.val value))
  | assign : state.lookup name.val = some previous → EvalExpr state e value →
      previous.sort = value.sort →
      Step (.statement (.assign r ann ty (.lhsIdent lr name) e) state) []
        (.terminal (state.update name.val value))
  | assert : Step (.statement (.assert r ann label e) state)
      [.assert ⟨state, e, sourceLabel label.val⟩] (.terminal state)
  | assume : Step (.statement (.assume r ann label e) state)
      [.assume ⟨state, e, sourceLabel label.val⟩] (.terminal state)
  | branchTrue : EvalGuard state g true →
      Step (.statement (.if_statement r ann g yes no) state) []
        (.scope state.names (.statements (Block.statements yes) state))
  | branchFalse : EvalGuard state g false →
      Step (.statement (.if_statement r ann g yes no) state) []
        (.scope state.names (.statements (elseStatements no) state))
  | loopTrue : EvalGuard state g true →
      Step (.statement (.while_statement r ann g decr invs body) state) []
        (.seq (.scope state.names (.statements (Block.statements body) state))
          [.while_statement r ann g decr invs body])
  | loopFalse : EvalGuard state g false →
      Step (.statement (.while_statement r ann g decr invs body) state) []
        (.terminal state)
  | block : Step (.statement (.block_statement r ann name body) state) []
      (.scope state.names (.statements (Block.statements body) state))

/-- Every finite prefix, including the empty prefix and unfinished executions. -/
inductive Steps : Config → Trace → Config → Prop where
  | refl : Steps config [] config
  | tail : Steps start prior middle → Step middle emitted final →
      Steps start (prior ++ emitted) final

def Condition.Holds (condition : Condition) : Prop :=
  EvalExpr condition.state condition.expression (.bool true)

/-- Assertions remain obligations even if a later assumption is false. -/
def AssertionsValid : Trace → Prop
  | [] => True
  | .assert condition :: rest => condition.Holds ∧ AssertionsValid rest
  | .assume condition :: rest => condition.Holds → AssertionsValid rest

def AssertionSafe (start : Config) : Prop :=
  ∀ events final, Steps start events final → AssertionsValid events

/-- Reachable source configurations finish normally or have a next step. -/
def Progress (start : Config) : Prop :=
  ∀ events config, Steps start events config →
    (∃ state, config = .terminal state) ∨ ∃ emitted next, Step config emitted next

end Strata.Boole.SOS
