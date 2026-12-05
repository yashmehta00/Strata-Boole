/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Language

/-! Relational, event-producing small steps for source statements. Assertions
and assumptions capture conditions. A false assertion stops execution. Loops
have no fuel or fabricated result for divergence. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open StrataDDM

/-- What must be remembered to interpret a check after subsequent updates.
Builtin meanings are fixed; this snapshot needs no runtime or interpretation. -/
structure Condition where
  state : State
  expression : Boole.Expr
  label : Option String

inductive Event where
  | assert (condition : Condition)
  | assume (condition : Condition)

abbrev Trace := List Event

/-- The current statement, pending work, or outcome of execution. -/
inductive Control where
  | statement (statement : Statement)
  | statements (statements : List Statement)
  | terminal
  | assertion_failure (expression : Boole.Expr) (label : Option String)
  | error (reason : RuntimeError)
  | scope (entryNames : List String) (inner : Control)
  | seq (inner : Control) (rest : List Statement)

structure Configuration where
  control : Control
  state : State

/-- Keep the enclosing frame after an inner step. Failure discards the frame. -/
def Control.withContext (next : Control) (wrap : Control → Control) : Control :=
  match next with
  | .assertion_failure .. | .error _ => next
  | _ => wrap next

def Control.scoped (state : State) (statements : List Statement) : Control :=
  .scope state.names (.statements statements)

/-- Begin a procedure body with the parameters and outputs already in scope. -/
def entryConfig (body : List Statement) (state : State) : Configuration :=
  ⟨.scoped state body, state⟩

inductive Step : Configuration → Trace → Configuration → Prop where
  -- Sequencing and lexical scope
  | nil : Step ⟨.statements [], state⟩ [] ⟨.terminal, state⟩
  | cons : Step ⟨.statements (first :: rest), state⟩ []
      ⟨.seq (.statement first) rest, state⟩
  | seqStep : Step ⟨inner, state⟩ events ⟨next, state'⟩ →
      Step ⟨.seq inner rest, state⟩ events ⟨next.withContext (.seq · rest), state'⟩
  | seqDone : Step ⟨.seq .terminal rest, state⟩ [] ⟨.statements rest, state⟩
  | scopeStep : Step ⟨inner, state⟩ events ⟨next, state'⟩ →
      Step ⟨.scope entryNames inner, state⟩ events ⟨next.withContext (.scope entryNames), state'⟩
  | scopeDone : Step ⟨.scope entryNames .terminal, state⟩ []
      ⟨.terminal, state.leaveScope entryNames⟩

  -- Local variables
  | declare :
      (
        -- The name is fresh.
        state.lookup (.local binding.name) = none ∧
        -- Choose any value of the declared sort.
        value.sort = binding.sort
      ) →
      Step ⟨.statement (.declare binding), state⟩ [] ⟨.terminal, state.declare binding.name value⟩

  | initialize {next : Configuration} :
      (
        -- The name is fresh.
        state.lookup (.local binding.name) = none ∧
        (
          (∃ value,
            -- Evaluate the initializer at the declared sort.
            EvalExpr state rhs value ∧
            value.sort = binding.sort ∧
            -- Add the initialized local and finish.
            next = ⟨.terminal, state.declare binding.name value⟩)
          ∨
          (∃ reason,
            -- An initializer error ends the step with the original state.
            EvalExprError state rhs reason ∧
            next = ⟨.error reason, state⟩)
        )
      ) →
      Step ⟨.statement (.initialize binding rhs), state⟩ [] next

  | assign {next : Configuration} :
      (
        -- The target already has a value.
        state.lookup target = some previous ∧
        (
          (∃ value,
            -- Evaluate the right-hand side.
            EvalExpr state rhs value ∧
            -- Preserve the target's sort.
            value.sort = previous.sort ∧
            -- Write the value and finish the assignment.
            next = ⟨.terminal, state.update target value⟩)
          ∨
          (∃ reason,
            -- Evaluating the right-hand side produces an error.
            EvalExprError state rhs reason ∧
            -- Stop with the original state.
            next = ⟨.error reason, state⟩)
        )
      ) →
      Step ⟨.statement (.assign target rhs), state⟩ [] next

  -- Assertions and assumptions
  | assert {events : Trace} {next : Configuration} :
      (
        (
          -- Record the check when its expression evaluates to a Boolean.
          events = [.assert ⟨state, expr, label⟩] ∧
          (
            -- A true assertion finishes normally.
            (EvalExpr state expr (.bool true) ∧ next = ⟨.terminal, state⟩)
            ∨
            -- A false assertion stops execution.
            (EvalExpr state expr (.bool false) ∧ next = ⟨.assertion_failure expr label, state⟩)
          )
        )
        ∨
        (∃ reason,
          -- An evaluation error stops before recording an assertion.
          EvalExprError state expr reason ∧
          events = [] ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.assert expr label), state⟩ events next

  | assume {events : Trace} {next : Configuration} :
      (
        (∃ result : Bool,
          -- Either Boolean result records the assumption and finishes.
          EvalExpr state expr (.bool result) ∧
          events = [.assume ⟨state, expr, label⟩] ∧
          next = ⟨.terminal, state⟩)
        ∨
        (∃ reason,
          -- An evaluation error stops before recording an assumption.
          EvalExprError state expr reason ∧
          events = [] ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.assume expr label), state⟩ events next

  -- Branches, loops, and blocks
  | branch {next : Configuration} :
      (
        (
          -- A true guard enters the then branch.
          EvalGuard state guardExpr (.ok true) ∧
          next = ⟨.scoped state yes, state⟩
        )
        ∨
        (
          -- A false guard enters the else branch.
          EvalGuard state guardExpr (.ok false) ∧
          next = ⟨.scoped state no, state⟩
        )
        ∨
        (∃ reason,
          -- A guard error stops before entering either branch.
          EvalGuard state guardExpr (.error reason) ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.branch guardExpr yes no), state⟩ [] next

  | loop {next : Configuration} :
      (
        (
          -- A true guard runs the scoped body before testing the loop again.
          EvalGuard state guardExpr (.ok true) ∧
          next = ⟨.seq (.scoped state body) [.loop guardExpr body], state⟩
        )
        ∨
        (
          -- A false guard finishes the loop.
          EvalGuard state guardExpr (.ok false) ∧
          next = ⟨.terminal, state⟩
        )
        ∨
        (∃ reason,
          -- A guard error stops before entering the body.
          EvalGuard state guardExpr (.error reason) ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.loop guardExpr body), state⟩ [] next

  -- Enter the block with the current locals in scope.
  | block : Step ⟨.statement (.block body), state⟩ [] ⟨.scoped state body, state⟩

/-- Every finite prefix, including the empty prefix and unfinished executions. -/
inductive Steps : Configuration → Trace → Configuration → Prop where
  | refl : Steps config [] config
  | tail : Steps start prior middle → Step middle emitted final →
      Steps start (prior ++ emitted) final

private theorem Step.assertionFailure {before after : Configuration} {events : Trace}
    (step : Step before events after) {expr : Boole.Expr} {label : Option String}
    (failed : after.control = .assertion_failure expr label) :
    events = [.assert ⟨after.state, expr, label⟩] ∧
      EvalExpr after.state expr (.bool false) := by
  induction step <;> try simp_all [Control.scoped]
  case seqStep _ _ _ next _ _ _ _ =>
    cases next <;> simp_all [Control.withContext]
  case scopeStep _ _ _ next _ _ _ _ =>
    cases next <;> simp_all [Control.withContext]
  case «initialize» =>
    rename_i premises
    rcases premises.2 with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed
  case assign =>
    rename_i premises
    rcases premises.2 with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed
  case assert =>
    rename_i premises
    rcases premises with ⟨rfl, outcome⟩ | ⟨_, _, rfl, rfl⟩
    · rcases outcome with ⟨_, rfl⟩ | ⟨evaluated, rfl⟩ <;> simp_all
    · simp at failed
  case assume =>
    rename_i premises
    rcases premises with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp at failed
  case branch =>
    rename_i premises
    rcases premises with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed
  case loop =>
    rename_i premises
    rcases premises with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed

/-- A procedure body that stops on a false assertion ends its trace with that check. -/
theorem Steps.entryAssertionFailureTrace {body : List Statement} {state : State}
    {events : Trace} {condition : Condition}
    (run : Steps (entryConfig body state) events
      ⟨.assertion_failure condition.expression condition.label, condition.state⟩) :
    ∃ prior, events = prior ++ [.assert condition] ∧
      EvalExpr condition.state condition.expression (.bool false) := by
  cases run with
  | tail _ last =>
    obtain ⟨rfl, evaluated⟩ := last.assertionFailure rfl
    exact ⟨_, rfl, evaluated⟩

def Condition.Holds (condition : Condition) : Prop :=
  EvalExpr condition.state condition.expression (.bool true)

/-- Assertions remain obligations even if a later assumption is false. -/
def AssertionsValid : Trace → Prop
  | [] => True
  | .assert condition :: rest => condition.Holds ∧ AssertionsValid rest
  | .assume condition :: rest => condition.Holds → AssertionsValid rest

def AssertionSafe (start : Configuration) : Prop :=
  ∀ events final, Steps start events final → AssertionsValid events

/-- Feasibility of the explicit assumptions along a raw execution. -/
def AssumptionsHold : Trace → Prop
  | [] => True
  | .assume condition :: rest => condition.Holds ∧ AssumptionsHold rest
  | .assert _ :: rest => AssumptionsHold rest

/-- Runtime errors are unreachable on executions admitted by their assumptions. -/
def RuntimeSafe (start : Configuration) : Prop :=
  ∀ events reason state, Steps start events ⟨.error reason, state⟩ → ¬ AssumptionsHold events

/-- Both assertion obligations and absence of feasible runtime errors. -/
def Safe (start : Configuration) : Prop := AssertionSafe start ∧ RuntimeSafe start

/-- Reachable configurations finish normally, fail a check, or have a next step. -/
def Progress (start : Configuration) : Prop :=
  ∀ events config, Steps start events config →
    match config.control with
    | .terminal | .assertion_failure .. | .error _ => True
    | _ => ∃ emitted next, Step config emitted next

end Strata.Boole.SOS
