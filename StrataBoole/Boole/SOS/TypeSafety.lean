/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Execution
public import StrataBoole.Boole.Typing
public import StrataBoole.Boole.Expr
import all StrataBoole.Boole.SOS.Execution
import all StrataBoole.Boole.Typing
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Values

/-! Typing of runtime configurations.

The source rules in `Boole/Typing.lean` check AST nodes. A running
configuration also has a store and a stack of suspended block and call
continuations. The judgments here describe that runtime data so progress
and preservation can apply after any step.
-/

public section
namespace Strata.Boole.SOS

open Strata.Boole.AST
open Strata.Boole.Semantics
open Strata.Boole.Typing

/-- Runtime bindings agree with the declared local and global types.
The active procedure determines which globals have entry snapshots. -/
structure StateTyped (program : Program) (locals : List Binding) (state : State)
    (procedure : Option Procedure) : Prop where
  locals : state.WF locals
  globals : state.globals.map Binding.ofEntry = program.globals
  snapshots : state.snapshots.map Binding.ofEntry =
    program.globals.filter (fun binding => (procedure.elim [] Procedure.modifiedGlobals).contains binding.name)

/-- Taking snapshots at entry preserves the types and order of global slots. -/
theorem StateTyped.entry {program : Program} {procedure : Procedure} {initial : State}
    (locals : initial.WF (procedure.inputs ++ procedure.outputs))
    (globals : initial.globals.map Binding.ofEntry = program.globals) :
    StateTyped program (procedure.inputs ++ procedure.outputs)
      (initial.captureEntrySnapshots procedure.modifiedGlobals) (some procedure) := by
  refine ⟨locals, globals, ?_⟩
  rw [← globals, List.filter_map]
  rfl

-- A declaration determines the first matching slot when names are unique.
private theorem lookup_declared {store : Store} {name : String} {t : ValueType}
    (unique : ((store.map Binding.ofEntry).map Binding.name).Nodup)
    (declared : ⟨name, t.toTypeExpr⟩ ∈ store.map Binding.ofEntry) :
    ∃ x : t.Carrier, store.lookup name = some ⟨t, x⟩ := by
  induction store with
  | nil => simp at declared
  | cons entry rest ih =>
    obtain ⟨key, ⟨a, x⟩⟩ := entry
    rw [List.map_cons, List.mem_cons] at declared
    rw [List.map_cons, List.map_cons, List.nodup_cons] at unique
    rcases declared with eq | mem
    · obtain ⟨rfl, types⟩ := Binding.mk.inj eq
      obtain rfl := ValueType.toTypeExpr_injective types
      exact ⟨x, by simp [Store.lookup]⟩
    · have ne : key ≠ name := by
        rintro rfl
        exact unique.1 (List.mem_map.mpr ⟨_, mem, rfl⟩)
      obtain ⟨v, found⟩ := ih unique.2 mem
      exact ⟨v, by simpa [Store.lookup, ne] using found⟩

/-- A variable declared in the current procedure scope reads successfully
at its declared type. No whole-program preservation assumption is needed. -/
theorem StateTyped.read {program : Program} {locals state procedure ref info} {t : ValueType}
    (wf : ProgramWellFormed program) (env : StateTyped program locals state procedure)
    (typed : ExprTyped (program.exprScope locals) (.variable ref info) t.toTypeExpr) :
    ∃ x, Typed.Expression.read t ref state = .ok x := by
  have lookup : ∃ x : t.Carrier, state.lookup ref = some ⟨t, x⟩ := by
    cases ref with
    | «local» name =>
      apply lookup_declared
      · change (state.bindings.map Binding.name).Nodup
        rw [env.locals.2]
        exact env.locals.1
      · change _ ∈ state.bindings
        rw [env.locals.2]
        exact typed.2
    | «global» name =>
      apply lookup_declared
      · rw [env.globals]; exact wf.globalNames
      · rw [env.globals]; exact typed.2
  obtain ⟨v, found⟩ := lookup
  exact ⟨v, by simp [Typed.Expression.read, found]; rfl⟩

/-- Successful evaluation in a typed state has the declared result type.
Partial operations can still report a runtime error. -/
def ExpressionTypeSoundnessStatement : Prop :=
  ∀ {program : Program} {locals state procedure expr sort value},
    ProgramWellFormed program →
    StateTyped program locals state procedure →
    ExprTyped (program.exprScope locals) expr sort →
    EvalExpr state expr value (ExecutionContext.ofProgram program).functions →
    interpretType sort = some value.sort

/-- Type errors, missing names and unsupported operations are distinct from
domain errors. This stronger goal is for programs with executable definitions. -/
def ExpressionErrorStatement (program : Program) (expr : Expr) : Prop :=
  ∀ {locals state procedure sort reason},
    ProgramWellFormed program →
    StateTyped program locals state procedure →
    ExprTyped (program.exprScope locals) expr sort →
    EvalExprError state expr reason (ExecutionContext.ofProgram program).functions →
    reason = .divisionByZero ∨ reason = .emptyOption ∨ ∃ name, reason = .functionPrecondition name

/-- Type the pending statements and the work suspended in each enclosing
frame. The label list contains precisely the blocks reachable by an exit
in the active procedure. -/
inductive StackTyped (program : Program) :
    (Option Procedure × List Binding) → List Statement → Option Control →
      (Option Procedure × List Binding) → List String → Prop where
  | empty : BlockTyped program locals pending procedure [] →
      StackTyped program (procedure, locals) pending none
        (procedure, pending.foldl localsAfter locals) []
  | block :
      saved <+: locals →
      BlockTyped program locals pending procedure (label.toList ++ labels) →
      StackTyped program (procedure, saved) rest stack finalScope labels →
      StackTyped program (procedure, locals) pending
        (some (.block label (saved.map Binding.name) rest stack)) finalScope (label.toList ++ labels)
  | returnTo :
      program.findProcedure? callee.name = some callee →
      BlockTyped program locals pending (some callee) [] →
      ((callerLocals.map Binding.ofEntry).map Binding.name).Nodup →
      callerSnapshots.map Binding.ofEntry =
        program.globals.filter (fun binding =>
          (caller.elim [] Procedure.modifiedGlobals).contains binding.name) →
      (∀ output ∈ outputs, ∃ sort, ⟨output.1, sort⟩ ∈ locals ∧
        Writable program (callerLocals.map Binding.ofEntry) output.2 sort caller) →
      StackTyped program (caller, callerLocals.map Binding.ofEntry) rest stack finalScope labels →
      StackTyped program (some callee, locals) pending
        (some (.returnTo callee.name callerLocals callerSnapshots outputs rest stack)) finalScope []

/-- A runtime store and its pending statements agree on the active scope.
The final scope describes normal completion. An exit must target a block
reachable within the current procedure. -/
def ConfigurationTyped (program : Program) (config : Configuration)
    (finalProcedure : Option Procedure) (finalLocals : List Binding) : Prop :=
  ∃ procedure locals, StateTyped program locals config.state procedure ∧
    match config.control with
    | .statements pending stack =>
      ∃ labels, StackTyped program (procedure, locals) pending stack (finalProcedure, finalLocals) labels
    | .exit target stack =>
      ∃ labels, target ∈ labels ∧
        StackTyped program (procedure, locals) [] stack (finalProcedure, finalLocals) labels
    | .failure _ => True
    | .block .. | .returnTo .. => False

/-- The body entry used by MeetsContract has the procedure label in scope
and restores its inputs and outputs on return. -/
theorem ConfigurationTyped.bodyEntry {program : Program} {procedure : Procedure}
    {initial : State} {body : List Statement}
    (wf : ProcedureWellFormed program procedure) (implemented : procedure.body = some body)
    (locals : initial.WF (procedure.inputs ++ procedure.outputs))
    (globals : initial.globals.map Binding.ofEntry = program.globals) :
    ConfigurationTyped program
      (entryConfig body (initial.captureEntrySnapshots procedure.modifiedGlobals) (some procedure.name))
      (some procedure) (procedure.inputs ++ procedure.outputs) := by
  obtain ⟨stmts, eq, typed⟩ := wf.body
  cases Option.some.inj (eq.symm.trans implemented)
  refine ⟨_, _, StateTyped.entry locals globals, [procedure.name], ?_⟩
  have names : initial.names = (procedure.inputs ++ procedure.outputs).map Binding.name := by
    rw [← locals.2]
    simp [State.names, State.bindings, List.map_map, Binding.ofEntry, Function.comp_def]
  change StackTyped _ _ _ (some (.block _ initial.names [] none)) _ _
  rw [names]
  exact .block (List.prefix_refl _) typed (.empty (by simp [BlockTyped]))

/-- The first statement configuration after loading includes the contract
checks. Its body block restores exactly the parameter and output bindings. -/
def EntryTypingStatement : Prop :=
  ∀ {program : Program} {name procedure body} {initial : State},
    ProgramWellFormed program →
    program.findProcedure? name = some procedure →
    procedure.body = some body →
    initial.WF (procedure.inputs ++ procedure.outputs) →
    initial.globals.map Binding.ofEntry = program.globals →
    ConfigurationTyped program
      ⟨.statements (checkedBody procedure body true) none,
        initial.captureEntrySnapshots procedure.modifiedGlobals⟩
      (some procedure) (procedure.inputs ++ procedure.outputs)

/-- A typed runtime configuration is finished or can take a step. -/
def ProgressStatement : Prop :=
  ∀ (program : Program) config finalProcedure finalLocals,
    ProgramWellFormed program →
    ConfigurationTyped program config finalProcedure finalLocals →
    Progress config (ExecutionContext.ofProgram program)

/-- One step preserves configuration typing. The final-scope parameters stay
fixed so normal completion still has the originally expected procedure and locals. -/
def PreservationStatement : Prop :=
  ∀ (program : Program) before events after finalProcedure finalLocals,
    ProgramWellFormed program →
    ConfigurationTyped program before finalProcedure finalLocals →
    Step before events after (ExecutionContext.ofProgram program) →
    ConfigurationTyped program after finalProcedure finalLocals

end Strata.Boole.SOS
