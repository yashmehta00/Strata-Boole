/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Execution
public import StrataBoole.Boole.Typing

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
structure StateTyped (program : Program) (locals : List VarDecl) (state : State)
    (procedure : Option Procedure) : Prop where
  locals : state.WF locals
  globals : state.globals.map VarDecl.ofEntry = program.globals
  snapshots : state.snapshots.map VarDecl.ofEntry =
    program.globals.filter (fun binding => (procedure.elim [] Procedure.modifiedGlobals).contains binding.name)

/-- Type the pending statements and the work suspended in each enclosing
frame. The label list contains precisely the blocks reachable by an exit
in the active procedure. -/
inductive StackTyped (program : Program) :
    (Option Procedure × List VarDecl) → List Statement → Option Control →
      (Option Procedure × List VarDecl) → List String → Prop where
  | empty : BlockTyped program locals pending procedure [] →
      StackTyped program (procedure, locals) pending none
        (procedure, pending.foldl localsAfter locals) []
  | block :
      saved <+: locals →
      BlockTyped program locals pending procedure (label.toList ++ labels) →
      StackTyped program (procedure, saved) rest stack finalScope labels →
      StackTyped program (procedure, locals) pending
        (some (.block label (saved.map VarDecl.name) rest stack)) finalScope (label.toList ++ labels)
  | returnTo :
      program.findProcedure? callee.name = some callee →
      BlockTyped program locals pending (some callee) [] →
      ((callerLocals.map VarDecl.ofEntry).map VarDecl.name).Nodup →
      callerSnapshots.map VarDecl.ofEntry =
        program.globals.filter (fun binding =>
          (caller.elim [] Procedure.modifiedGlobals).contains binding.name) →
      (∀ output ∈ outputs, ∃ sort, ⟨output.1, sort⟩ ∈ locals ∧
        Writable program (callerLocals.map VarDecl.ofEntry) output.2 sort caller) →
      StackTyped program (caller, callerLocals.map VarDecl.ofEntry) rest stack finalScope labels →
      StackTyped program (some callee, locals) pending
        (some (.returnTo callee.name callerLocals callerSnapshots outputs rest stack)) finalScope []

/-- A runtime store and its pending statements agree on the active scope.
The final scope describes normal completion. An exit must target a block
reachable within the current procedure. -/
def ConfigurationTyped (program : Program) (config : Configuration)
    (finalProcedure : Option Procedure) (finalLocals : List VarDecl) : Prop :=
  ∃ procedure locals, StateTyped program locals config.state procedure ∧
    match config.control with
    | .statements pending stack =>
      ∃ labels, StackTyped program (procedure, locals) pending stack (finalProcedure, finalLocals) labels
    | .exit target stack =>
      ∃ labels, target ∈ labels ∧
        StackTyped program (procedure, locals) [] stack (finalProcedure, finalLocals) labels
    | .failure _ => True
    | .block .. | .returnTo .. => False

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
