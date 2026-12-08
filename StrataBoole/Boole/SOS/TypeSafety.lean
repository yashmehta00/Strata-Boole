/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Semantics
public import StrataBoole.Boole.Typing

/-! Typing of runtime configurations.

The source rules in `Boole/Typing.lean` check AST nodes. A running
configuration also has a store and can contain pending sequences and scope
exits introduced by `Step`. The judgments here describe that runtime data
so progress and preservation can apply after any step.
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

/-- Type pending work with the labels it can exit to. The output scope
describes normal completion. -/
inductive ControlTyped (program : Program) :
    (Option Procedure × List VarDecl) → Control → (Option Procedure × List VarDecl) → List String → Prop where
  | statement : StatementTyped program locals statement procedure labels →
      ControlTyped program (procedure, locals) (.statement statement) (procedure, localsAfter locals statement) labels
  | statements : BlockTyped program locals statements procedure labels →
      ControlTyped program (procedure, locals) (.statements statements)
        (procedure, statements.foldl localsAfter locals) labels
  | seq : ControlTyped program scope inner (procedure, nextLocals) labels →
      BlockTyped program nextLocals rest procedure labels →
      ControlTyped program scope (.seq inner rest) (procedure, rest.foldl localsAfter nextLocals) labels
  | scope : ControlTyped program scope inner (innerProcedure, innerLocals) innerLabels →
      (∀ target state nextTarget final, (∀ name ∈ target, name ∈ innerLabels) →
        StateTyped program (target.elim innerLocals (fun _ => state.bindings)) state innerProcedure →
        onExit target state = .ok (nextTarget, final) →
        (∀ name ∈ nextTarget, name ∈ labels) ∧ StateTyped program finalLocals final finalProcedure) →
      ControlTyped program scope (.scopeWith onExit inner) (finalProcedure, finalLocals) labels
  | terminal : ControlTyped program scope .terminal scope labels
  | exit : target ∈ labels → ControlTyped program scope (.terminal (some target)) finalScope labels
  | assertionFailure : ControlTyped program scope (.assertion_failure expression label) finalScope labels
  | error : ControlTyped program scope (.error reason) finalScope labels

/-- The store and the pending control agree on the active procedure and
local declarations. The exit indices apply to normal completion. -/
def ConfigurationTyped (program : Program) (config : Configuration)
    (finalProcedure : Option Procedure) (finalLocals : List VarDecl) : Prop :=
  ∃ procedure locals, StateTyped program locals config.state procedure ∧
    ControlTyped program (procedure, locals) config.control (finalProcedure, finalLocals) []

/-- A well-typed configuration in a well-formed program has progress along
every finite execution. Assertion failures and explicit errors are outcomes. -/
def ProgressStatement : Prop :=
  ∀ (program : Program) config finalProcedure finalLocals,
    ProgramWellFormed program →
    ConfigurationTyped program config finalProcedure finalLocals →
    Progress config (ExecutionContext.ofProgram program)

/-- A step preserves configuration typing and its expected normal-exit scope. -/
def PreservationStatement : Prop :=
  ∀ (program : Program) before events after finalProcedure finalLocals,
    ProgramWellFormed program →
    ConfigurationTyped program before finalProcedure finalLocals →
    Step before events after (ExecutionContext.ofProgram program) →
    ConfigurationTyped program after finalProcedure finalLocals

end Strata.Boole.SOS
