/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Execution

/-! Partial correctness of Boole procedure bodies under their source contracts.

Here the contract supplies the starting assumptions and the obligations on
return. The executions in between use the ordinary body steps.
-/

public section
namespace Strata.Boole.SOS
open Strata.Boole.AST
open Strata.Boole.Semantics

/-- The implementation may assume every precondition, including `free requires`. -/
def RequiresHold (procedure : Procedure) (entry : State)
    (functions : FunctionEnv := fun _ => none) : Prop :=
  ∀ clause ∈ procedure.specs,
    match clause with
    | .requires condition _ _ _ => EvalExpr entry condition (.bool true) functions
    | _ => True

/-- Normal returns must establish each non-free postcondition. `old` is read
through the entry snapshots carried by the final state. -/
def EnsuresHold (procedure : Procedure) (final : State)
    (functions : FunctionEnv := fun _ => none) : Prop :=
  ∀ clause ∈ procedure.specs,
    match clause with
    | .ensures condition _ false _ => EvalExpr final condition (.bool true) functions
    | _ => True

/-- A well-formed procedure implementation meets its contract when every typed
entry satisfying `requires` is safe and every feasible normal return satisfies
`ensures` and preserves globals outside `modifies`. Output bindings start with
arbitrary values of their declared types. A declaration without a body has no
implementation to certify. -/
def MeetsContract (globals : List VarDecl) (procedure : Procedure)
    (context : ExecutionContext := {}) : Prop :=
  ∃ body, procedure.body = some body ∧
    ∀ initial : State,
      initial.WF (procedure.inputs ++ procedure.outputs) →
      (globals.map VarDecl.name).Nodup →
      initial.globals.map VarDecl.ofEntry = globals →
      let modified := procedure.modifiedGlobals
      let entry := initial.captureEntrySnapshots modified
      RequiresHold procedure entry context.functions →
        Safe (entryConfig body entry (some procedure.name)) context ∧
        ∀ trace final, Steps (entryConfig body entry (some procedure.name)) trace ⟨.statements [] none, final⟩ context →
          AssumptionsHold trace context.functions →
          EnsuresHold procedure final context.functions ∧
          ∀ name, name ∉ modified → final.globals.lookup name = entry.globals.lookup name

end Strata.Boole.SOS
