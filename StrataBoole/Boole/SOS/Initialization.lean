/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Execution
import all StrataBoole.Boole.SOS.Language
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.AST.BooleAST

/-! Program startup and execution from a selected verification entry. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.AST
open Strata.Boole.Semantics

inductive ProgramControl where
  | loading (remaining : List Command)
  | execution (control : Control)

structure ProgramConfiguration where
  control : ProgramControl
  state : State
  context : ExecutionContext

/-- Start with the source commands and build the state and lookups during loading. -/
def initialConfig (program : Program) : ProgramConfiguration :=
  ⟨.loading program.commands, {}, {}⟩

/-- The supplied state provides initial values for globals and the selected
procedure's inputs and outputs. Snapshots are captured at procedure entry. -/
inductive ProgramStep (entryName : String) (initial : State) :
    ProgramConfiguration → Trace → ProgramConfiguration → Prop where
  | global : initial.globals.lookup binding.name = some value → value.sort = binding.sort →
      ProgramStep entryName initial ⟨.loading (.global binding range :: rest), state, context⟩ []
        ⟨.loading rest, { state with globals := state.globals ++ [(binding.name, value)] }, context⟩
  -- Registration also passes over declarations with no runtime interpretation.
  | declaration :
      (match command with | .global .. | .block .. => False | _ => True) →
      ProgramStep entryName initial ⟨.loading (command :: rest), state, context⟩ []
        ⟨.loading rest, state, context.addCommand command⟩
  -- Enter only after loading all declarations. Schedule requires as assumptions.
  | enter : context.procedure entryName = some procedure → procedure.body = some body →
      initial.WF (procedure.inputs ++ procedure.outputs) →
      entry = ({ state with locals := initial.locals }).captureEntrySnapshots procedure.modifiedGlobals →
      ProgramStep entryName initial ⟨.loading [], state, context⟩ []
        ⟨.execution (.statements (checkedBody procedure body true) none), entry, context⟩
  -- Each statement transition uses the same completed lookups.
  | run {current next : Control} : Step ⟨current, state⟩ events ⟨next, final⟩ context →
      ProgramStep entryName initial ⟨.execution current, state, context⟩ events
        ⟨.execution next, final, context⟩

inductive ProgramSteps (entryName : String) (initial : State) :
    ProgramConfiguration → Trace → ProgramConfiguration → Prop where
  | refl : ProgramSteps entryName initial config [] config
  | tail : ProgramSteps entryName initial start prior middle →
      ProgramStep entryName initial middle emitted final →
      ProgramSteps entryName initial start (prior ++ emitted) final

/-- Loading and running preserve the context obtained by finishing registration. -/
private noncomputable def ProgramConfiguration.fullContext (config : ProgramConfiguration) : ExecutionContext :=
  match config.control with
  | .loading remaining => remaining.foldl ExecutionContext.addCommand config.context
  | .execution _ => config.context

private theorem ProgramStep.fullContext_eq (step : ProgramStep entryName initial before events after) :
    before.fullContext = after.fullContext := by
  cases step <;> rfl

private theorem ProgramSteps.fullContext_eq (run : ProgramSteps entryName initial start events final) :
    start.fullContext = final.fullContext := by
  induction run with
  | refl => rfl
  | tail _ step ih => exact ih.trans step.fullContext_eq

private theorem procedureAfterFold (commands : List Command) (context : ExecutionContext) (name : String) :
    (commands.foldl ExecutionContext.addCommand context).procedure name =
      (context.procedure name).orElse (fun _ =>
        commands.findSome? fun
          | .procedure p => if p.name == name then some p else none
          | _ => none) := by
  induction commands generalizing context with
  | nil => cases seen : context.procedure name <;> simp [List.findSome?, seen]
  | cons command rest ih =>
    simp only [List.foldl_cons, ih]
    cases command <;> simp [ExecutionContext.addCommand, List.findSome?]
    case procedure procedure =>
      cases context.procedure name <;> simp
      by_cases same : procedure.name = name <;> simp [same]

private theorem functionsAfterFold (commands : List Command) (context : ExecutionContext) :
    (commands.foldl ExecutionContext.addCommand context).functions =
      commands.foldl FunctionEnv.addCommand context.functions := by
  induction commands generalizing context with
  | nil => rfl
  | cons command rest ih =>
    simp only [List.foldl_cons, ih]
    cases command <;> rfl

/-- Once startup is complete, both lookups agree with the direct program context. -/
theorem ProgramSteps.loadedLookups {current : Control}
    (run : ProgramSteps entryName initial (initialConfig program) events
      ⟨.execution current, state, context⟩) :
    context.procedure = (ExecutionContext.ofProgram program).procedure ∧
      context.functions = (ExecutionContext.ofProgram program).functions := by
  have h : program.commands.foldl ExecutionContext.addCommand {} = context := run.fullContext_eq
  rw [← h]
  exact ⟨funext (procedureAfterFold program.commands {}), functionsAfterFold program.commands {}⟩

end Strata.Boole.SOS
