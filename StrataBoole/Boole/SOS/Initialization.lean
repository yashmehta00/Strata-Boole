/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Execution
public import StrataBoole.Boole.Typing
import all StrataBoole.Boole.Typing
import all StrataBoole.Boole.State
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
  | global : initial.globals.lookup binding.name = some value → value.sort.toTypeExpr = binding.type →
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

private theorem lookupOfMem {store : Store} {name : String} {value : Value}
    (unique : (store.map Prod.fst).Nodup) (mem : (name, value) ∈ store) :
    store.lookup name = some value := by
  induction store with
  | nil => contradiction
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | later
    · simp [Store.lookup]
    · have ne : head.1 ≠ name := fun eq =>
        unique.1 (eq.symm ▸ List.mem_map.mpr ⟨(name, value), later, rfl⟩)
      simpa [Store.lookup, ne] using ih unique.2 later

/-- Load the declarations in order, consuming exactly the supplied globals.
A top-level executable block has no loading rule. -/
private theorem loadCommands {initial : State} {name : String}
    (unique : (initial.globals.map Prod.fst).Nodup)
    (commands : List Command) (remaining : Store) (current : ProgramConfiguration)
    (loaded : Store) (ctx : ExecutionContext)
    (decls : ∀ cmd ∈ commands, match cmd with | .block .. => False | _ => True)
    (types : remaining.map Binding.ofEntry = AST.Program.globals { commands })
    (split : loaded ++ remaining = initial.globals)
    (run : ProgramSteps name initial current []
      ⟨.loading commands, { globals := loaded }, ctx⟩) :
    ProgramSteps name initial current []
      ⟨.loading [], { globals := initial.globals }, commands.foldl ExecutionContext.addCommand ctx⟩ := by
  induction commands generalizing remaining loaded ctx with
  | nil =>
    simp [AST.Program.globals] at types
    subst remaining
    simp at split
    exact split ▸ run
  | cons cmd rest ih =>
    have first := decls cmd (by simp)
    have tail := fun c h => decls c (List.mem_cons_of_mem cmd h)
    by_cases global : ∃ binding range, cmd = .global binding range
    · obtain ⟨binding, range, rfl⟩ := global
      cases remaining with
      | nil => simp [AST.Program.globals] at types
      | cons pair remaining =>
        rcases pair with ⟨key, value⟩
        simp only [List.map_cons, AST.Program.globals, List.filterMap_cons, List.cons.injEq] at types
        obtain ⟨rfl, types⟩ := types
        have found : (key, value) ∈ initial.globals := by rw [← split]; simp
        exact ih remaining (loaded ++ [(key, value)]) ctx tail types
          (by simpa using split) (.tail run (.global (lookupOfMem unique found) rfl))
    · have allowed : (match cmd with | .global .. | .block .. => False | _ => True) := by
        cases cmd <;> try trivial
        exact global ⟨_, _, rfl⟩
      exact ih remaining loaded (ctx.addCommand cmd) tail
        (by cases cmd <;> first | exact types | exact False.elim allowed) split
        (.tail run (.declaration (by cases cmd <;> exact allowed)))

/-- A typed entry reaches the selected implementation with no events before
the first contract check. No precondition has been assumed during loading. -/
theorem ProgramSteps.startup {program : AST.Program} {name : String} {procedure : Procedure}
    {body : List Statement} {initial : State}
    (wf : Typing.ProgramWellFormed program)
    (found : program.findProcedure? name = some procedure) (implemented : procedure.body = some body)
    (locals : initial.WF (procedure.inputs ++ procedure.outputs))
    (globals : initial.globals.map Binding.ofEntry = program.globals) :
    ProgramSteps name initial (initialConfig program) []
      ⟨.execution (.statements (checkedBody procedure body true) none),
        initial.captureEntrySnapshots procedure.modifiedGlobals, ExecutionContext.ofProgram program⟩ := by
  have unique := wf.globalNames
  rw [← globals, List.map_map] at unique
  have decls : ∀ cmd ∈ program.commands, match cmd with | .block .. => False | _ => True := by
    intro cmd mem
    obtain ⟨before, after, eq⟩ := List.append_of_mem mem
    have typed := wf.commands before cmd after eq
    cases cmd <;> trivial
  have loaded := loadCommands (name := name) (initial := initial) unique program.commands
    initial.globals (initialConfig program) [] {} decls globals rfl .refl
  have ctx : program.commands.foldl ExecutionContext.addCommand {} = ExecutionContext.ofProgram program := by
    apply ExecutionContext.mk.injEq _ _ _ _ |>.mpr
    exact ⟨funext (procedureAfterFold program.commands {}), functionsAfterFold program.commands {}⟩
  rw [ctx] at loaded
  exact .tail loaded (.enter found implemented locals rfl)

end Strata.Boole.SOS
