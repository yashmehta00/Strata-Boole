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
open Strata.Boole.AST

/-- A check captures the state in which it ran. All checks in the trace
use the same program function environment. -/
structure Condition where
  state : State
  expression : Expr
  label : Option String

inductive Event where
  | assert (condition : Condition)
  | assume (condition : Condition)

abbrev Trace := List Event

/-- Pending statements, their enclosing continuations, and execution outcomes.
An empty statement list with no continuation marks normal completion. -/
inductive Control where
  | statements (pending : List Statement) (stack : Option Control)
  /-- Save the outer bindings' names and the statements to resume on block exit.
  Assignments to those bindings survive the block. -/
  | block (label : Option String) (savedNames : List String) (rest : List Statement) (outer : Option Control)
  /-- Restore the caller after the callee finishes its checks and body. -/
  | returnTo (name : String) (locals snapshots : Store) (outputs : List (String × Variable))
      (rest : List Statement) (outer : Option Control)
  /-- A pending labeled exit unwinds the stack until its target is found. -/
  | exit (label : String) (stack : Option Control)
  /-- `none` is a false assertion, whose details are recorded in the trace. -/
  | failure (error : Option RuntimeError)

structure Configuration where
  control : Control
  state : State

/-- Begin a procedure body with its parameters and outputs already in scope. -/
def entryConfig (body : List Statement) (state : State) (label : Option String := none) : Configuration :=
  ⟨.statements body (some (.block label state.names [] none)), state⟩

/-- Schedule entry checks, the named body block, and non-free ensures.
Verification entry assumes all requires. A nested call asserts non-free requires.
The body block catches exits to the procedure label before the ensures run. -/
def checkedBody (procedure : Procedure) (body : List Statement) (assumeRequires : Bool)
    (bodyLabel : String := procedure.name) : List Statement :=
  let (before, after) := procedure.specs.foldr (fun clause (before, after) =>
    match clause with
    | .requires expr label free range =>
      if assumeRequires then (.assume expr label { range } :: before, after)
      else if free then (before, after)
      else (.assert expr label { range } :: before, after)
    | .ensures expr label false range => (before, .assert expr label { range } :: after)
    | _ => (before, after)) ([], [])
  before ++ (.block body bodyLabel procedure.source :: after)

/-- A constructor's premises describe one legal move. Its conclusion gives
the starting configuration, the events emitted, and the next configuration.
All moves in a statement run use the same program context. -/
inductive Step : Configuration → Trace → Configuration → (context : ExecutionContext := {}) → Prop where
  -- An uninitialized local ranges over the carrier of its declared sort.
  | declare {binding : Binding} {sort : ValueType} (interpreted : interpretType binding.type = some sort)
      (value : sort.Carrier) :
      Step ⟨.statements (.declare binding source :: rest) stack, state⟩ []
        ⟨.statements rest stack, state.declare binding.name ⟨sort, value⟩⟩ context

  -- A declaration with no known carrier cannot choose an initial value.
  | declareUnsupported {binding : Binding} (missing : interpretType binding.type = none) :
      Step ⟨.statements (.declare binding source :: rest) stack, state⟩ []
        ⟨.failure (some (.unsupportedType binding.type)), state⟩ context

  | initialize {next : Configuration} :
      (
        (∃ value,
          -- Evaluate the initializer and add the local.
          EvalExpr state rhs value context.functions ∧
          next = ⟨.statements rest stack, state.declare binding.name value⟩)
        ∨
        (∃ reason,
          -- An initializer error leaves the state unchanged.
          EvalExprError state rhs reason context.functions ∧
          next = ⟨.failure (some reason), state⟩)
      ) →
      Step ⟨.statements (.initialize binding rhs source :: rest) stack, state⟩ [] next context

  | assign {next : Configuration} :
      (
        -- Updating a slot requires it to exist in the current store.
        (state.lookup target).isSome ∧
        (
          (∃ value,
            -- Evaluate the right-hand side and write the result.
            EvalExpr state rhs value context.functions ∧
            next = ⟨.statements rest stack, state.update target value⟩)
          ∨
          (∃ reason,
            -- An evaluation error leaves the state unchanged.
            EvalExprError state rhs reason context.functions ∧
            next = ⟨.failure (some reason), state⟩)
        )
      ) →
      Step ⟨.statements (.assign target rhs source :: rest) stack, state⟩ [] next context

  -- Pick any value in the target slot's current type.
  | havoc (found : state.lookup target = some previous) (value : previous.sort.Carrier) :
      Step ⟨.statements (.havoc target source :: rest) stack, state⟩ []
        ⟨.statements rest stack, state.update target ⟨previous.sort, value⟩⟩ context

  -- Assertions and assumptions
  | assert {events : Trace} {next : Configuration} :
      (
        (
          -- Record the check when its expression evaluates to a Boolean.
          events = [.assert ⟨state, expr, label⟩] ∧
          (
            -- A true assertion finishes normally.
            (EvalExpr state expr (.bool true) context.functions ∧ next = ⟨.statements rest stack, state⟩)
            ∨
            -- A false assertion stops execution.
            (EvalExpr state expr (.bool false) context.functions ∧ next = ⟨.failure none, state⟩)
          )
        )
        ∨
        (∃ reason,
          -- An evaluation error stops before recording an assertion.
          EvalExprError state expr reason context.functions ∧
          events = [] ∧
          next = ⟨.failure (some reason), state⟩)
      ) →
      Step ⟨.statements (.assert expr label source :: rest) stack, state⟩ events next context

  | assume {events : Trace} {next : Configuration} :
      (
        (∃ result : Bool,
          -- Either Boolean result continues the raw run. Trace validity
          -- uses the recorded assumption to determine feasibility.
          EvalExpr state expr (.bool result) context.functions ∧
          events = [.assume ⟨state, expr, label⟩] ∧
          next = ⟨.statements rest stack, state⟩)
        ∨
        (∃ reason,
          -- An evaluation error stops before recording an assumption.
          EvalExprError state expr reason context.functions ∧
          events = [] ∧
          next = ⟨.failure (some reason), state⟩)
      ) →
      Step ⟨.statements (.assume expr label source :: rest) stack, state⟩ events next context

  -- Branches, loops, and blocks
  | branch {next : Configuration} :
      (
        (
          -- A true guard enters the then branch.
          EvalGuard state guardExpr (.ok true) context.functions ∧
          next = ⟨.statements yes (some (.block none state.names rest stack)), state⟩
        )
        ∨
        (
          -- A false guard enters the else branch.
          EvalGuard state guardExpr (.ok false) context.functions ∧
          next = ⟨.statements no (some (.block none state.names rest stack)), state⟩
        )
        ∨
        (∃ reason,
          -- A guard error stops before entering either branch.
          EvalGuard state guardExpr (.error reason) context.functions ∧
          next = ⟨.failure (some reason), state⟩)
      ) →
      Step ⟨.statements (.branch guardExpr yes no source :: rest) stack, state⟩ [] next context

  -- The loop goes back on the pending list so each iteration tests the guard anew.
  | loop {next : Configuration} :
      (
        (
          -- A true guard runs the scoped body before testing the loop again.
          EvalGuard state guardExpr (.ok true) context.functions ∧
          next = ⟨.statements body (some (.block none state.names (.loop guardExpr body spec source :: rest) stack)), state⟩
        )
        ∨
        (
          -- A false guard finishes the loop.
          EvalGuard state guardExpr (.ok false) context.functions ∧
          next = ⟨.statements rest stack, state⟩
        )
        ∨
        (∃ reason,
          -- A guard error stops before entering the body.
          EvalGuard state guardExpr (.error reason) context.functions ∧
          next = ⟨.failure (some reason), state⟩)
      ) →
      Step ⟨.statements (.loop guardExpr body spec source :: rest) stack, state⟩ [] next context

  -- A named block handles exits to its label.
  | block : Step ⟨.statements (.block body label source :: rest) stack, state⟩ [] ⟨.statements body (some (.block (some label) state.names rest stack)), state⟩ context

  | exit : Step ⟨.statements (.exit label source :: rest) stack, state⟩ [] ⟨.exit label stack, state⟩ context

  -- Evaluate actual arguments and read output destinations in the caller.
  -- The callee starts with fresh locals, its own entry snapshot, and the live globals.
  | call {next : Configuration} :
      (let invalid := RuntimeError.invalidCall name
       let entered : Except RuntimeError (List Statement × State × Control) := do
         let some procedure := context.procedure name | throw invalid
         let some body := procedure.body | throw invalid
         let inputs ← arguments.mapM fun arg => expressionMeaningWith context.functions arg [] state
         let outputs : List (String × Variable) := (procedure.outputs.map Binding.name).zip targets
         let some initialOutputs :=
           outputs.mapM (fun (result, destination) => (state.lookup destination).map (result, ·))
           | throw invalid
         let callee := { state with locals := (procedure.inputs.map Binding.name).zip inputs ++ initialOutputs }
         return (checkedBody procedure body false name, callee.captureEntrySnapshots procedure.modifiedGlobals,
           .returnTo name state.locals state.snapshots outputs rest stack)
       next = match entered with
         | .ok (statements, callee, frame) => ⟨.statements statements (some frame), callee⟩
         | .error reason => ⟨.failure (some reason), state⟩) →
      Step ⟨.statements (.call name arguments targets source :: rest) stack, state⟩ [] next context

  -- When statements finish or a labeled exit is pending, leave the top frame.
  | leaveFrame {current : Control} {next : Configuration} :
      (match current with
       | .statements [] (some (.block _ savedNames rest stack)) =>
         next = ⟨.statements rest stack, state.leaveScope savedNames⟩
       | .exit target (some (.block label savedNames rest stack)) =>
         next = ⟨if label == some target then .statements rest stack else .exit target stack,
           state.leaveScope savedNames⟩
       | .statements [] (some (.returnTo name locals snapshots outputs rest stack)) =>
         -- Keep the callee's writes to globals and restore the caller's private state.
         let caller : State := { globals := state.globals, locals, snapshots }
         let returned := outputs.foldlM (fun resumed (result, destination) =>
           (state.locals.lookup result).map (resumed.update destination)) caller
         next = match returned with
           | some final => ⟨.statements rest stack, final⟩
           | none => ⟨.failure (some (.invalidCall name)), state⟩
       -- Labels in the caller are outside the callee's exit scope.
       | .exit _ (some (.returnTo name ..)) => next = ⟨.failure (some (.invalidCall name)), state⟩
       | _ => False) →
      Step ⟨current, state⟩ [] next context

/-- Every finite prefix, including the empty prefix and unfinished executions. -/
inductive Steps : Configuration → Trace → Configuration → (context : ExecutionContext := {}) → Prop where
  | refl : Steps config [] config context
  | tail : Steps start prior middle context → Step middle emitted final context →
      Steps start (prior ++ emitted) final context

private theorem Step.assertionFailure {before after : Configuration} {events : Trace}
    (step : Step before events after context) (failed : after.control = .failure none) :
    ∃ expr label, events = [.assert ⟨after.state, expr, label⟩] ∧
      EvalExpr after.state expr (.bool false) context.functions := by
  cases step <;> try (solve | simp at failed)
  case leaveFrame =>
    rename_i outcome
    split at outcome <;> try contradiction
    all_goals
      rcases outcome with rfl
      first | solve | simp at failed
            | split at failed <;> simp_all
  case call =>
    rename_i outcome
    rcases outcome with rfl
    split at failed <;> simp_all
  case «initialize» =>
    rename_i premises
    rcases premises with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed
  case assign =>
    rename_i premises
    rcases premises.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed
  case assert =>
    rename_i premises
    rcases premises with ⟨rfl, outcome⟩ | ⟨_, _, rfl, rfl⟩
    · rcases outcome with ⟨_, rfl⟩ | ⟨evaluated, rfl⟩
      · simp at failed
      · exact ⟨_, _, rfl, evaluated⟩
    · simp at failed
  case assume =>
    rename_i premises
    rcases premises with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp at failed
  case branch | loop =>
    rename_i premises
    rcases premises with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed

/-- When execution reaches an assertion failure, its last event records the
false check and the state in which it was evaluated. -/
theorem Steps.assertionFailureTrace {start : Configuration} {final : State} {events : Trace}
    (run : Steps start events ⟨.failure none, final⟩ context)
    (started : start.control ≠ .failure none) :
    ∃ (prior : Trace) (condition : Condition), condition.state = final ∧
      events = prior ++ [.assert condition] ∧
      EvalExpr condition.state condition.expression (.bool false) context.functions := by
  cases run with
  | refl => exact (started rfl).elim
  | tail _ last =>
    obtain ⟨expr, label, rfl, evaluated⟩ := last.assertionFailure rfl
    exact ⟨_, ⟨final, expr, label⟩, rfl, rfl, evaluated⟩

def Condition.Holds (condition : Condition) (functions : FunctionEnv := fun _ => none) : Prop :=
  EvalExpr condition.state condition.expression (.bool true) functions

/-- Assertions remain obligations even if a later assumption is false. -/
def AssertionsValid (trace : Trace) (functions : FunctionEnv := fun _ => none) : Prop :=
  match trace with
  | [] => True
  | .assert condition :: rest => condition.Holds functions ∧ AssertionsValid rest functions
  | .assume condition :: rest => condition.Holds functions → AssertionsValid rest functions

def AssertionSafe (start : Configuration) (context : ExecutionContext := {}) : Prop :=
  ∀ events final, Steps start events final context → AssertionsValid events context.functions

/-- Feasibility of the explicit assumptions along a raw execution. -/
def AssumptionsHold (trace : Trace) (functions : FunctionEnv := fun _ => none) : Prop :=
  match trace with
  | [] => True
  | .assume condition :: rest => condition.Holds functions ∧ AssumptionsHold rest functions
  | .assert _ :: rest => AssumptionsHold rest functions

/-- Runtime errors are unreachable on executions admitted by their assumptions. -/
def RuntimeSafe (start : Configuration) (context : ExecutionContext := {}) : Prop :=
  ∀ events reason state, Steps start events ⟨.failure (some reason), state⟩ context →
    ¬ AssumptionsHold events context.functions

/-- Both assertion obligations and absence of feasible runtime errors. -/
def Safe (start : Configuration) (context : ExecutionContext := {}) : Prop :=
  AssertionSafe start context ∧ RuntimeSafe start context

/-- A configuration has progress if it is finished or can take a step. -/
def Progress (config : Configuration) (context : ExecutionContext := {}) : Prop :=
  match config.control with
  | .statements [] none | .failure _ => True
  | _ => ∃ emitted next, Step config emitted next context

end Strata.Boole.SOS
