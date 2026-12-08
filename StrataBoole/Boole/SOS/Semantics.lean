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

/-- What must be remembered to interpret a check after subsequent updates.
Builtin meanings are fixed; this snapshot needs no runtime or interpretation. -/
structure Condition where
  state : State
  expression : Expr
  label : Option String

inductive Event where
  | assert (condition : Condition)
  | assume (condition : Condition)

abbrev Trace := List Event

/-- Pending work or an outcome. A terminal control can carry an exit label
to an enclosing scope. -/
inductive Control where
  | statement (statement : Statement)
  | statements (statements : List Statement)
  | terminal (target : Option String := none)
  | assertion_failure (expression : Expr) (label : Option String)
  | error (reason : RuntimeError)
  | scopeWith (onExit : Option String → State → Except RuntimeError (Option String × State)) (inner : Control)
  | seq (inner : Control) (rest : List Statement)

structure Configuration where
  control : Control
  state : State

/-- Keep the enclosing frame after an inner step. Failure discards the frame. -/
def Control.withContext (next : Control) (wrap : Control → Control) : Control :=
  match next with
  | .assertion_failure .. | .error _ => next
  | _ => wrap next

/-- Drop block locals on exit and consume a transfer to this block's label. -/
def Control.scope (entryNames : List String) (inner : Control) (label : Option String := none) : Control :=
  .scopeWith (fun target state =>
    .ok (if target == label then none else target, state.leaveScope entryNames)) inner

def Control.scoped (state : State) (statements : List Statement) (label : Option String := none) : Control :=
  .scope state.names (.statements statements) label

/-- Begin a procedure body with its parameters and outputs already in scope. -/
def entryConfig (body : List Statement) (state : State) (label : Option String := none) : Configuration :=
  ⟨.scoped state body label, state⟩

/-- Resume the caller with the current globals and the callee's output values. -/
def returnFromCall (name : String) (caller : State) (outputs : List (String × Variable))
    (exitLabel : Option String) (callee : State) : Except RuntimeError (Option String × State) := do
  if exitLabel.isSome then throw (.invalidCall name)
  let final ← outputs.foldlM (fun state (result, destination) => do
    let some value := callee.locals.lookup result | throw (.invalidCall name)
    return state.update destination value) { caller with globals := callee.globals }
  return (none, final)

/-- Enter a checked call using the callee's own local store and entry snapshot. -/
noncomputable def prepareCall (context : ExecutionContext) (caller : State)
    (name : String) (arguments : List Expr) (targets : List Variable) :
    Except RuntimeError (List Statement × State ×
      (Option String → State → Except RuntimeError (Option String × State))) := do
  let some procedure := context.procedure name | throw (.invalidCall name)
  let some body := procedure.body | throw (.invalidCall name)
  let inputs ← arguments.mapM fun argument => expressionMeaningWith context.functions argument [] caller
  let outputs := (procedure.outputs.map VarDecl.name).zip targets
  let outputValues ← outputs.mapM fun (result, destination) => do
    let some value := caller.lookup destination | throw (.invalidCall name)
    return (result, value)
  let callee : State :=
    { globals := caller.globals, locals := (procedure.inputs.map VarDecl.name).zip inputs ++ outputValues }
  let preconditions := procedure.specs.filterMap fun
    | .requires condition label false range => some (.assert condition label { range })
    | _ => none
  let postconditions := procedure.specs.filterMap fun
    | .ensures condition label false range => some (.assert condition label { range })
    | _ => none
  return (preconditions ++ [.block body name procedure.source] ++ postconditions,
    callee.captureEntrySnapshots procedure.modifiedGlobals, returnFromCall name caller outputs)

inductive Step : Configuration → Trace → Configuration → (context : ExecutionContext := {}) → Prop where
  -- Sequencing and lexical scope
  | nil : Step ⟨.statements [], state⟩ [] ⟨.terminal, state⟩ context
  | cons : Step ⟨.statements (first :: rest), state⟩ []
      ⟨.seq (.statement first) rest, state⟩ context
  | seqStep : Step ⟨inner, state⟩ events ⟨next, state'⟩ context →
      Step ⟨.seq inner rest, state⟩ events ⟨next.withContext (.seq · rest), state'⟩ context
  | seqDone :
      Step ⟨.seq (.terminal target) rest, state⟩ []
        ⟨(match target with
          | none => .statements rest
          | some _ => .terminal target), state⟩ context
  | scopeStep : Step ⟨inner, state⟩ events ⟨next, state'⟩ context →
      Step ⟨.scopeWith onExit inner, state⟩ events
        ⟨next.withContext (.scopeWith onExit), state'⟩ context
  | scopeDone : Step ⟨.scopeWith onExit (.terminal target), state⟩ []
      (match onExit target state with
        | .ok (returned, final) => ⟨.terminal returned, final⟩
        | .error reason => ⟨.error reason, state⟩) context

  -- An uninitialized local ranges over the carrier of its declared sort.
  | declare (value : binding.sort.Carrier) :
      Step ⟨.statement (.declare binding source), state⟩ []
        ⟨.terminal, state.declare binding.name ⟨binding.sort, value⟩⟩ context

  | initialize {next : Configuration} :
      (
        (∃ value,
          -- Evaluate the initializer and add the local.
          EvalExpr state rhs value context.functions ∧
          next = ⟨.terminal, state.declare binding.name value⟩)
        ∨
        (∃ reason,
          -- An initializer error leaves the state unchanged.
          EvalExprError state rhs reason context.functions ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.initialize binding rhs source), state⟩ [] next context

  | assign {next : Configuration} :
      (
        -- Updating a slot requires it to exist in the current store.
        (state.lookup target).isSome ∧
        (
          (∃ value,
            -- Evaluate the right-hand side and write the result.
            EvalExpr state rhs value context.functions ∧
            next = ⟨.terminal, state.update target value⟩)
          ∨
          (∃ reason,
            -- An evaluation error leaves the state unchanged.
            EvalExprError state rhs reason context.functions ∧
            next = ⟨.error reason, state⟩)
        )
      ) →
      Step ⟨.statement (.assign target rhs source), state⟩ [] next context

  | havoc (found : state.lookup target = some previous) (value : previous.sort.Carrier) :
      Step ⟨.statement (.havoc target source), state⟩ []
        ⟨.terminal, state.update target ⟨previous.sort, value⟩⟩ context

  -- Assertions and assumptions
  | assert {events : Trace} {next : Configuration} :
      (
        (
          -- Record the check when its expression evaluates to a Boolean.
          events = [.assert ⟨state, expr, label⟩] ∧
          (
            -- A true assertion finishes normally.
            (EvalExpr state expr (.bool true) context.functions ∧ next = ⟨.terminal, state⟩)
            ∨
            -- A false assertion stops execution.
            (EvalExpr state expr (.bool false) context.functions ∧ next = ⟨.assertion_failure expr label, state⟩)
          )
        )
        ∨
        (∃ reason,
          -- An evaluation error stops before recording an assertion.
          EvalExprError state expr reason context.functions ∧
          events = [] ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.assert expr label source), state⟩ events next context

  | assume {events : Trace} {next : Configuration} :
      (
        (∃ result : Bool,
          -- Either Boolean result records the assumption and finishes.
          EvalExpr state expr (.bool result) context.functions ∧
          events = [.assume ⟨state, expr, label⟩] ∧
          next = ⟨.terminal, state⟩)
        ∨
        (∃ reason,
          -- An evaluation error stops before recording an assumption.
          EvalExprError state expr reason context.functions ∧
          events = [] ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.assume expr label source), state⟩ events next context

  -- Branches, loops, and blocks
  | branch {next : Configuration} :
      (
        (
          -- A true guard enters the then branch.
          EvalGuard state guardExpr (.ok true) context.functions ∧
          next = ⟨.scoped state yes, state⟩
        )
        ∨
        (
          -- A false guard enters the else branch.
          EvalGuard state guardExpr (.ok false) context.functions ∧
          next = ⟨.scoped state no, state⟩
        )
        ∨
        (∃ reason,
          -- A guard error stops before entering either branch.
          EvalGuard state guardExpr (.error reason) context.functions ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.branch guardExpr yes no source), state⟩ [] next context

  | loop {next : Configuration} :
      (
        (
          -- A true guard runs the scoped body before testing the loop again.
          EvalGuard state guardExpr (.ok true) context.functions ∧
          next = ⟨.seq (.scoped state body) [.loop guardExpr body spec source], state⟩
        )
        ∨
        (
          -- A false guard finishes the loop.
          EvalGuard state guardExpr (.ok false) context.functions ∧
          next = ⟨.terminal, state⟩
        )
        ∨
        (∃ reason,
          -- A guard error stops before entering the body.
          EvalGuard state guardExpr (.error reason) context.functions ∧
          next = ⟨.error reason, state⟩)
      ) →
      Step ⟨.statement (.loop guardExpr body spec source), state⟩ [] next context

  -- A named block handles exits to its label.
  | block : Step ⟨.statement (.block body label source), state⟩ [] ⟨.scoped state body (some label), state⟩ context

  | exit : Step ⟨.statement (.exit label source), state⟩ [] ⟨.terminal (some label), state⟩ context

  -- A call schedules the callee's checks and body in its own state.
  | call {next : Configuration} :
      next = (match prepareCall context state name arguments targets with
        | .ok (body, callee, onExit) => ⟨.scopeWith onExit (.statements body), callee⟩
        | .error reason => ⟨.error reason, state⟩) →
      Step ⟨.statement (.call name arguments targets source), state⟩ [] next context

/-- Every finite prefix, including the empty prefix and unfinished executions. -/
inductive Steps : Configuration → Trace → Configuration → (context : ExecutionContext := {}) → Prop where
  | refl : Steps config [] config context
  | tail : Steps start prior middle context → Step middle emitted final context →
      Steps start (prior ++ emitted) final context

private theorem Step.assertionFailure {before after : Configuration} {events : Trace}
    (step : Step before events after context) {expr : Expr} {label : Option String}
    (failed : after.control = .assertion_failure expr label) :
    events = [.assert ⟨after.state, expr, label⟩] ∧
      EvalExpr after.state expr (.bool false) context.functions := by
  induction step <;> try simp_all [Control.scoped, Control.scope]
  case seqDone => split at failed <;> simp_all
  case seqStep | scopeStep =>
    unfold Control.withContext at failed
    split at failed <;> simp_all
  case scopeDone =>
    split at failed <;> simp_all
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
    · rcases outcome with ⟨_, rfl⟩ | ⟨evaluated, rfl⟩ <;> simp_all
    · simp at failed
  case assume =>
    rename_i premises
    rcases premises with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp at failed
  case branch =>
    rename_i premises
    rcases premises with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases failed
  case loop =>
    rename_i premises
    rcases premises with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at failed

/-- A procedure body that stops on a false assertion ends its trace with that check. -/
theorem Steps.entryAssertionFailureTrace {body : List Statement} {state : State}
    {events : Trace} {condition : Condition} {label : Option String}
    (run : Steps (entryConfig body state label) events
      ⟨.assertion_failure condition.expression condition.label, condition.state⟩ context) :
    ∃ prior, events = prior ++ [.assert condition] ∧
      EvalExpr condition.state condition.expression (.bool false) context.functions := by
  cases run with
  | tail _ last =>
    obtain ⟨rfl, evaluated⟩ := last.assertionFailure rfl
    exact ⟨_, rfl, evaluated⟩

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
  ∀ events reason state, Steps start events ⟨.error reason, state⟩ context →
    ¬ AssumptionsHold events context.functions

/-- Both assertion obligations and absence of feasible runtime errors. -/
def Safe (start : Configuration) (context : ExecutionContext := {}) : Prop :=
  AssertionSafe start context ∧ RuntimeSafe start context

/-- Reachable configurations finish normally, fail a check, or have a next step. -/
def Progress (start : Configuration) (context : ExecutionContext := {}) : Prop :=
  ∀ events config, Steps start events config context →
    match config.control with
    | .terminal none | .assertion_failure .. | .error _ => True
    | _ => ∃ emitted next, Step config emitted next context

end Strata.Boole.SOS
