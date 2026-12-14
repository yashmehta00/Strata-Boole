/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Adequacy.Correspondence
import all StrataBoole.Boole.SOS.Adequacy.Correspondence
import all StrataBoole.Boole.SOS.Execution
import all StrataBoole.Boole.SOS.Language
import Strata.Languages.Core.Logic.TraceInterpUsingDenoteProps
import Strata.DL.Imperative.Logic.TraceInterpProps

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.AST (Procedure Statement)

variable {context : ExecutionContext}

private theorem ConditionsRelated.evalBool {runtime : CoreRuntime} {source : Condition}
    {target : Imperative.EventArg Core.Expression} (related : ConditionsRelated context runtime source target)
    {result : Bool} (eval : EvalExpr source.state source.expression (.bool result) context.functions) :
    Core.Expression.eval target.factory target.store target.expr =
      some (Lambda.SemValue.ofBool target.factory.model.tcInterp result) := by
  obtain ⟨value, embedded, evaluated⟩ := (related.2.2 _).mp eval
  have h : Lambda.SemValue.ofBool target.factory.model.tcInterp result = value :=
    Option.some.inj embedded
  exact evaluated.trans (by rw [h])

/-- A matched event uses the same factory, so its truth in any Core
world is exactly the truth of the captured Boole condition. -/
private theorem ConditionsRelated.holds {runtime : CoreRuntime} {source : Condition}
    {target : Imperative.EventArg Core.Expression} (pair : ConditionsRelated context runtime source target)
    (world : (Core.Logic.DenoteBasedInterp runtime.factory).World) :
    source.Holds context.functions ↔ (Core.Logic.DenoteBasedInterp runtime.factory).holds world target := by
  rw [← Core.Logic.evalInterp_holds_iff_denoteBasedInterp world target
    (congrArg (fun f : CoreRuntime => f.factory) pair.1.1)]
  exact pair.2.2.true_iff

/-! ## Additional checks inserted by lowering

Unlike exact prefix comparison, this relation lets Core insert assertions.
Allowing an extra assumption here could hide a feasible Boole failure.
-/

inductive TraceMatch (context : ExecutionContext) (runtime : CoreRuntime) :
    Trace → Imperative.Trace Core.Expression → Prop where
  | nil : TraceMatch context runtime [] []
  | event : EventsRelated context runtime source target →
      TraceMatch context runtime xs ys → TraceMatch context runtime (source :: xs) (target :: ys)
  | check : TraceMatch context runtime xs ys → TraceMatch context runtime xs (.assert check :: ys)

namespace TraceMatch
variable {runtime : CoreRuntime} {xs : Trace} {ys : Imperative.Trace Core.Expression}

theorem ofExact (pairs : TracesRelated context runtime xs ys) : TraceMatch context runtime xs ys := by
  unfold TracesRelated at pairs
  induction pairs with
  | nil => exact .nil
  | cons pair _ ih => exact .event pair ih

theorem append (left : TraceMatch context runtime xs ys)
    (right : TraceMatch context runtime xs' ys') :
    TraceMatch context runtime (xs ++ xs') (ys ++ ys') := by
  induction left with
  | nil => exact right
  | event pair _ ih => exact .event pair ih
  | check _ ih => exact .check ih

theorem observations (matchTrace : TraceMatch context runtime xs ys) :
    ObservationsPreserved context runtime xs ys := by
  induction matchTrace with
  | nil => exact ⟨[], .slnil, .nil⟩
  | event pair _ ih =>
    obtain ⟨_, sub, pairs⟩ := ih
    exact ⟨_, .cons_cons _ sub, .cons pair pairs⟩
  | check _ ih =>
    obtain ⟨_, sub, pairs⟩ := ih
    exact ⟨_, .cons _ sub, pairs⟩

/-- A feasible Boole run supplies a witness to reachability in Core. -/
theorem feasible (matchTrace : TraceMatch context runtime xs ys)
    (assumptions : AssumptionsHold xs context.functions) :
    Imperative.Trace.AssumptionsHold Core.Expression
      (Core.Logic.DenoteBasedInterp runtime.factory) ⟨fun _ => False⟩ ys := by
  induction matchTrace with
  | nil => simp [Imperative.Trace.AssumptionsHold]
  | check _ ih => exact (Imperative.Trace.assumptionsHold_cons_assert ..).mpr (ih assumptions)
  | @event source target _ _ pair _ ih =>
    cases source <;> cases target <;> simp only [EventsRelated] at pair
    case assert.assert => exact (Imperative.Trace.assumptionsHold_cons_assert ..).mpr (ih assumptions)
    case assume.assume =>
      exact (Imperative.Trace.assumptionsHold_cons_assume ..).mpr
        ⟨(pair.holds _).mp assumptions.1, ih assumptions.2⟩

/-- Core validity flows back to Boole. At an assumption, carry its truth
forward. At an assertion, carry the checked result back. -/
theorem valid (matchTrace : TraceMatch context runtime xs ys)
    (checks : Imperative.Trace.AssertionsValid Core.Expression
      (Core.Logic.DenoteBasedInterp runtime.factory) ys) :
    AssertionsValid xs context.functions := by
  have holds := (Imperative.Trace.AssertionsValid_iff_assertionsHoldIn _ _).mp checks ⟨fun _ => False⟩
  clear checks
  induction matchTrace with
  | nil => trivial
  | check _ ih => exact ih holds.2
  | @event source target _ _ pair _ ih =>
    cases source <;> cases target <;> simp only [EventsRelated] at pair
    case assert.assert =>
      exact ⟨(pair.holds _).mpr holds.1, ih holds.2⟩
    case assume.assume =>
      intro assumed
      exact ih (holds ((pair.holds _).mp assumed))

end TraceMatch

/-- A false assertion after a feasible prefix refutes Core trace validity,
even though Core can keep stepping after the check. -/
theorem coreAssertionEndInvalid {runtime : CoreRuntime}
    {prior : Imperative.Trace Core.Expression} {condition : Imperative.EventArg Core.Expression}
    (feasible : Imperative.Trace.AssumptionsHold Core.Expression
      (Core.Logic.DenoteBasedInterp runtime.factory) ⟨fun _ => False⟩ prior)
    (evaluatedFalse : Core.Expression.eval condition.factory condition.store condition.expr =
      some (Imperative.HasBool.ffVal condition.factory)) :
    ¬ Imperative.Trace.AssertionsValid Core.Expression (Core.Logic.DenoteBasedInterp runtime.factory)
      (prior ++ [.assert condition]) := by
  intro valid
  have holds := (Imperative.Trace.AssertionsValid_iff_occurrences _).mp valid
    prior condition [] rfl _ feasible
  rcases holds with ⟨_, trueCheck⟩ | ⟨_, impossible⟩
  · exact Imperative.HasBool.ttVal_ne_ffVal condition.factory
      (Option.some.inj (trueCheck.symm.trans evaluatedFalse))
  · exact impossible

/-! ## Matching individual steps and finite prefixes

These stronger relations compare events one for one. They are useful when
lowering preserves the exact trace. Inserted checks can add events, and Core
can execute a whole call in one step, hiding intermediate callee states.
-/

/-- One Boole step can take zero or more Core steps to simulate. -/
def StepCorrespondence (context : ExecutionContext) (runtime : CoreRuntime)
    (table : String → Option Core.Procedure) (related : Configuration → Core.CoreConfig → Prop) : Prop :=
  ∀ source target events next, related source target → Step source events next context →
    ∃ targetEvents targetNext, Core.CoreStepStarE table target targetEvents targetNext ∧
      TracesRelated context runtime events targetEvents ∧ related next targetNext

/-- For each finite Boole prefix there should be a Core prefix with related
observations and endpoint state. The Core prefix can contain any number of steps. -/
def PrefixCorrespondence (context : ExecutionContext) (runtime : CoreRuntime)
    (table : String → Option Core.Procedure) (sourceStart : Configuration) (targetStart : Core.CoreConfig) : Prop :=
  ∀ events final, Steps sourceStart events final context →
    ∃ targetEvents targetFinal,
      Core.CoreStepStarE table targetStart targetEvents targetFinal ∧
      TracesRelated context runtime events targetEvents ∧ EnvsRelated runtime final.state targetFinal.getEnv

/-- With exact matching, the last assertion also ends the Core prefix. -/
private theorem relatedAssertionEnd {runtime : CoreRuntime} {condition : Condition}
    {prior : Trace} {events : Imperative.Trace Core.Expression}
    (related : TracesRelated context runtime (prior ++ [.assert condition]) events) :
    ∃ targetPrior targetCondition, events = targetPrior ++ [.assert targetCondition] ∧
      ConditionsRelated context runtime condition targetCondition := by
  induction prior generalizing events with
  | nil =>
    cases related with
    | cons head tail =>
      cases tail
      rename_i target
      cases target with
      | assert targetCondition => exact ⟨[], targetCondition, rfl, head⟩
      | assume | cover => cases head
  | cons source prior ih =>
    cases related with
    | cons _ tail =>
      obtain ⟨rest, targetCondition, rfl, matching⟩ := ih tail
      exact ⟨_ :: rest, targetCondition, rfl, matching⟩

/-- Prefix correspondence carries a stopped Boole assertion to the corresponding
false Core event. The Core prefix may end in any configuration. -/
theorem PrefixCorrespondence.assertionFailure
    {runtime : CoreRuntime} {table : String → Option Core.Procedure}
    {body : List Statement} {state : State} {label : Option String} {targetStart : Core.CoreConfig}
    (correspondence : PrefixCorrespondence context runtime table (entryConfig body state label) targetStart)
    {events : Trace} {final : State}
    (run : Steps (entryConfig body state label) events ⟨.failure none, final⟩ context) :
    ∃ (prior : Trace) (condition : Condition), ∃ targetPrior targetCondition targetFinal,
      condition.state = final ∧ events = prior ++ [.assert condition] ∧
      Core.CoreStepStarE table targetStart (targetPrior ++ [.assert targetCondition]) targetFinal ∧
      ConditionsRelated context runtime condition targetCondition ∧
      Core.Expression.eval targetCondition.factory targetCondition.store targetCondition.expr =
        some (Imperative.HasBool.ffVal targetCondition.factory) ∧
      (AssumptionsHold events context.functions →
        ¬ Imperative.Trace.AssertionsValid Core.Expression (Core.Logic.DenoteBasedInterp runtime.factory)
          (targetPrior ++ [.assert targetCondition])) := by
  obtain ⟨prior, condition, captured, rfl, evaluatedFalse⟩ :=
    run.assertionFailureTrace (by intro impossible; cases impossible)
  obtain ⟨targetEvents, targetFinal, execution, traces, _⟩ := correspondence _ _ run
  obtain ⟨targetPrior, targetCondition, rfl, matching⟩ := relatedAssertionEnd traces
  have targetFalse := matching.evalBool evaluatedFalse
  refine ⟨prior, condition, targetPrior, targetCondition, targetFinal, captured, rfl,
    execution, matching, targetFalse, ?_⟩
  intro assumptions
  have matched := TraceMatch.ofExact traces
  have feasible := (Imperative.Trace.AssumptionsHold_append ..).mp (matched.feasible assumptions)
  exact coreAssertionEndInvalid feasible.1 targetFalse

end Strata.Boole.SOS
