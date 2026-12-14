/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Adequacy.Traces
import all StrataBoole.Boole.SOS.Adequacy.Correspondence
import all StrataBoole.Boole.SOS.Execution
import Strata.Util.RelationsProps

/-! # From individual steps to contract observations

The translator supplies a relation between control points. For example, a
Boole assignment may correspond to a check followed by a Core assignment.
The proofs below compose the local moves once, independently of the syntax
of either program. They apply where Core exposes matching control points.
-/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.AST (Procedure Statement)

/-- Local proof obligations for a single invocation. The invariant can carry
scope, typing and frame information. Core may take silent steps to finish.
At an evaluation error it stops just before emitting the failed safety check.
`atReturn` records which postconditions match at actual return sites, avoiding
a demand that they agree on arbitrary, possibly ill-typed stores. -/
structure Simulation (context : ExecutionContext) (runtime : CoreRuntime)
    (table : String → Option Core.Procedure) (start : Configuration) (core : Core.CoreConfig)
    (procedure : Procedure)
    (atReturn : State → Imperative.Env Core.Expression → Prop) where
  related : Configuration → Core.CoreConfig → Prop
  initial : related start core
  step : ∀ {before target events after}, related before target →
    Step before events after context →
    ∃ emitted next, Core.CoreStepStarE table target emitted next ∧
      TraceMatch context runtime events emitted ∧ related after next
  error : ∀ {reason state target}, related ⟨.failure (some reason), state⟩ target →
    ∃ check next, Core.CoreStepStarE table target [.assert check] next ∧
      Core.Expression.eval check.factory check.store check.expr =
        some (Imperative.HasBool.ffVal check.factory)
  finish : ∀ {state target}, related ⟨.statements [] none, state⟩ target →
    ∃ result, Core.CoreStepStarE table target [] (.terminal result) ∧
      EnvsRelated runtime state result ∧ atReturn state result ∧
      ∀ name, name ∉ procedure.modifiedGlobals →
        state.globals.lookup name = start.state.globals.lookup name

namespace Simulation
variable {context runtime table start core procedure atReturn}
    (sim : Simulation context runtime table start core procedure atReturn)
include sim

/-- Induction on the source run is the only place we compose statement steps. -/
theorem runs {events final} (run : Steps start events final context) :
    ∃ trace next, Core.CoreStepStarE table core trace next ∧
      TraceMatch context runtime events trace ∧ sim.related final next := by
  induction run with
  | refl => exact ⟨[], core, .refl _, .nil, sim.initial⟩
  | tail _ step ih =>
    obtain ⟨_, _, earlier, matched, related⟩ := ih sim
    obtain ⟨_, _, later, emitted, next⟩ := sim.step related step
    exact ⟨_, _, ReflTransTrace.trans _ earlier later, matched.append emitted, next⟩

/-- A failed source assertion is already in the matched trace. A runtime
error instead needs the additional check promised by the error rule. -/
theorem failures : FailureCorrespondence context runtime table start core := by
  intro events final run violation
  obtain ⟨trace, next, steps, matched, related⟩ := sim.runs run
  rcases violation with invalid | ⟨⟨reason, failed⟩, feasible⟩
  · exact ⟨trace, next, steps, matched.observations, fun valid => invalid (matched.valid valid)⟩
  · cases final with
    | mk control state =>
      change control = _ at failed
      subst control
      obtain ⟨check, _, extra, evaluated⟩ := sim.error related
      obtain ⟨observed, sub, pairs⟩ := matched.observations
      exact ⟨_, _, ReflTransTrace.trans _ steps extra,
        ⟨observed, sub.trans (List.sublist_append_left ..), pairs⟩,
        coreAssertionEndInvalid (matched.feasible feasible) evaluated⟩

/-- Only the correspondence of postconditions depends on how specs lower.
The simulation supplies reachability, final values and the frame condition. -/
theorem returns {target : Core.Procedure}
    (post : ∀ state result, atReturn state result →
      PostconditionsHold target result →
      EnsuresHold procedure state context.functions) :
    CompletionCorrespondence context runtime table start core procedure target := by
  intro events final run feasible
  obtain ⟨trace, _, steps, matched, related⟩ := sim.runs run
  obtain ⟨result, finish, env, matchedPost, frame⟩ := sim.finish related
  have terminal := ReflTransTrace.trans _ steps finish
  rw [List.append_nil] at terminal
  exact ⟨trace, result, terminal, ⟨_, matched.feasible feasible⟩, matched.observations,
    env, post final result matchedPost, frame⟩

end Simulation
end Strata.Boole.SOS
