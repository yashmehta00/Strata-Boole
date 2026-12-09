/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Execution
public import StrataBoole.Boole.Typing
public import StrataBoole.Boole.AST.ASTAdapter
public import StrataBoole.Verify
public import Strata.Languages.Core.StatementSemantics
public import Strata.DL.Imperative.BigStep.Sem
import Strata.DL.Imperative.Logic.TraceInterpProps
import all StrataBoole.Boole.SOS.Execution
import all StrataBoole.Verify

/-! Execution-correspondence goals and consequences of prefix correspondence.
These are separate from Hoare logic. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.Typing
open Strata.Boole.AST (readExpr readProgram Procedure Statement)
open StrataDDM

/-- A Core-only evaluation parameter. Source execution has no runtime/model
argument. This bundle is used only to state the bridge to Core's evaluator. -/
abbrev CoreRuntime := Lambda.ModeledFactory Core.CoreLParams

/-- Partial type embedding. Cases for other source domains remain to be added. -/
def coreSort : ValueType → Option Lambda.LSort
  | .int => some .int
  | .bool => some .bool
  | _ => none

/-- Preserve the native payload; add the tags expected by Core at the boundary. -/
def toCoreValue (runtime : CoreRuntime) : Value → Option Lambda.SemValue
  | .int n => some (.ofInt runtime.model.tcInterp n)
  | .bool b => some (.ofBool runtime.model.tcInterp b)
  | _ => none

/-- Relate successful values, never two failures of partial evaluation. -/
def ValuesRelated (runtime : CoreRuntime) (source : Value) (target : Lambda.SemValue) : Prop :=
  toCoreValue runtime source = some target

/-- Evidence that the actual three-stage frontend succeeded. The unchecked
program is retained because checker annotation erasure is a bridge obligation. -/
structure CheckedLowering (source : StrataDDM.Program) (options : Core.VerifyOptions) where
  ast : Boole.Program
  unchecked : Core.Program
  checked : Core.Program
  parses : Strata.Boole.getProgram source = .ok ast
  lowers : Strata.Boole.toCoreProgram ast source.globalContext = .ok unchecked
  checks : Strata.Boole.typeCheck source options = .ok checked

def CheckerErasureAgreement : Prop :=
  ∀ source options (lowering : CheckedLowering source options),
    lowering.unchecked.eraseAnnots = lowering.checked.eraseAnnots

/-- Match native source values with their Core embeddings, including unbound
names. Source and Core representations are deliberately not identified. -/
def StoresRelated (runtime : CoreRuntime) (source : State) (target : Core.CoreStore) : Prop :=
  ∀ name, match source.lookup (.local name) with
    | none => target ⟨name, ()⟩ = none
    | some value => ∃ coreValue, ValuesRelated runtime value coreValue ∧
        target ⟨name, ()⟩ = some coreValue

def EnvsRelated (runtime : CoreRuntime) (source : State) (target : Imperative.Env Core.Expression) : Prop :=
  target.factory = runtime ∧ StoresRelated runtime source target.store

/-- Compare native source snapshots and expression results with Core captures
under the chosen Core runtime. No Core interpretation is passed to source rules. -/
def ConditionsRelated (runtime : CoreRuntime) (source : Condition)
    (target : Imperative.EventArg Core.Expression) : Prop :=
  EnvsRelated runtime source.state ⟨target.store, target.factory⟩ ∧
  (∀ label ∈ source.label, target.label = label) ∧
  ∀ value, EvalExpr source.state source.expression value ↔
    ∃ coreValue, ValuesRelated runtime value coreValue ∧
      Core.Expression.eval target.factory target.store target.expr = some coreValue

def EventsRelated (runtime : CoreRuntime) : Event → Imperative.Event Core.Expression → Prop
  | .assert source, .assert target | .assume source, .assume target =>
      ConditionsRelated runtime source target
  | _, _ => False

def TracesRelated (runtime : CoreRuntime) (source : Trace)
    (target : Imperative.Trace Core.Expression) : Prop :=
  List.Forall₂ (EventsRelated runtime) source target

/-- Feed the source lexical context to the existing expression lowerer. -/
def expressionContext (bindings : List VarDecl) : Strata.Boole.TranslateState :=
  { bvars := (bindings.map fun binding =>
      Lambda.LExpr.fvar Strata.Boole.booleLoc ⟨binding.name, ()⟩ none).toArray }

/-- Value agreement applies where the source expression is defined. Partial
operators also need lowering-definedness checks to transfer runtime safety;
Core's totalized operator value is not a source error result. -/
def ExpressionAgreement : Prop :=
  ∀ (runtime : CoreRuntime) (bindings : List VarDecl) (state : State) (target : Core.CoreStore)
    (sourceExpr : Boole.Expr) (expression : Boole.AST.Expr) (sort : ValueType) (lowered : Core.Expression.Expr),
    runtime.factory = Core.Factory → state.WF bindings → StoresRelated runtime state target →
    readExpr { locals := (bindings.map VarDecl.name).reverse } sourceExpr = .ok expression →
    ExprTyped bindings [] expression sort →
    (Strata.Boole.toCoreExpr sourceExpr).run' (expressionContext bindings) = .ok lowered →
    Expression.Defined (expressionMeaning expression) state →
    ∀ value, EvalExpr state expression value ↔
      ∃ coreValue, ValuesRelated runtime value coreValue ∧
        Core.Expression.eval runtime target lowered = some coreValue

/-- A possible proof ingredient: one source step is matched by any finite
number of Core steps. The candidate machine relation is a parameter to prove
properties of, not a supplied or assumed correspondence theorem. -/
def StepCorrespondence (runtime : CoreRuntime) (table : String → Option Core.Procedure)
    (related : Configuration → Core.CoreConfig → Prop) : Prop :=
  ∀ source target events next, related source target → Step source events next →
    ∃ targetEvents targetNext, Core.CoreStepStarE table target targetEvents targetNext ∧
      TracesRelated runtime events targetEvents ∧ related next targetNext

/-- For each finite Boole prefix there should be a Core prefix with related
observations and endpoint state. The Core prefix can contain any number of steps. -/
def PrefixCorrespondence (runtime : CoreRuntime) (table : String → Option Core.Procedure)
    (sourceStart : Configuration) (targetStart : Core.CoreConfig) : Prop :=
  ∀ events final, Steps sourceStart events final →
    ∃ targetEvents targetFinal,
      Core.CoreStepStarE table targetStart targetEvents targetFinal ∧
      TracesRelated runtime events targetEvents ∧ EnvsRelated runtime final.state targetFinal.getEnv

private theorem ConditionsRelated.evalBool {runtime : CoreRuntime} {source : Condition}
    {target : Imperative.EventArg Core.Expression} (related : ConditionsRelated runtime source target)
    {result : Bool} (eval : EvalExpr source.state source.expression (.bool result)) :
    Core.Expression.eval target.factory target.store target.expr =
      some (Lambda.SemValue.ofBool target.factory.model.tcInterp result) := by
  obtain ⟨value, embedded, evaluated⟩ := (related.2.2 _).mp eval
  have h : Lambda.SemValue.ofBool runtime.model.tcInterp result = value :=
    Option.some.inj embedded
  have factory : target.factory = runtime := related.1.1
  exact evaluated.trans (by rw [factory, h])

private theorem relatedAssertionEnd {runtime : CoreRuntime} {condition : Condition}
    {prior : Trace} {events : Imperative.Trace Core.Expression}
    (related : TracesRelated runtime (prior ++ [.assert condition]) events) :
    ∃ targetPrior targetCondition, events = targetPrior ++ [.assert targetCondition] ∧
      ConditionsRelated runtime condition targetCondition ∧
      (AssumptionsHold prior →
        Imperative.Trace.AssumptionsHold Core.Expression Imperative.BigStep.evalInterp () targetPrior) := by
  induction prior generalizing events with
  | nil =>
    cases related with
    | cons head tail =>
      cases tail
      rename_i target
      cases target with
      | assert targetCondition => exact ⟨[], targetCondition, rfl, head, by simp [Imperative.Trace.AssumptionsHold]⟩
      | assume | cover => cases head
  | cons source prior ih =>
    cases related with
    | cons head tail =>
      obtain ⟨rest, targetCondition, rfl, matching, feasible⟩ := ih tail
      rename_i target
      refine ⟨target :: rest, targetCondition, rfl, matching, ?_⟩
      intro assumptions
      cases source <;> cases target <;> simp only [EventsRelated] at head
      case assert.assert =>
        exact (Imperative.Trace.assumptionsHold_cons_assert ..).mpr (feasible assumptions)
      case assume.assume =>
        exact (Imperative.Trace.assumptionsHold_cons_assume ..).mpr
          ⟨head.evalBool assumptions.1, feasible assumptions.2⟩

private theorem coreAssertionEndInvalid
    {prior : Imperative.Trace Core.Expression} {condition : Imperative.EventArg Core.Expression}
    (feasible : Imperative.Trace.AssumptionsHold Core.Expression Imperative.BigStep.evalInterp () prior)
    (evaluatedFalse : Core.Expression.eval condition.factory condition.store condition.expr =
      some (Imperative.HasBool.ffVal condition.factory)) :
    ¬ Imperative.Trace.AssertionsValid Core.Expression Imperative.BigStep.evalInterp
      (prior ++ [.assert condition]) := by
  intro valid
  have holds := (Imperative.Trace.AssertionsValid_iff_assertionsHoldIn _ _).mp valid ()
  have falseCheck : ¬ Imperative.BigStep.evalInterp.holds () condition := by
    intro trueCheck
    exact Imperative.HasBool.ttVal_ne_ffVal condition.factory
      (Option.some.inj (trueCheck.symm.trans evaluatedFalse))
  apply falseCheck
  clear valid falseCheck evaluatedFalse
  induction prior with
  | nil => exact holds.1
  | cons event rest ih =>
    cases event with
    | assert _ => exact ih ((Imperative.Trace.assumptionsHold_cons_assert ..).mp feasible) holds.2
    | assume _ =>
      obtain ⟨holdsHead, holdsRest⟩ := (Imperative.Trace.assumptionsHold_cons_assume ..).mp feasible
      exact ih holdsRest (holds holdsHead)
    | cover _ => exact ih ((Imperative.Trace.assumptionsHold_cons_cover ..).mp feasible) holds

/-- Prefix correspondence carries a stopped Boole assertion to the corresponding
false Core event. The Core prefix may end in any configuration. -/
theorem PrefixCorrespondence.assertionFailure
    {runtime : CoreRuntime} {table : String → Option Core.Procedure}
    {body : List Statement} {state : State} {label : Option String} {targetStart : Core.CoreConfig}
    (correspondence : PrefixCorrespondence runtime table (entryConfig body state label) targetStart)
    {events : Trace} {final : State}
    (run : Steps (entryConfig body state label) events ⟨.failure none, final⟩) :
    ∃ (prior : Trace) (condition : Condition), ∃ targetPrior targetCondition targetFinal,
      condition.state = final ∧ events = prior ++ [.assert condition] ∧
      Core.CoreStepStarE table targetStart (targetPrior ++ [.assert targetCondition]) targetFinal ∧
      ConditionsRelated runtime condition targetCondition ∧
      Core.Expression.eval targetCondition.factory targetCondition.store targetCondition.expr =
        some (Imperative.HasBool.ffVal targetCondition.factory) ∧
      (AssumptionsHold events →
        ¬ Imperative.Trace.AssertionsValid Core.Expression Imperative.BigStep.evalInterp
          (targetPrior ++ [.assert targetCondition])) := by
  obtain ⟨prior, condition, captured, rfl, evaluatedFalse⟩ :=
    run.assertionFailureTrace (by intro impossible; cases impossible)
  obtain ⟨targetEvents, targetFinal, execution, traces, _⟩ := correspondence _ _ run
  obtain ⟨targetPrior, targetCondition, rfl, matching, feasible⟩ := relatedAssertionEnd traces
  have targetFalse := matching.evalBool evaluatedFalse
  refine ⟨prior, condition, targetPrior, targetCondition, targetFinal, captured, rfl,
    execution, matching, targetFalse, ?_⟩
  intro assumptions
  have priorFeasible : AssumptionsHold prior := by
    suffices ∀ earlier : Trace,
        AssumptionsHold (earlier ++ [.assert condition]) → AssumptionsHold earlier from
      this prior assumptions
    intro earlier
    induction earlier with
    | nil => exact fun _ => trivial
    | cons event rest ih =>
      intro h
      cases event with
      | assert _ => exact ih h
      | assume _ => exact ⟨h.1, ih h.2⟩
  exact coreAssertionEndInvalid (feasible priorFeasible) targetFalse

def CompletionCorrespondence (runtime : CoreRuntime) (table : String → Option Core.Procedure)
    (sourceStart : Configuration) (targetStart : Core.CoreConfig) : Prop :=
  ∀ events final, Steps sourceStart events ⟨.statements [] none, final⟩ →
    ∃ targetEvents targetFinal,
      Core.CoreStepStarE table targetStart targetEvents (.terminal targetFinal) ∧
      TracesRelated runtime events targetEvents ∧ EnvsRelated runtime final targetFinal

def HeadersRelated (source : Procedure) (target : Core.Procedure) : Prop :=
  target.header.name.name = source.name ∧ target.header.typeArgs = [] ∧
  source.inputs.mapM (fun binding => do
    let sort ← coreSort binding.sort
    pure (binding.name, sort.toMonoTy)) =
      some (target.header.inputs.toList.map (fun (name, ty) => (name.name, ty))) ∧
  source.outputs.mapM (fun binding => do
    let sort ← coreSort binding.sort
    pure (binding.name, sort.toMonoTy)) =
      some (target.header.outputs.toList.map (fun (name, ty) => (name.name, ty)))

/-- The actual start used by Core's structured procedure-body semantics. -/
def coreStart (body : Core.Statements) (environment : Imperative.Env Core.Expression) : Core.CoreConfig :=
  .stmt (.block "" body #[]) environment

/-- HEADLINE STATEMENT, not a proved theorem. It concerns actual checked code,
all consistent Core runtimes, and typed source entries. Execution and embeddings
are still incomplete, so this is a future target, not a claim of present language
coverage. In particular, its progress conjunct needs additional execution rules.
Core's contract correctness is separate and is not a premise or conclusion. -/
def AdequacyStatement : Prop :=
  ∀ (source : StrataDDM.Program) (options : Core.VerifyOptions)
    (lowering : CheckedLowering source options),
    ∀ program, readProgram lowering.ast source.globalContext = .ok program →
    ∀ procedure body, AST.Command.procedure procedure ∈ program.commands →
    procedure.body = some body →
    ∀ (runtime : CoreRuntime), runtime.factory = lowering.checked.factoryBeforeProcedure procedure.name →
    ∀ state, state.WF (procedure.inputs ++ procedure.outputs) →
    ∃ (target : Core.Procedure) (coreBody : Core.Statements) (environment : Imperative.Env Core.Expression),
      lowering.checked.findProcByString? procedure.name = some target ∧
      HeadersRelated procedure target ∧ target.body = .structured coreBody false ∧
      EnvsRelated runtime state environment ∧
      PrefixCorrespondence runtime lowering.checked.findProcByString?
        (entryConfig body state (some procedure.name)) (coreStart coreBody environment) ∧
      CompletionCorrespondence runtime lowering.checked.findProcByString?
        (entryConfig body state (some procedure.name)) (coreStart coreBody environment) ∧
      ∀ events config, Steps (entryConfig body state (some procedure.name)) events config →
        Progress config

end Strata.Boole.SOS
