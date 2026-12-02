/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.SourceInterface
public import StrataBoole.Verify
public import Strata.Languages.Core.StatementSemantics
import all StrataBoole.Verify

/-! Unproved proposition declarations. The execution-correspondence goal is
separate from a possible step-simulation proof strategy and from Hoare logic.
No theorem, axiom, or admitted proof is introduced here. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open StrataDDM

/-- A Core-only evaluation parameter. Source execution has no runtime/model
argument. This bundle is used only to state the bridge to Core's evaluator. -/
abbrev CoreRuntime := Lambda.ModeledFactory Core.CoreLParams

/-- Only this fragment's types have a bridge; unsupported types map to none. -/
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
    ProgramInFragment lowering.ast →
    lowering.unchecked.eraseAnnots = lowering.checked.eraseAnnots

/-- Match native source values with their Core embeddings, including unbound
names. Source and Core representations are deliberately not identified. -/
def StoresRelated (runtime : CoreRuntime) (source : State) (target : Core.CoreStore) : Prop :=
  ∀ name, match source.lookup name with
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

def ExpressionAgreement : Prop :=
  ∀ (runtime : CoreRuntime) (bindings : List VarDecl) (state : State) (target : Core.CoreStore)
    (expression : Boole.Expr) (sort : ValueType) (lowered : Core.Expression.Expr),
    runtime.factory = Core.Factory → state.WF bindings → StoresRelated runtime state target →
    ExprTyped bindings expression sort →
    (Strata.Boole.toCoreExpr expression).run' (expressionContext bindings) = .ok lowered →
    ∀ value, EvalExpr state expression value ↔
      ∃ coreValue, ValuesRelated runtime value coreValue ∧
        Core.Expression.eval runtime target lowered = some coreValue

/-- A possible proof ingredient: one source step is matched by any finite
number of Core steps. The candidate machine relation is a parameter to prove
properties of, not a supplied or assumed correspondence theorem. -/
def StepCorrespondence (runtime : CoreRuntime) (table : String → Option Core.Procedure)
    (related : Config → Core.CoreConfig → Prop) : Prop :=
  ∀ source target events next, related source target → Step source events next →
    ∃ targetEvents targetNext, Core.CoreStepStarE table target targetEvents targetNext ∧
      TracesRelated runtime events targetEvents ∧ related next targetNext

/-- All finite runs, including unfinished prefixes, preserve observations and
current states. This statement does not prescribe a particular proof relation. -/
def PrefixCorrespondence (runtime : CoreRuntime) (table : String → Option Core.Procedure)
    (sourceStart : Config) (targetStart : Core.CoreConfig) : Prop :=
  ∀ events final, Steps sourceStart events final →
    ∃ targetEvents targetFinal,
      Core.CoreStepStarE table targetStart targetEvents targetFinal ∧
      TracesRelated runtime events targetEvents ∧ EnvsRelated runtime final.state targetFinal.getEnv

def CompletionCorrespondence (runtime : CoreRuntime) (table : String → Option Core.Procedure)
    (sourceStart : Config) (targetStart : Core.CoreConfig) : Prop :=
  ∀ events final, Steps sourceStart events (.terminal final) →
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
all consistent Core runtimes, and typed source entries. Core's Hoare entry gates and contract
correctness are separate matters and are not premises or promised conclusions. -/
def AdequacyStatement : Prop :=
  ∀ (source : StrataDDM.Program) (options : Core.VerifyOptions)
    (lowering : CheckedLowering source options), ProgramInFragment lowering.ast →
    ∀ procedure, ProcedureInProgram lowering.ast procedure →
    ∀ (runtime : CoreRuntime), runtime.factory = lowering.checked.factoryBeforeProcedure procedure.name →
    ∀ state, state.WF (procedure.inputs ++ procedure.outputs) →
    ∃ (target : Core.Procedure) (body : Core.Statements) (environment : Imperative.Env Core.Expression),
      lowering.checked.findProcByString? procedure.name = some target ∧
      HeadersRelated procedure target ∧ target.body = .structured body false ∧
      EnvsRelated runtime state environment ∧
      PrefixCorrespondence runtime lowering.checked.findProcByString?
        (entryConfig procedure.body state) (coreStart body environment) ∧
      CompletionCorrespondence runtime lowering.checked.findProcByString?
        (entryConfig procedure.body state) (coreStart body environment) ∧
      Progress (entryConfig procedure.body state)

end Strata.Boole.SOS
