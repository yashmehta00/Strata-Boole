/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Contracts
public import Strata.Languages.Core.StatementSemantics
public import StrataBoole.Boole.SOS.Adequacy.CoreCorrectness
import all StrataBoole.Boole.SOS.Execution
import all StrataBoole.Boole.SOS.Contracts

/-! # Contract transfer for any pair of procedures

The statement and proof of `ExecutionCorrespondence.meetsContract` use only
the semantics of Boole and Core. The origin of the Core program is irrelevant.
-/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.AST (Procedure Statement)

/-! ## Relating procedure parameters and stored values -/

/-- A Core-only evaluation parameter. Source execution has no runtime/model
argument. This bundle is used only to state the bridge to Core's evaluator. -/
abbrev CoreRuntime := Lambda.ModeledFactory Core.CoreLParams

/-- Partial type embedding. Cases for other source domains remain to be added. -/
def coreSort : AST.TypeExpr → Option Lambda.LSort
  | .int => some .int
  | .bool => some .bool
  | .bitvec width => some (.bitvec width)
  | .string => some .string
  | .real => some .real
  | _ => none

/-- Global parameter order is shared with Verify.getGlobalParamPrefix.
Modified globals are inout, followed by read-only globals, then user inputs. -/
def HeadersRelated (globals : List AST.Binding) (source : Procedure) (target : Core.Procedure) : Prop :=
  let ordered := globals.mergeSort (fun a b => a.name < b.name)
  let modified := ordered.filter (fun g => source.modifiedGlobals.contains g.name)
  let readOnly := ordered.filter (fun g => !source.modifiedGlobals.contains g.name)
  let signature (bindings : List AST.Binding) := bindings.mapM fun binding => do
    let sort ← coreSort binding.type
    pure (binding.name, sort.toMonoTy)
  target.header.name.name = source.name ∧ target.header.typeArgs = [] ∧
  signature (modified ++ readOnly ++ source.inputs) =
    some (target.header.inputs.toList.map (fun (name, ty) => (name.name, ty))) ∧
  signature (modified ++ source.outputs) =
    some (target.header.outputs.toList.map (fun (name, ty) => (name.name, ty)))

/-- Strings must belong to the SMT alphabet. Relating Mathlib reals to
Strata reals and naturals to Core datatype values is still open. -/
def toCoreValue (runtime : CoreRuntime) : Value → Option Lambda.SemValue
  | .int n => some (.ofInt runtime.model.tcInterp n)
  | .bool b => some (.ofBool runtime.model.tcInterp b)
  | .bitvec width bits => some (.ofBitVec runtime.model.tcInterp width bits)
  | .string s => (SmtStr.ofString? s).map fun str => ⟨runtime.model.tcInterp, .string, str⟩
  | _ => none

/-- Relate successful values, never two failures of partial evaluation. -/
def ValuesRelated (runtime : CoreRuntime) (source : Value) (target : Lambda.SemValue) : Prop :=
  toCoreValue runtime source = some target

/-- Locals and globals occupy ordinary Core slots. Modified globals also
have an entry slot under Core's old-name convention. Extra Core slots are
allowed so compiler temporaries need no corresponding Boole variable. -/
def StoresRelated (runtime : CoreRuntime) (source : State) (target : Core.CoreStore) : Prop :=
  let matchesSlot (id : Core.CoreIdent) (value : Value) :=
    ∃ coreValue, ValuesRelated runtime value coreValue ∧ target id = some coreValue
  (∀ name value, (name, value) ∈ source.locals ++ source.globals → matchesSlot ⟨name, ()⟩ value) ∧
  (∀ name value, (name, value) ∈ source.snapshots → matchesSlot (Core.CoreIdent.mkOld name) value)

def EnvsRelated (runtime : CoreRuntime) (source : State) (target : Imperative.Env Core.Expression) : Prop :=
  target.factory = runtime ∧ StoresRelated runtime source target.store

/-! ## Relating observations

A check is evaluated in the state it captured. Thus an assignment after
the check cannot change the meaning of its event.
-/

/-- Agreement at one pair of evaluation sites. Use the checked Core
expression, including its annotations, and the actual Boole function lookup.
Definedness of partial operations is a separate safety obligation. -/
def ExpressionAgreement (context : ExecutionContext) (runtime : CoreRuntime)
    (state : State) (expr : AST.Expr) (store : Core.CoreStore) (lowered : Core.Expression.Expr) : Prop :=
  ∀ value, EvalExpr state expr value context.functions ↔
    ∃ coreValue, ValuesRelated runtime value coreValue ∧
      Core.Expression.eval runtime store lowered = some coreValue

/-- The Boolean case is shared by contract clauses and trace events. -/
theorem ExpressionAgreement.true_iff {context runtime state expr store lowered}
    (agree : ExpressionAgreement context runtime state expr store lowered) :
    EvalExpr state expr (.bool true) context.functions ↔
      Core.Expression.eval runtime store lowered = some (Imperative.HasBool.ttVal runtime) := by
  constructor
  · intro holds
    obtain ⟨value, embedded, eval⟩ := (agree _).mp holds
    have eq : Lambda.SemValue.ofBool runtime.model.tcInterp true = value :=
      Option.some.inj embedded
    exact eval.trans (by rw [← eq]; rfl)
  · exact fun eval => (agree _).mpr ⟨_, rfl, eval⟩

/-- Compare native source snapshots and expression results with Core captures
under the chosen Core runtime. No Core interpretation is passed to source rules. -/
def ConditionsRelated (context : ExecutionContext) (runtime : CoreRuntime) (source : Condition)
    (target : Imperative.EventArg Core.Expression) : Prop :=
  EnvsRelated runtime source.state ⟨target.store, target.factory⟩ ∧
  (∀ label ∈ source.label, target.label = label) ∧
  ExpressionAgreement context target.factory source.state source.expression target.store target.expr

def EventsRelated (context : ExecutionContext) (runtime : CoreRuntime) :
    Event → Imperative.Event Core.Expression → Prop
  | .assert source, .assert target | .assume source, .assume target =>
      ConditionsRelated context runtime source target
  | _, _ => False

def TracesRelated (context : ExecutionContext) (runtime : CoreRuntime) (source : Trace)
    (target : Imperative.Trace Core.Expression) : Prop :=
  List.Forall₂ (EventsRelated context runtime) source target

/-- Lowering can emit extra checks. Every source event must still occur in
order, with the same kind, captured values and Boolean meaning. -/
def ObservationsPreserved (context : ExecutionContext) (runtime : CoreRuntime)
    (events : Trace) (trace : Imperative.Trace Core.Expression) : Prop :=
  ∃ observed, List.Sublist observed trace ∧ TracesRelated context runtime events observed

/-! ## What lowering must preserve

Start with a Boole procedure entry satisfying its preconditions. We need a
Core entry admitted by Strata's operational specification, then a matching
run for each failure and each feasible normal return. Divergence alone creates no postcondition.
-/

/-- Core's procedure contract runs a statement list containing one enclosing block. -/
def coreStart (body : Core.Statements) (environment : Imperative.Env Core.Expression) : Core.CoreConfig :=
  .stmts [.block "" body #[]] environment

/-- A failing source prefix must expose a violation in the Core trace. This
includes evaluation errors, which do not emit a Boole assertion. Matching
every intermediate callee frame is stronger than contract transfer needs. -/
def FailureCorrespondence (context : ExecutionContext) (runtime : CoreRuntime)
    (table : String → Option Core.Procedure) (start : Configuration) (core : Core.CoreConfig) : Prop :=
  ∀ events final, Steps start events final context →
    (¬ AssertionsValid events context.functions ∨
      ((∃ reason, final.control = .failure (some reason)) ∧ AssumptionsHold events context.functions)) →
    ∃ trace next, Core.CoreStepStarE table core trace next ∧
      ObservationsPreserved context runtime events trace ∧
      ¬ Imperative.Trace.AssertionsValid Core.Expression (Core.Logic.DenoteBasedInterp runtime.factory) trace

/-- Each feasible normal return needs a reachable Core return. The Core
postcondition must imply the source ensures, and the unchanged globals must
still agree with their entry values. -/
def CompletionCorrespondence (context : ExecutionContext) (runtime : CoreRuntime)
    (table : String → Option Core.Procedure) (start : Configuration) (core : Core.CoreConfig)
    (procedure : Procedure) (target : Core.Procedure) : Prop :=
  ∀ events final, Steps start events ⟨.statements [] none, final⟩ context →
    AssumptionsHold events context.functions →
    ∃ trace result, Core.CoreStepStarE table core trace (.terminal result) ∧
      Imperative.Trace.Reachable Core.Expression (Core.Logic.DenoteBasedInterp runtime.factory) trace ∧
      ObservationsPreserved context runtime events trace ∧
      EnvsRelated runtime final result ∧
      (PostconditionsHold target result →
        EnsuresHold procedure final context.functions) ∧
      ∀ name, name ∉ procedure.modifiedGlobals →
        final.globals.lookup name = start.state.globals.lookup name

/-- Obligations for one checked procedure. The Core environment is a witness
for each admissible Boole entry. Its model must satisfy the visible axioms
and its store must satisfy Strata's procedure entry requirements. -/
def ExecutionCorrespondence (program : AST.Program) (procedure : Procedure)
    (checked : Core.Program) (name : String) : Prop :=
  let context := ExecutionContext.ofProgram program
  -- The operational guarantee concerns the declaration found by name.
  ∃ target coreBody,
    checked.findProcByString? name = some target ∧
    HeadersRelated program.globals procedure target ∧
    target.body = .structured coreBody false ∧

    -- Take an arbitrary entry from the definition of MeetsContract.
    ∀ body, procedure.body = some body →
    ∀ initial : State, initial.WF (procedure.inputs ++ procedure.outputs) →
      initial.globals.map AST.Binding.ofEntry = program.globals →
      let entry := initial.captureEntrySnapshots procedure.modifiedGlobals
      let start := entryConfig body entry (some procedure.name)
      RequiresHold procedure entry context.functions →

      -- The same Core entry must work for both kinds of outcomes.
      ∃ env : Imperative.Env Core.Expression,
        let core := coreStart coreBody env
        StoresRelated env.factory entry env.store ∧
        Core.Specification.ProcEntryEnv (Imperative.Logic.InitEnvWFParams.default Core.Expression)
          name checked target env ∧
        FailureCorrespondence context env.factory checked.findProcByString? start core ∧
        CompletionCorrespondence context env.factory checked.findProcByString? start core
          procedure target

/-! ## Contract transfer

The argument below uses only the two semantic contracts and the correspondence
obligations. It never unfolds the translator.
-/

/-- Contract transfer once entry, failure and return correspondence are established.
This theorem does not assume progress or termination of either program. -/
theorem ExecutionCorrespondence.meetsContract {program : AST.Program} {procedure : Procedure}
    {checked : Core.Program} {name : String}
    (correspondence : ExecutionCorrespondence program procedure checked name)
    (implemented : procedure.body.isSome)
    (correct : ProcedureCorrect checked name) :
    MeetsContract program.globals procedure (ExecutionContext.ofProgram program) := by
  obtain ⟨body, bodyEq⟩ := Option.isSome_iff_exists.mp implemented
  obtain ⟨target, coreBody, found, _, structured, entries⟩ := correspondence
  refine ⟨body, bodyEq, ?_⟩
  intro initial locals _ globals modified entry requires
  obtain ⟨env, _, admitted, failures, returns⟩ := entries body bodyEq initial locals globals requires

  -- Core validates every prefix and checks the postcondition on reachable returns.
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Assertion safety
    intro events final run
    by_contra invalid
    obtain ⟨trace, next, steps, _, bad⟩ := failures events final run (.inl invalid)
    exact bad (correct.prefixValid found structured admitted steps)
  · -- Runtime safety, including errors that emit no assertion event
    intro events reason state run feasible
    obtain ⟨trace, next, steps, _, bad⟩ := failures events _ run (.inr ⟨⟨reason, rfl⟩, feasible⟩)
    exact bad (correct.prefixValid found structured admitted steps)
  · -- Postconditions and the frame condition
    intro events final run feasible
    obtain ⟨trace, result, steps, reachable, _, related, ensures, frame⟩ := returns events final run feasible
    have post := correct.postconditions found structured admitted steps reachable related.1
    exact ⟨ensures post, frame⟩

end Strata.Boole.SOS
