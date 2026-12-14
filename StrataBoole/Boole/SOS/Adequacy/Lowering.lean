/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Adequacy.Simulation
public import StrataBoole.Boole.AST.ASTAdapter
public import StrataBoole.Boole.Typing
public import StrataBoole.Verify
import all StrataBoole.Verify
import Strata.Languages.Core.Typing.Soundness.ProgramAnnotRel
import all StrataBoole.Boole.SOS.Adequacy.Correspondence
import all StrataBoole.Boole.SOS.Contracts
import all StrataBoole.Boole.SOS.Adequacy.Simulation

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.Typing
open Strata.Boole.AST (readProgram Procedure Statement)

/-! # Lowering obligations

Both paths start at the same generated AST. The SOS sees the result of
`readProgram`, while `toCoreProgram` still consumes the generated tree directly.
Once lowering consumes `AST.Program`, the two paths can share that input.
-/

/-- Evidence that the actual three-stage frontend succeeded. The unchecked
program is retained because checker annotation erasure is a bridge obligation. -/
structure CheckedLowering (source : StrataDDM.Program) (options : Core.VerifyOptions) where
  ast : Boole.Program
  unchecked : Core.Program
  checked : Core.Program
  parses : Strata.Boole.getProgram source = .ok ast
  lowers : Strata.Boole.toCoreProgram ast source.globalContext = .ok unchecked
  checks : Strata.Boole.typeCheck source options = .ok checked

/-- The sole frontend relation used by the adequacy statements. Today
the two paths share a generated tree. After migration this can say directly
that lowering and checking `program` produced `checked`. -/
def LowersTo (program : AST.Program) (checked : Core.Program) : Prop :=
  ∃ source options, ∃ lowering : CheckedLowering source options,
    readProgram lowering.ast source.globalContext = .ok program ∧ lowering.checked = checked

/-- The checker sees the lowered declarations *after* insertion of datatype
preambles. Erasing checker annotations must retain those declarations. -/
def CheckerErasureAgreement : Prop :=
  ∀ source options (lowering : CheckedLowering source options),
    lowering.checked.eraseAnnots =
      (withDtPreambles source.globalContext lowering.unchecked).eraseAnnots

/-- Both erasure and operational correctness use this exact checker invocation. -/
theorem CheckedLowering.typechecks {source options} (lowering : CheckedLowering source options) :
    Core.typeCheck options (withDtPreambles source.globalContext lowering.unchecked) =
      .ok lowering.checked := by
  have checked := lowering.checks
  unfold Strata.Boole.typeCheck at checked
  rw [lowering.parses] at checked
  simpa only [Bind.bind, Except.bind, lowering.lowers] using checked

theorem checkerErasureAgreement : CheckerErasureAgreement := by
  intro source options lowering
  exact Core.typeCheck_eraseAnnots _ _ _ _ _ lowering.typechecks

/-- For the checked output, a triple supplies the operational premise
whenever the selected declaration has a structured body. -/
theorem LowersTo.correctOfTriple {program checked name target body opaqueBody}
    (lowered : LowersTo program checked)
    (found : checked.findProcByString? name = some target)
    (structured : target.body = .structured body opaqueBody)
    (triple : Core.Logic.Hoare.Procedure.contractTriple checked
      (Imperative.Logic.InitEnvWFParams.default Core.Expression) name) :
    ProcedureCorrect checked name := by
  obtain ⟨_, _, lowering, _, rfl⟩ := lowered
  exact ProcedureCorrect.ofContractTriple lowering.typechecks found structured triple

/-! ## The open lemmas for one translated procedure

The structures below package witnesses and proofs to supply. The expression
and procedure interfaces are local to this file. In particular, changing
the input to `toCoreExpr` should not affect the simulation proof.
-/

/-- The adapter and translator saw the same expression. The checked
expression can carry inferred types. This syntactic fact alone says
nothing about the values in the two evaluation environments. -/
def TranslatedExpr (expr : AST.Expr) (checked : Core.Expression.Expr) : Prop :=
  ∃ raw scope translation lowered,
    AST.readExpr scope raw = .ok expr ∧
    (Boole.toCoreExpr raw).run' translation = .ok lowered ∧
    Lambda.LExpr.eraseTypes checked = Lambda.LExpr.eraseTypes lowered

/-- Match the whole block because one declaration can introduce several
locals. `toCoreBlock` handles groups of declarations and delegates the other
statements to `toCoreStmt`. The procedure translator wraps a nonempty body
in the named block that catches early exits. -/
def TranslatedBody (name : String) (body : List Statement) (checked : Core.Statements) : Prop :=
  ∃ raw scope translation lowered,
    AST.readBlock scope raw = .ok body ∧
    (Boole.toCoreBlock raw).run' translation = .ok lowered ∧
    Core.Statements.eraseAnnots checked = Core.Statements.eraseAnnots
      (match lowered with | [] => [] | stmts => [.block name stmts .empty])

/-- The proof chooses the evaluation sites it needs. This lets it require
the right lexical scope, model and definedness at a site. It must exhibit
such a site for each clause below. The step proof can use the same lemma
for expressions encountered in the body. -/
structure ExpressionLemmas (context : ExecutionContext) where
  site : State → AST.Expr → Imperative.Env Core.Expression → Core.Expression.Expr → Prop
  syntaxMatch : ∀ {state expr env lowered}, site state expr env lowered → TranslatedExpr expr lowered
  agreement : ∀ {state expr env lowered}, site state expr env lowered →
    TranslatedExpr expr lowered → ExpressionAgreement context env.factory state expr env.store lowered

/-- The entry lemma constructs an admitted Core environment. Every Core
precondition must follow from a Boole requirement, including free ones.
The proof below handles the passage from matching expressions to truth. -/
structure EntryMatch {program : AST.Program}
    (expressions : ExpressionLemmas (ExecutionContext.ofProgram program))
    (procedure : Procedure) (checked : Core.Program) (name : String)
    (target : Core.Procedure) (body : Core.Statements)
    (state : State) (env : Imperative.Env Core.Expression) : Prop where
  sourceEntry : ∃ initial : State, initial.WF (procedure.inputs ++ procedure.outputs) ∧
    initial.globals.map AST.Binding.ofEntry = program.globals ∧
    state = initial.captureEntrySnapshots procedure.modifiedGlobals
  store : StoresRelated env.factory state env.store
  factory : env.factory.factory = checked.factoryBeforeProcedure name
  -- Core includes inputs, outputs and old inout bindings in this list.
  bindings : ∀ id ty, (id, ty) ∈ Core.Specification.procVerifyInitIdents target →
    ∃ value, env.store id = some value ∧
      Imperative.HasVal.valueOfTy env.factory value (Lambda.LTy.forAll [] ty)
  old : ∀ id ∈ ListMap.keys target.header.getInoutParams,
    env.store id = env.store (Core.CoreIdent.mkOld id.name)
  axioms : Core.Specification.AxiomsBeforeProcedureDecl name checked env
  wellFormed : Core.Logic.BlockInitEnvWF (Imperative.Logic.InitEnvWFParams.default Core.Expression)
    [.block "" body #[]] env
  requires : ∀ label check, (label, check) ∈ target.spec.preconditions.toList →
    ∃ expr sourceLabel free range, .requires expr sourceLabel free range ∈ procedure.specs ∧
      expressions.site state expr env check.expr

/-- A normal return must provide a checked counterpart for every non-free
Boole postcondition. Extra Core checks need no source counterpart. -/
def ExpressionLemmas.postconditions {context : ExecutionContext}
    (expressions : ExpressionLemmas context) (procedure : Procedure) (target : Core.Procedure)
    (state : State) (env : Imperative.Env Core.Expression) : Prop :=
  ∀ {expr label range}, .ensures expr label false range ∈ procedure.specs →
    ∃ key check, (key, check) ∈ target.spec.postconditions.toList ∧
      check.attr = .Default ∧ expressions.site state expr env check.expr

/-- For each supported implementation, identify the checked declaration,
match its entry and specs, and give local rules for the translated body.
The directions of the two clause lookups matter. Core may check additional
postconditions, but each non-free Boole ensure needs a Core justification. -/
structure ProcedureLemmas (program : AST.Program) (procedure : Procedure)
    (checked : Core.Program) (name : String) where
  target : Core.Procedure
  coreBody : Core.Statements
  lookup : checked.findProcByString? name = some target
  header : HeadersRelated program.globals procedure target
  structured : target.body = .structured coreBody false
  bodyMatch : ∀ {body}, procedure.body = some body → TranslatedBody procedure.name body coreBody
  expressions : ExpressionLemmas (ExecutionContext.ofProgram program)
  entry : ∀ initial : State, initial.WF (procedure.inputs ++ procedure.outputs) →
    initial.globals.map AST.Binding.ofEntry = program.globals →
    let state := initial.captureEntrySnapshots procedure.modifiedGlobals
    RequiresHold procedure state (ExecutionContext.ofProgram program).functions →
    ∃ env, EntryMatch expressions procedure checked name target coreBody state env
  statements : ∀ {body state env}, procedure.body = some body →
    TranslatedBody procedure.name body coreBody →
    EntryMatch expressions procedure checked name target coreBody state env →
    RequiresHold procedure state (ExecutionContext.ofProgram program).functions →
    Simulation (ExecutionContext.ofProgram program) env.factory checked.findProcByString?
      (entryConfig body state (some procedure.name)) (coreStart coreBody env) procedure
      (expressions.postconditions procedure target)

/-! ## Assemble the local facts without inspecting the translator -/

/-- A matched Boolean expression has the same truth value at its Core site. -/
private theorem ExpressionLemmas.check {context : ExecutionContext}
    (expressions : ExpressionLemmas context) {state expr env lowered}
    (site : expressions.site state expr env lowered) :
    EvalExpr state expr (.bool true) context.functions ↔
      Core.Expression.eval env.factory env.store lowered =
        some (Imperative.HasBool.ttVal env.factory) :=
  (expressions.agreement site (expressions.syntaxMatch site)).true_iff

namespace ProcedureLemmas
variable {program procedure checked name}
    (facts : ProcedureLemmas program procedure checked name)
include facts

/-- Assemble Strata's entry predicate. The structured block already
supplies evaluator and store well-formedness. No CFG case is possible. -/
private theorem admitted {state env}
    (matched : EntryMatch facts.expressions procedure checked name facts.target facts.coreBody state env)
    (requires : RequiresHold procedure state (ExecutionContext.ofProgram program).functions) :
    Core.Specification.ProcEntryEnv (Imperative.Logic.InitEnvWFParams.default Core.Expression)
      name checked facts.target env := by
  refine ⟨?_, matched.axioms, matched.factory⟩
  refine {
    toWellFormedSemanticEval := matched.wellFormed.toWellFormedSemanticEval
    storeValues := matched.wellFormed.storeWellDefined
    storeDefinedAndWellTyped := matched.bindings
    oldInoutMatchesInout := matched.old
    preconditionsHold := ?_
    structuredBodyWF := ?_
    cfgBodyWF := ?_ }
  · intro label check mem
    obtain ⟨_, _, _, _, source, site⟩ := matched.requires label check mem
    exact (facts.expressions.check site).mp (requires _ source)
  · intro body opq shape
    rw [facts.structured] at shape
    cases shape
    exact matched.wellFormed
  · intro cfg opq shape
    rw [facts.structured] at shape
    contradiction

private theorem post (state : State) (result : Imperative.Env Core.Expression)
    (matched : facts.expressions.postconditions procedure facts.target state result)
    (ensures : PostconditionsHold facts.target result) :
    EnsuresHold procedure state (ExecutionContext.ofProgram program).functions := by
  intro clause mem
  cases clause with
  | ensures expr label free range =>
    cases free with
    | true => trivial
    | false =>
      obtain ⟨key, check, target, mandatory, site⟩ := matched mem
      exact (facts.expressions.check site).mpr (ensures key check target mandatory)
  | _ => trivial

/-- The checked declaration supplies the header. For each source entry, use
the same environment for its contract, failed prefixes and normal returns. -/
theorem correspondence : ExecutionCorrespondence program procedure checked name := by
  refine ⟨facts.target, facts.coreBody, facts.lookup,
    facts.header, facts.structured, ?_⟩
  intro body bodyEq initial locals globals state start requires
  obtain ⟨env, matched⟩ := facts.entry initial locals globals requires
  have sim := facts.statements bodyEq (facts.bodyMatch bodyEq) matched requires
  exact ⟨env, matched.store, facts.admitted matched requires, sim.failures,
    sim.returns facts.post⟩

end ProcedureLemmas

/-- Remaining work for the actual pipeline. The checker erasure equality
is available when extracting the checked declaration and its expressions. -/
def LoweringLemmas (supported : AST.Program → Procedure → Prop) : Prop :=
  ∀ {source options} (lowering : CheckedLowering source options) program name procedure,
    readProgram lowering.ast source.globalContext = .ok program →
    ProgramWellFormed program →
    program.findProcedure? name = some procedure →
    procedure.body.isSome →
    supported program procedure →
    lowering.checked.eraseAnnots =
      (withDtPreambles source.globalContext lowering.unchecked).eraseAnnots →
    Nonempty (ProcedureLemmas program procedure lowering.checked name)

/-- Unpack the concrete pipeline here so the main proof never inspects
the generated AST, translation state or datatype preambles. -/
theorem LowersTo.correspondence {supported : AST.Program → Procedure → Prop}
    {program checked name procedure} (lowered : LowersTo program checked)
    (lemmas : LoweringLemmas supported) (wf : ProgramWellFormed program)
    (found : program.findProcedure? name = some procedure)
    (implemented : procedure.body.isSome) (allowed : supported program procedure) :
    ExecutionCorrespondence program procedure checked name := by
  obtain ⟨source, options, lowering, parsed, rfl⟩ := lowered
  obtain ⟨facts⟩ := lemmas lowering program name procedure parsed wf found implemented allowed
    (checkerErasureAgreement source options lowering)
  exact facts.correspondence

end Strata.Boole.SOS
