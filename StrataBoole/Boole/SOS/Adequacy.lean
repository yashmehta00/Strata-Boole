/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Adequacy.Lowering
import all StrataBoole.Boole.SOS.Adequacy.Correspondence

/-! # Adequacy of Boole lowering

For an implemented Boole procedure p and its checked Core counterpart q,
the proof has two entry points:

* Execution correspondence and ProcedureCorrect(q) give MeetsContract(p).
* Strata turns contractTriple(q) into ProcedureCorrect(q) for the
  structured procedure identified by correspondence. Checker soundness
  supplies the required monotypes.

Both paths are proved below conditional on the same open goal, `LoweringLemmas`.
Only `Lowering.lean` needs to know how the translator and checker are invoked.
-/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Typing
open Strata.Boole.AST (Procedure)

/-- Both statements quantify over the same checked output and implemented
source procedure. A proof may restrict its scope without changing Boole typing. -/
def AdequacyFrom (correct : Core.Program → String → Prop)
    (supported : AST.Program → Procedure → Prop) : Prop :=
  ∀ program checked name procedure,
    LowersTo program checked →
    ProgramWellFormed program →
    program.findProcedure? name = some procedure →
    procedure.body.isSome →
    supported program procedure →
    correct checked name →
    MeetsContract program.globals procedure (ExecutionContext.ofProgram program)

/-- The main goal uses Strata's operational guarantee directly. -/
abbrev OperationalAdequacyStatement
    (supported : AST.Program → Procedure → Prop := fun _ _ => True) : Prop :=
  AdequacyFrom ProcedureCorrect supported

/-- The original Hoare formulation follows from the operational one. -/
abbrev AdequacyStatement
    (supported : AST.Program → Procedure → Prop := fun _ _ => True) : Prop :=
  AdequacyFrom (fun checked name => Core.Logic.Hoare.Procedure.contractTriple checked
    (Imperative.Logic.InitEnvWFParams.default Core.Expression) name) supported

/-- The remaining lowering goal. Restrict the proof to supported procedures
until the language provides interpretations and checks for the other cases. -/
def ExecutionCorrespondenceStatement
    (supported : AST.Program → Procedure → Prop := fun _ _ => True) : Prop :=
  ∀ program checked name procedure,
    LowersTo program checked →
    ProgramWellFormed program →
    program.findProcedure? name = some procedure →
    procedure.body.isSome →
    supported program procedure →
    ExecutionCorrespondence program procedure checked name

/-- Transfer trace safety and return guarantees to the source contract. -/
theorem operationalAdequacyOfExecutionCorrespondence
    {supported : AST.Program → Procedure → Prop}
    (bridge : ExecutionCorrespondenceStatement supported) :
    OperationalAdequacyStatement supported := by
  intro program checked name procedure lowered wf found implemented allowed correct
  exact (bridge program checked name procedure lowered wf found implemented allowed).meetsContract
    implemented correct

/-- The checked program and structured body come from the same lowering.
No additional typing or procedure-lookup premise is needed from the caller. -/
theorem adequacyOfExecutionCorrespondence
    {supported : AST.Program → Procedure → Prop}
    (bridge : ExecutionCorrespondenceStatement supported) : AdequacyStatement supported := by
  intro program checked name procedure lowered wf found implemented allowed triple
  obtain ⟨target, body, lookup, _, structured, _⟩ :=
    bridge program checked name procedure lowered wf found implemented allowed
  exact operationalAdequacyOfExecutionCorrespondence bridge
    program checked name procedure lowered wf found implemented allowed
    (lowered.correctOfTriple lookup structured triple)

/-- Discharge the remaining correspondence premise using the translator-specific
lemmas and the proved erasure theorem. -/
theorem executionCorrespondenceOfLoweringLemmas
    {supported : AST.Program → Procedure → Prop}
    (lemmas : LoweringLemmas supported) : ExecutionCorrespondenceStatement supported := by
  intro program checked name procedure lowered wf found implemented allowed
  exact lowered.correspondence lemmas wf found implemented allowed

/-- Operational adequacy, conditional only on the local lowering obligations. -/
theorem operationalAdequacyOfLoweringLemmas
    {supported : AST.Program → Procedure → Prop}
    (lemmas : LoweringLemmas supported) : OperationalAdequacyStatement supported :=
  operationalAdequacyOfExecutionCorrespondence (executionCorrespondenceOfLoweringLemmas lemmas)

/-- The contract-triple corollary has exactly the same open obligations. -/
theorem adequacyOfLoweringLemmas
    {supported : AST.Program → Procedure → Prop}
    (lemmas : LoweringLemmas supported) : AdequacyStatement supported :=
  adequacyOfExecutionCorrespondence (executionCorrespondenceOfLoweringLemmas lemmas)

end Strata.Boole.SOS
