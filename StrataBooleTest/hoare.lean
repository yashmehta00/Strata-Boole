/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all StrataBoole.Boole.Hoare.Examples
meta import Lean.Util.CollectAxioms

-- Build the source-level certificates and counterexamples, and reject admissions
-- in their proof dependencies. These test transformer certificates, not SOS soundness.
open Lean Strata.Boole.Hoare.Examples in
run_cmd do
  for name in [``max2_correct, ``counting_correct, ``framed_correct,
      ``nestedLoops_correct, ``scoped_correct, ``nondeterministic_correct,
      ``toggle_correct, ``add8_correct, ``natAddition_correct, ``localChoice_correct,
      ``unreachable_correct, ``assertionBeforeLoop_rejected,
      ``assertionBeforeAssume_rejected, ``badInvariant_rejected, ``badMeasure_rejected] do
    if (← collectAxioms name).contains ``sorryAx then
      throwError "Hoare regression proof {name} depends on sorryAx"

namespace Strata.Boole.Hoare
private def identityProgram : AST.Program :=
  { commands := [.procedure {
      name := "identity"
      inputs := [⟨"x", .int⟩]
      outputs := [⟨"r", .int⟩]
      body := some [.assign (.local "r") (.variable (.local "x"))]
      specs := [.ensures (.binary .eq (.variable (.local "r")) (.variable (.local "x")))
        none false default] }] }

-- This certificate starts from the target AST without parsing or adapting source.
set_option experimental.vcgen true in
example : VerifiedAST identityProgram "identity" := by
  boole_vcgen

-- An inline claim cannot override a reference's type in a hand-built AST.
private def staleAnnotation : AST.Program :=
  { commands := [.procedure {
      name := "stale"
      inputs := [⟨"x", .int⟩]
      outputs := [⟨"r", .int⟩]
      body := some [.assign (.local "r") (.variable (.local "x") { type? := some .bool })] }] }

example : (prepareAST staleAnnotation "stale").isOk = false := by cbv

end Strata.Boole.Hoare
