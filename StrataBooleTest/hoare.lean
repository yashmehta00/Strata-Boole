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
