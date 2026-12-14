/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all StrataBoole.Boole.Typing
import all StrataBoole.Boole.AST.ASTAdapter
import all StrataBoole.Boole.AST.BooleAST
import all StrataBoole.Boole.FrontendDraft.NameResolution

import all StrataBoole.Boole.Hoare.Certificate
import all StrataBoole.Boole.Hoare.Compile
import all StrataBoole.Boole.Hoare.Rules
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Hoare.State
import all StrataBoole.Boole.Hoare.Source
import all StrataBoole.Boole.Values
import StrataDDM.Integration.Lean.HashCommands
import StrataBoole.Boole.Hoare.Reflect
meta import StrataBoole.Boole.Hoare.Reflect
meta import StrataBoole.Grammar
meta import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

namespace Strata.Boole.Hoare.RealTest
open Strata.Boole.Semantics

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option experimental.vcgen true
open scoped Std.WP

-- Inputs and havoc range over all Mathlib reals, including irrational values.
example : ValueType.real.Carrier = _root_.Real := rfl

private def maximum :=
#strata
program Boole;
procedure real_max(x: real, y: real) returns (r: real)
spec { ensures r >= x && r >= y; ensures r == x || r == y; }
{ if (x >= y) { r := x; } else { r := y; } };
#end

theorem maximum_correct : VerifiedSource (boole% maximum) "real_max" := by
  boole_vcgen
  grind

private def literals :=
#strata
program Boole;
procedure exact_reals() {
  assert 0.1 + 0.2 == 0.3;
  assert 1.25 == frac{5, 4};
  assert -frac{1, 3} * 3.0 == -1.0;
  assert frac{2, 6} == frac{1, 3};
};
#end

theorem literals_correct : VerifiedSource (boole% literals) "exact_reals" := by
  boole_vcgen
  all_goals norm_num

private def operations :=
#strata
program Boole;
procedure real_ops(x: real, y: real) returns (r: real)
spec { requires y != 0.0; ensures r == x; }
{
  assert real.add(x, real.neg(x)) == 0.0;
  assert real.sub(x, x) == 0.0;
  assert real.mul(x, y) == y * x;
  assert real.div(x, y) * y == x;
  assert real.le(x, x) && real.ge(x, x);
  assert !(real.lt(x, x)) && !(real.gt(x, x));
  r := (x div y) * y;
};
#end

theorem operations_correct : VerifiedSource (boole% operations) "real_ops" := by
  boole_vcgen
  all_goals simp_all
  all_goals boole_lift
  all_goals simp_all [mul_comm]
  all_goals apply mul_div_cancel₀
  all_goals assumption

private def globalChoice :=
#strata
program Boole;
var g: real;
procedure real_choice(x: real) returns (r: real)
spec { modifies g; ensures g == old(g) + x; ensures r >= g; }
{
  g := g + x;
  havoc r;
  assume r >= g;
};
#end

theorem globalChoice_correct : VerifiedSource (boole% globalChoice) "real_choice" := by
  boole_vcgen
  grind

-- A zero-input fallback avoids evaluating division in that branch.
private def guardedDivision :=
#strata
program Boole;
procedure guarded_division(a: real, b: real) returns (r: real)
spec { ensures b == 0.0 || r * b == a; }
{
  if (b == 0.0) { r := 0.0; } else { r := a div b; }
};
#end

theorem guarded_division_correct : VerifiedSource (boole% guardedDivision) "guarded_division" := by
  boole_vcgen
  all_goals simp_all
  intro nonzero
  boole_lift
  simp_all

private def invalid :=
#strata
program Boole;
procedure zero_division() { assert (1.0 div 0.0) == 0.0; };
procedure false_sum() { assert 0.1 + 0.2 == 0.4; };
#end

local macro "refute_real_certificate" : tactic => `(tactic| (
  intro h
  cbv at h
  simp only [checked, Prepared.Valid, forValues] at h
  have failure := (h True.intro).le_wp _ rfl
  boole_lift
  all_goals norm_num [Obligation] at failure))

theorem zero_division_rejected : ¬ VerifiedSource (boole% invalid) "zero_division" := by
  refute_real_certificate

theorem false_sum_rejected : ¬ VerifiedSource (boole% invalid) "false_sum" := by
  refute_real_certificate

private def invalidFraction :=
#strata
program Boole;
procedure invalid_fraction() { assert frac{1, 0} == 0.0; };
#end

example : ((prepareSource (boole% invalidFraction) "invalid_fraction").mapError
    CompileError.message) = .error "fracLit: denominator must be non-zero" := by
  cbv

-- The Hoare compiler uses the source precondition scope even for a hand-built AST.
example : (compileAST {
    commands := [.global ⟨"g", .int⟩ default, .procedure {
      name := "bad_precondition", inputs := [], outputs := [], body := some []
      specs := [.modifies ["g"] default, .requires
        (.binary .eq (.old (.variable (.global "g"))) (.literal (.int 0)))
        none false default] }]
    }).isOk = false := by
  cbv

-- Kernel-checked regression proofs may use classical reasoning, never admissions.
open Lean in
run_cmd do
  for name in [``maximum_correct, ``literals_correct, ``operations_correct,
      ``globalChoice_correct, ``guarded_division_correct, ``zero_division_rejected, ``false_sum_rejected] do
    if (← collectAxioms name).contains ``sorryAx then
      throwError "Real Hoare regression proof {name} depends on sorryAx"

end Strata.Boole.Hoare.RealTest
