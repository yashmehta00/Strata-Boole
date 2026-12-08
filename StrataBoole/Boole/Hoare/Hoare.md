# Proving Boole contracts directly with Hoare

### Weakest-precondition transformers

This folder builds Hoare logic directly from the Boole AST. The aim is to
let Boole develop as its own language while reusing its state and
expression definitions. The independent SOS is being developed separately;
its soundness connection to these predicate transformers remains to be proved.

A **predicate transformer** answers the question we start with in a Hoare
proof. If we want a fact to hold **after** a command, what must hold
**before** it? The compiler builds the transformer recursively from the AST.
Applying it to a postcondition produces a sufficient verification condition.
For annotated loops, this condition uses the supplied invariant and optional
measure; it is not a claim of semantic weakestness or completeness.
Plugging this into Lean's `vcgen`, with the registered Hoare rules, exposes the proof obligations.

In line with Dijkstra's healthiness conditions, each transformer comes with a proof of monotonicity. If postcondition
`P` implies `Q` at every exit, then the weakest precondition for `P`
implies the weakest precondition for `Q`.

### Example

The body of `max2` assigns the larger of its two inputs to `r`.

```text
if x ≥ y then r := x else r := y
ensures r ≥ x ∧ r ≥ y
```

The compiler builds up the overall Transformer object as follows:

```text
xExpr       := Expression.read (.local "x")
yExpr       := Expression.read (.local "y")
guard       := binary .ge xExpr yExpr
assignX     := Transformer.step (Transformer.assignState (.local "r") xExpr)
assignY     := Transformer.step (Transformer.assignState (.local "r") yExpr)
thenBranch  := Transformer.scope assignX
elseBranch  := Transformer.scope assignY
conditional := Transformer.branch (some guard) thenBranch elseBranch
body        := Transformer.block "max2" (Transformer.scope conditional)
```

Let `Q` require `r ≥ x ∧ r ≥ y` on normal completion, and let `s` be a
typed entry state. The scopes introduce no locals and the body has no
labelled exits. The block and scope wrappers therefore leave the
condition unchanged for this example. Unfolding the branch rule gives
the nested transformer calls.

```text
body.transform Q s
  ↔ conditional.transform Q s
  ↔ test (some guard) s
      (thenBranch.transform Q s)
      (elseBranch.transform Q s)
```

Here `test` evaluates the guard in `s` and selects the corresponding
precondition. On the then branch, the assignment requires
`Q none (s[r ↦ x])`. On the else branch, it requires
`Q none (s[r ↦ y])`. The two guarded obligations are therefore

```text
x ≥ y  →  x ≥ x ∧ x ≥ y
x < y  →  y ≥ x ∧ y ≥ y
```

Both follow by arithmetic. For a procedure with a `requires` clause, you may
use that clause as an assumption when proving the condition for its body.

## Running the verifier

```lean
import StrataDDM.Integration.Lean.HashCommands
import StrataBoole.Boole.Hoare.Reflect

open Strata.Boole.Hoare

def maximum :=
#strata
program Boole;
procedure max2(x : int, y : int) returns (r : int)
spec { ensures r >= x && r >= y; }
{ if (x >= y) { r := x; } else { r := y; } };
#end

theorem maximum_correct : VerifiedSource (boole% maximum) "max2" := by
  boole_vcgen <;> grind
```

`boole%` quotes the current parser's program and name context into Lean.
The source entry point converts it into the same
[Boole AST](../AST/BooleAST.lean) that SOS uses. `compileAST` validates the tree
and builds the procedure's transformer. It uses [Typing.lean](../Typing.lean)
for primitive operator sorts, local freshness, write permissions, and the
global scope under `old`.
`VerifiedAST` lets a caller verify a procedure directly from that syntax.
In the example above, the compiler builds a branch from the guard and the two
assignment transformers before `vcgen` runs.

[Rules.lean](Rules.lean) defines what each transformer does and registers the
rules `vcgen` applies. A sequence works backward through its commands.
An assertion adds a goal at that point, while an assumption limits the paths
that continue past it. Havoc checks the continuation for every value it can
choose. For a loop, the compiler records the variables the body may write.
The loop rule checks the invariant at entry and after an iteration, and uses
the invariant with the false guard to prove the condition after the loop.
A supplied measure adds obligations for nonnegativity and decrease.

[Certificate.lean](Certificate.lean) states the procedure-level goal as
`VerifiedSource`. It asks whether the body's transformer, applied to the
ordinary ensures, holds at every typed entry that satisfies the requires.
The `boole_vcgen` tactic reduces the compiler application and hands its
transformer to Lean's `vcgen`. In the example, `grind` finishes the arithmetic.
[Examples.lean](Examples.lean) includes loops, `old` values, and
nondeterministic choices.

## Scope

The verifier supports scalar expressions, structured procedures, local
variables, assignments, global `modifies` and `old`, assertions, assumptions,
havoc, conditionals, while loops, and labelled exits. Calls, for loops,
choose, cover, quantifiers, compound types, and integer division and remainder
are outside the current fragment.

## Semantic status and dependencies

The old direct bridge to Strata's `contractTriple`, its Core-evaluator lifting
lemmas, and its hand-written Core proof examples have been removed on this
branch. The intended route is now:

1. Define Boole’s SOS independently over the shared native carriers and state its relation to Core.
2. Prove the Boole Hoare/compiler rules sound with respect to that SOS.
3. Prove correspondence between Boole SOS and the actual checked Core lowering.

Neither of the last two proofs is supplied by the current certificate API.
`VerifiedSource` currently certifies the generated predicate-transformer
condition, not an established SOS/Core correctness result.

`Boole/Values.lean`, `Boole/State.lean`, and `Boole/Expressions.lean` now provide
one shared value/state foundation and mathematical expression operations for
Hoare and SOS. Hoare's source frontend performs static and contract-access checks;
its statement compiler builds predicate transformers over the shared state.
`Hoare/State.lean` contains procedure entry helpers. Hoare has no separate
expression evaluator or runtime state type; its compiler constructs the shared
read-only expression meanings.
The future tagless command interpretation can use the same expression functions.
Nothing imports `Boole/Interpretation/`; that folder is archived experimental
work, outside this route's build dependencies. The native
carriers include Lean `Nat`, Mathlib `Real` (`ℝ`), and Lean `String`.
Hoare’s `real` is the full real-number type: procedure inputs, uninitialized
locals, and havoc range over arbitrary reals, including irrationals. Decimal
and fraction syntax embeds exact rationals into `ℝ`; it does not restrict the
value domain to rational numbers.

Mathlib is used deliberately for its proof library. Core instead uses
`Strata.Util.Real`. Connecting the two requires a proved correspondence
(an order-preserving field isomorphism preserving rational literals), then
agreement of expression evaluation under the corresponding value/state relation.
That correspondence, the natural-number domain conditions, and the string
carrier agreement are still pending. No such theorem is assumed here.

Real equality, comparisons, and division are noncomputable mathematical
operations. The compiler still specializes concrete source syntax with `cbv`,
stopping at expression/transformer boundaries; `boole_lift` exposes the
resulting mathematical obligations for Mathlib tactics. Static rejection
examples are checked by kernel proofs rather than native evaluation.
General real values print as `<real>` rather than an attempted rational numeral.

Real division generates a sufficient obligation that the divisor is nonzero.
Core’s real models leave division by zero unspecified; the certificates must
not rely on a chosen value for it. The shared `divisionByZero` expression-evaluation error makes the verification
condition false. SOS reports the same failure explicitly as `Config.error`, and
its runtime-safety property requires errors to be unreachable on feasible runs. A zero denominator in `frac{n, d}` is rejected statically, matching
the lowering.

## Sources

- Weakest preconditions, monotonicity, and the derivation of a maximum-of-two
  program in §§3–4. [E. W. Dijkstra, *Guarded Commands, Nondeterminacy and Formal Derivation of Programs* (1975)](https://www.cs.utexas.edu/~EWD/transcriptions/EWD04xx/EWD472.html)
- A small imperative verifier built with a `WP` instance and `@[spec]`
  rules. [Ilya Sergey’s `vcgen` tutorial](https://github.com/ilyasergey/lean-vcgen-tutorial)
