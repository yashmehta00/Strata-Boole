# Boole Hoare verification

The active Hoare implementation compiles the Boole AST to predicate transformers
and exposes their verification conditions through Lean's `vcgen`.
See [the current design and examples](../StrataBoole/Boole/Hoare/Hoare.md).

The previous direct-Core route (`HoareLift`, the hand-written Core `max2` proof,
and `Hoare.Compatibility`) has been removed from this branch. Its history remains
on the backup branches. We now intend to connect the Boole Hoare rules to an
independent SOS and prove that SOS adequate with respect to checked Core.
Those semantic soundness and correspondence theorems are still pending.

The active Hoare modules do not import `Boole/Interpretation/`. Their small native
value/state/expression support lives under `Boole/Hoare/`; retaining it preserves
the existing certificate and `boole_vcgen` examples without reviving the retired
denotational bridge. Core expression denotation remains part of Core itself;
that is distinct from the retired Boole denotational development.

Hoare real values use Mathlib’s `Real` to support higher-level mathematical
proofs. Core uses `Strata.Util.Real`; their correspondence is a separate pending
proof obligation. Exact rational literals embed into the full real carrier.
Real division certificates require a nonzero divisor, since Core leaves the
zero-divisor case unspecified.
