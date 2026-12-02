/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole
public import StrataBoole.Verify
public import StrataBoole.Boole.Hoare.Reflect

/-! ## Strata Boole Public Interface

Parsing, translation to Core, verification, and pretty-printing for the Boole
dialect of Strata.

### `import StrataBoole`

- **Types**: `Strata.Boole.Type`, `Strata.Boole.Expr`, `Strata.Boole.Program`
- **Parsing**: `Strata.Boole.getProgram`
- **Translation**: `Strata.Boole.toCoreProgram`
- **Type checking**: `Strata.Boole.typeCheck`
- **Verification**: `Strata.Boole.verify`
- **VC generation**: `Strata.Boole.genVCs`
- **Pretty-printing**: `Strata.Boole.formatProgram`

### `import StrataBoole.Nat` (specification only)

- **Binary nat library as a Core-syntax spec**: `Strata.BooleNat.natLibrary`,
  `Strata.BooleNat.prepend`.  The implementation is `natCorePreamble` in
  `StrataBoole/Verify.lean`; nothing imports this module.  `lake build StrataBoole.Nat`.

### Boole Hoare certificates

`StrataBoole.Boole.Hoare.Reflect` provides `boole%`, `VerifiedSource` and
`boole_vcgen` over the independent Boole predicate transformers. Their connection
to the planned SOS is a pending soundness proof; the old direct Core-triple
bridge has been removed. See `StrataBoole/Boole/Hoare/Hoare.md`.

### `import StrataBoole.MetaVerifier`

The `gen_smt_vcs_boole` tactic and `Strata.smtVCsCorrectBoole` are available
by importing `StrataBoole.MetaVerifier` directly.
-/
