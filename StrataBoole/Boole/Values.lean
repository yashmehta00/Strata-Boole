/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Mathlib.Basic.Real.Basic

/-! # Shared native values and declarations for Boole semantics

Maps denote total functions, sequences denote lists, and sets denote
predicates. Real values use Mathlib’s `Real` for access to its mathematical proof library.
Hoare and SOS use these same carriers. Each semantics restricts its own supported
fragment; a shared carrier does not imply shared execution rules.
Core uses `Strata.Util.Real`; correspondence with Mathlib’s `Real` remains future work.
-/

public section
namespace Strata.Boole.Semantics

/-- Source type codes, independent of Core and of any execution semantics. -/
inductive ValueType where
  | bool | int | nat | real | string | regex
  | bitvec (width : Nat)
  | arrow (domain range : ValueType)
  | map (key value : ValueType)
  | sequence (element : ValueType)
  | set (element : ValueType)
  deriving DecidableEq, Repr, Inhabited

instance : BEq ValueType := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq ValueType where
  eq_of_beq := by intro a b h; exact of_decide_eq_true h
  rfl := by intro a; exact decide_eq_true rfl

/-- The Lean type of mathematical values denoted by each Boole type. -/
@[expose, reducible] def ValueType.Carrier : ValueType → Type
  | .bool => Bool
  | .int => Int
  | .nat => Nat
  | .real => _root_.Real
  | .string => String
  | .regex => String → Prop
  | .bitvec width => BitVec width
  | .arrow domain range => domain.Carrier → range.Carrier
  | .map key value => key.Carrier → value.Carrier
  | .sequence element => List element.Carrier
  | .set element => element.Carrier → Prop

/-- A source value paired with its native mathematical carrier. The type code
ensures that an integer contains an Int, a sequence contains a List, and so on. -/
structure Value where
  sort : ValueType
  data : sort.Carrier

@[expose, match_pattern] def Value.int (value : Int) : Value := ⟨.int, value⟩
@[expose, match_pattern] def Value.bool (value : Bool) : Value := ⟨.bool, value⟩
@[expose, match_pattern] def Value.nat (value : Nat) : Value := ⟨.nat, value⟩
@[expose, match_pattern] def Value.string (value : String) : Value := ⟨.string, value⟩
@[expose, match_pattern] def Value.real (value : _root_.Real) : Value := ⟨.real, value⟩
@[expose, match_pattern] def Value.bitvec (width : Nat) (value : BitVec width) : Value := ⟨.bitvec width, value⟩

/-- Named references distinguish local and global variables. -/
inductive Variable where
  | global (name : String)
  | local (name : String)
  deriving DecidableEq, Repr

/-- A static source declaration, independent of any current runtime value. -/
structure VarDecl where
  name : String
  sort : ValueType
  deriving DecidableEq, Repr

/-- Forget a runtime entry's payload, retaining its name and current type. -/
def VarDecl.ofEntry (entry : String × Value) : VarDecl :=
  ⟨entry.1, entry.2.sort⟩

instance : Repr Value where
  reprPrec value _ := match value with
    | .int n => repr n | .bool b => repr b | .nat n => repr n
    | .real _ => Std.Format.text "<real>" | .string t => repr t | .bitvec _ b => repr b
    | other => Std.Format.text s!"<value of {repr other.sort}>"

end Strata.Boole.Semantics
