/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Mathlib.Basic.Real.Basic
public import StrataBoole.Boole.AST.BooleAST

/-! # Shared native values and declarations for Boole semantics

Maps denote total functions, sequences denote lists, and sets denote
predicates. Real values use Mathlib’s `Real` for access to its mathematical proof library.
Hoare and SOS use these same carriers. Each semantics restricts its own supported
fragment; a shared carrier does not imply shared execution rules.
Core uses `Strata.Util.Real`; correspondence with Mathlib’s `Real` remains future work.
-/

public section
namespace Strata.Boole.Semantics

export Strata.Boole.AST (Variable)

/-- Types with a mathematical interpretation in the current semantics. -/
inductive ValueType where
  | bool | int | nat | real | string | regex
  | bitvec (width : Nat)
  | arrow (domain range : ValueType)
  | map (key value : ValueType)
  | sequence (element : ValueType)
  | set (element : ValueType)
  | pair (first second : ValueType)
  | option (element : ValueType)
  deriving DecidableEq, Repr, Inhabited

instance : BEq ValueType := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq ValueType where
  eq_of_beq := by intro a b h; exact of_decide_eq_true h
  rfl := by intro a; exact decide_eq_true rfl

/-- Failures reported by Boole execution, including defensive checks on
externally supplied states and the legacy evaluator's unsupported cases. -/
inductive RuntimeError where
  | undefinedVariable (reference : Variable)
  | duplicateLocal (name : String)
  | wrongType
  | divisionByZero
  | emptyOption
  | undefinedQuantifier
  | indexOutOfBounds
  | nonExhaustiveMatch
  | unsupportedExpression
  | unsupportedType (type : AST.TypeExpr)
  | invalidCall (procedure : String)
  | functionPrecondition (function : String)
  deriving Repr

/-- Outcome of running a computation whose successful value has type α. -/
abbrev RuntimeResult (α : Type) := Except RuntimeError α

/-- The Lean type of mathematical values denoted by each Boole type. -/
@[expose, reducible] def ValueType.Carrier : ValueType → Type
  | .bool => Bool
  | .int => Int
  | .nat => Nat
  | .real => _root_.Real
  | .string => String
  | .regex => String → Prop
  | .bitvec width => BitVec width
  -- Applying a closure can fail even when constructing it succeeded.
  | .arrow domain range => domain.Carrier → RuntimeResult range.Carrier
  | .map key value => key.Carrier → value.Carrier
  | .sequence element => List element.Carrier
  | .set element => element.Carrier → Prop
  | .pair a b => a.Carrier × b.Carrier
  | .option t => Option t.Carrier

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

@[expose] def Value.pair (x y : Value) : Value := ⟨.pair x.sort y.sort, (x.data, y.data)⟩
@[expose] def Value.some (x : Value) : Value := ⟨.option x.sort, Option.some x.data⟩
@[expose] def Value.none (t : ValueType) : Value := ⟨.option t, Option.none⟩

/-- A declaration after resolving its type to a runtime carrier. -/
structure VarDecl where
  name : String
  sort : ValueType
  deriving DecidableEq, Repr

/-- Recover the corresponding source type from a runtime sort. -/
@[expose] def ValueType.toTypeExpr : ValueType → AST.TypeExpr
  | .bool => .bool | .int => .int | .nat => .nat | .real => .real
  | .string => .string | .regex => .regex | .bitvec w => .bitvec w
  | .arrow a b => .arrow a.toTypeExpr b.toTypeExpr
  | .map k v => .map k.toTypeExpr v.toTypeExpr
  | .sequence a => .sequence a.toTypeExpr
  | .set a => .set a.toTypeExpr
  | .pair a b => .pair a.toTypeExpr b.toTypeExpr
  | .option t => .option t.toTypeExpr

open Strata.Boole.AST (TypeExpr)

/-- Only types with a known carrier can be used for execution. A named type or
parameter needs an interpretation even when nested under a collection or arrow. -/
@[expose] def interpretType : TypeExpr → Option ValueType
  | .bool => some .bool | .int => some .int | .nat => some .nat
  | .real => some .real | .string => some .string | .regex => some .regex
  | .bitvec w => some (.bitvec w)
  | .map k v => ValueType.map <$> interpretType k <*> interpretType v
  | .sequence t => ValueType.sequence <$> interpretType t
  | .set t => ValueType.set <$> interpretType t
  | .arrow a b => ValueType.arrow <$> interpretType a <*> interpretType b
  | .pair a b => ValueType.pair <$> interpretType a <*> interpretType b
  | .option t => ValueType.option <$> interpretType t
  | .named .. | .parameter _ => none
termination_by structural t => t

@[simp] theorem interpretType_toTypeExpr (t : ValueType) :
    interpretType t.toTypeExpr = some t := by
  induction t <;> simp_all [ValueType.toTypeExpr, interpretType]

/-- Conversely, every successful interpretation recovers the original source type. -/
theorem toTypeExpr_of_interpretType {type : TypeExpr} {t : ValueType}
    (ok : interpretType type = some t) : t.toTypeExpr = type := by
  induction type using interpretType.induct generalizing t <;>
    simp [interpretType, Option.map_eq_some_iff] at ok
  all_goals try (subst t; rfl)
  all_goals first
    | (rename_i a b ih jh
       cases ha : interpretType a <;> cases hb : interpretType b <;>
         simp [ha, hb, Seq.seq, Functor.map] at ok
       subst t
       simp [ValueType.toTypeExpr, ih ha, jh hb])
    | (rename_i a ih
       obtain ⟨_, h, rfl⟩ := ok
       simp [ValueType.toTypeExpr, ih h])

theorem ValueType.toTypeExpr_injective : Function.Injective ValueType.toTypeExpr := by
  intro a b h
  simpa using congrArg interpretType h

/-- Operator signatures compare source types with `==`. For interpreted
types this comparison is exact, including nested collection types. -/
@[simp] theorem ValueType.toTypeExpr_beq (a b : ValueType) :
    (a.toTypeExpr == b.toTypeExpr) = true ↔ a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all [toTypeExpr, BEq.beq, TypeExpr.equal]

/-- Forget the payload of a store entry when typing the state. -/
def _root_.Strata.Boole.AST.Binding.ofEntry (entry : String × Value) : AST.Binding :=
  ⟨entry.1, entry.2.sort.toTypeExpr⟩

instance : Repr Value where
  reprPrec value _ := match value with
    | .int n => repr n | .bool b => repr b | .nat n => repr n
    | .real _ => Std.Format.text "<real>" | .string t => repr t | .bitvec _ b => repr b
    | other => Std.Format.text s!"<value of {repr other.sort}>"

end Strata.Boole.Semantics

namespace Strata.Boole.AST
open Strata.Boole.Semantics

/-- Exact real literals share a cast with the Hoare compiler. Keeping the cast
opaque to `cbv` lets reflection reduce syntax without unfolding Mathlib reals. -/
@[cbv_opaque, expose] noncomputable def rationalReal (value : Rat) : _root_.Real := (value : _root_.Real)

/-- Interpret a source literal as a runtime value. -/
@[expose] noncomputable def Literal.toValue : Literal → Value
  | .bool value => .bool value
  | .int value => .int value
  | .nat value => .nat value
  | .real value => .real (rationalReal value)
  | .string value => .string value
  | .bitvec width value => .bitvec width value

end Strata.Boole.AST
