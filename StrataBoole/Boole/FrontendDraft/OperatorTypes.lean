/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Typing
import all StrataBoole.Boole.Typing
import all StrataBoole.Boole.AST.BooleAST

/-! Operator inference for annotation and for the legacy Hoare compiler. -/
public section
namespace Strata.Boole.Typing
open Strata.Boole.AST

/-- Operator signatures are computed from the children. An invalid
combination has no result, even if the parent claims a type. -/
@[expose] def unaryResult : UnaryOp → TypeExpr → Option TypeExpr
  | .neg, .int => some .int
  | .neg, .real => some .real
  | .neg, .bitvec w | .bitNot, .bitvec w => some (.bitvec w)
  | .asUInt, .bitvec _ | .asSInt, .bitvec _ => some .int
  | .intToBitvec w, .int => some (.bitvec w)
  | .not, .bool => some .bool
  | .intToNat, .int => some .nat
  | .natToInt, .nat | .seqLength, .sequence _ => some .int
  | .mapConst k, v => some (.map k v)
  | .seqDropFirst, .sequence t => some (.sequence t)
  | .fst, .pair a _ => some a
  | .snd, .pair _ b => some b
  | .isPair, .pair .. | .isSome, .option _ => some .bool
  | .optionSome, t => some (.option t)
  | .optionGet, .option t => some t
  | _, _ => none

@[expose] def binaryResult (op : BinaryOp) (a b : TypeExpr) : Option TypeExpr :=
  let numeric := match a with
    | .int | .nat | .real | .bitvec _ => true
    | _ => false
  match op with
  | .add | .sub | .mul | .div => if a == b && numeric then some a else none
  | .lt | .le | .gt | .ge => if a == b && numeric then some .bool else none
  | .eq | .ne => if a == b then some .bool else none
  | .and | .or | .implies | .iff =>
    if a == .bool && b == .bool then some .bool else none
  | .pair => some (.pair a b)
  | _ => match op, a with
    | .mod, .int | .mod, .nat | .mod, .bitvec _
    | .bitAnd, .bitvec _ | .bitOr, .bitvec _ | .bitXor, .bitvec _
    | .shl, .bitvec _ | .logicalShr, .bitvec _ | .arithmeticShr, .bitvec _
    | .signedDiv, .bitvec _ | .signedMod, .bitvec _
    | .seqAppend, .sequence _ => if a == b then some a else none
    | .signedLt, .bitvec _ | .signedLe, .bitvec _
    | .signedGt, .bitvec _ | .signedGe, .bitvec _
    | .extEq, .map .. => if a == b then some .bool else none
    | .mapGet, .map k v => if k == b then some v else none
    | .getOrElse, .option t => if t == b then some t else none
    | .seqBuild, .sequence t => if t == b then some a else none
    | .seqContains, .sequence t => if t == b then some .bool else none
    | .seqSelect _, .sequence t => if TypeExpr.int == b then some t else none
    | .seqTake _, .sequence _ | .seqDrop _, .sequence _ => if TypeExpr.int == b then some a else none
    | _, _ => none

@[expose] def ternaryResult (op : TernaryOp) (a b c : TypeExpr) : Option TypeExpr :=
  match op, a with
  | .mapSet, .map k v => if k == b && v == c then some a else none
  | .seqUpdate _, .sequence t => if TypeExpr.int == b && t == c then some a else none
  | .seqSubrange, .sequence _ => if TypeExpr.int == b && TypeExpr.int == c then some a else none
  | _, _ => none

-- TypeExpr has a hand-written comparison because named types contain lists.
private theorem typeEq (a : TypeExpr) : ∀ b, a.equal b = true ↔ a = b := by
  induction a using TypeExpr.rec
    (motive_2 := fun xs => ∀ ys, TypeExpr.equalArgs xs ys = true ↔ xs = ys) <;>
    (first | intro b | rename_i b) <;> cases b <;> simp_all [TypeExpr.equal, TypeExpr.equalArgs]

@[local simp] private theorem typeBEq (a b : TypeExpr) : (a == b) = true ↔ a = b :=
  typeEq a b

theorem unaryResult_iff (op : UnaryOp) (a t : TypeExpr) :
    unaryResult op a = some t ↔ UnaryTyped op a t := by
  cases op <;> cases a <;> simp [unaryResult, UnaryTyped]

set_option maxHeartbeats 1200000 in
theorem binaryResult_iff (op : BinaryOp) (a b t : TypeExpr) :
    binaryResult op a b = some t ↔ BinaryTyped op a b t := by
  cases op <;> cases a <;>
    simp [binaryResult, BinaryTyped, Numeric]

theorem ternaryResult_iff (op : TernaryOp) (a b c t : TypeExpr) :
    ternaryResult op a b c = some t ↔ TernaryTyped op a b c t := by
  cases op <;> cases a <;>
    simp [ternaryResult, TernaryTyped, and_assoc]

end Strata.Boole.Typing
