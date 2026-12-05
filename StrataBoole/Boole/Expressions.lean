/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.State
public import StrataBoole.Boole
public import StrataDDM.Util.DecimalRat
import all StrataDDM.Util.DecimalRat
import all StrataBoole.Boole.Values

/-! Shared mathematical expression meanings. They are read-only state functions,
not a command interpreter or a Core bridge. Mathlib real operations may be
noncomputable. Error results describe undefined evaluation, not SOS fault steps. -/

public section
namespace Strata.Boole.Semantics

noncomputable section


inductive UnaryOp where
  | neg | not | intToNat | natToInt
  deriving DecidableEq, Repr

inductive BinaryOp where
  | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge
  | and | or | implies | iff
  deriving DecidableEq, Repr

/-- Expressions are read-only computations with explicit errors on invalid states. -/
abbrev Expression := State → Except RuntimeError Value

namespace Expression

def read (reference : Variable) : Expression := fun state =>
  let value := state.lookup reference
  match value with
  | some value => .ok value
  | none => .error (.undefinedVariable reference)

/-- Read a value at a requested type, with a checked transport of its carrier. -/
def atType (value : Value) (sort : ValueType) : Except RuntimeError (sort.Carrier) :=
  if h : value.sort = sort then .ok (h ▸ value.data) else .error .wrongType

def unaryValue (op : UnaryOp) (value : Value) : Except RuntimeError Value :=
  match op, value with
  | .neg, .int value => pure (.int (-value))
  | .intToNat, .int value => pure (.nat value.toNat)
  | .natToInt, .nat value => pure (.int (Int.ofNat value))
  | .neg, .bitvec width value => pure (.bitvec width (-value))
  | .neg, .real value => pure (.real (-value))
  | .not, .bool value => pure (.bool (!value))
  | _, _ => throw .wrongType

@[cbv_opaque] def unary (op : UnaryOp) (expression : Expression) : Expression :=
  fun state => (expression state).bind (unaryValue op)

/-- Explicit-result mathematical division. Every input returns a result;
zero has no quotient. This is noncomputable for arbitrary Mathlib reals. -/
def safeDivideReal (numerator denominator : _root_.Real) : Option _root_.Real :=
  if denominator = 0 then none else some (numerator / denominator)

private def equalityValue (op : BinaryOp) (equal : Bool) : Value :=
  .bool (if op == .eq then equal else !equal)

/-- Mathematical interpretation of a binary primitive on native values. -/
def binaryValue (op : BinaryOp) (left right : Value) : Except RuntimeError Value := do
  match op, left, right with
  | .add, .int a, .int b => pure (.int (a + b))
  | .sub, .int a, .int b => pure (.int (a - b))
  | .mul, .int a, .int b => pure (.int (a * b))
  | .lt, .int a, .int b => pure (.bool (decide (a < b)))
  | .le, .int a, .int b => pure (.bool (decide (a ≤ b)))
  | .gt, .int a, .int b => pure (.bool (decide (a > b)))
  | .ge, .int a, .int b => pure (.bool (decide (a ≥ b)))
  | .eq, .int a, .int b | .ne, .int a, .int b => pure (equalityValue op (a == b))
  | .add, .nat a, .nat b => pure (.nat (a + b))
  | .sub, .nat a, .nat b => pure (.nat (a - b))
  | .mul, .nat a, .nat b => pure (.nat (a * b))
  | .div, .nat a, .nat b =>
      if b = 0 then throw .divisionByZero else pure (.nat (a / b))
  | .mod, .nat a, .nat b => pure (.nat (a % b))
  | .lt, .nat a, .nat b => pure (.bool (decide (a < b)))
  | .le, .nat a, .nat b => pure (.bool (decide (a ≤ b)))
  | .gt, .nat a, .nat b => pure (.bool (decide (a > b)))
  | .ge, .nat a, .nat b => pure (.bool (decide (a ≥ b)))
  | .eq, .nat a, .nat b | .ne, .nat a, .nat b => pure (equalityValue op (a == b))
  | .add, .real a, .real b => pure (.real (a + b))
  | .sub, .real a, .real b => pure (.real (a - b))
  | .mul, .real a, .real b => pure (.real (a * b))
  | .div, .real a, .real b =>
      match safeDivideReal a b with
      | some quotient => pure (.real quotient)
      | none => throw .divisionByZero
  | .lt, .real a, .real b => pure (.bool (decide (a < b)))
  | .le, .real a, .real b => pure (.bool (decide (a ≤ b)))
  | .gt, .real a, .real b => pure (.bool (decide (a > b)))
  | .ge, .real a, .real b => pure (.bool (decide (a ≥ b)))
  | .eq, .real a, .real b | .ne, .real a, .real b => pure (equalityValue op (decide (a = b)))
  | _, .bitvec width a, b =>
    let b ← atType b (.bitvec width)
    match op with
    | .add => pure (.bitvec width (a + b))
    | .sub => pure (.bitvec width (a - b))
    | .mul => pure (.bitvec width (a * b))
    | .lt => pure (.bool (decide (a.toNat < b.toNat)))
    | .le => pure (.bool (decide (a.toNat ≤ b.toNat)))
    | .gt => pure (.bool (decide (a.toNat > b.toNat)))
    | .ge => pure (.bool (decide (a.toNat ≥ b.toNat)))
    | .eq | .ne => pure (equalityValue op (decide (a = b)))
    | _ => throw .wrongType
  | .eq, .bool a, .bool b | .ne, .bool a, .bool b => pure (equalityValue op (a == b))
  | .eq, .string a, .string b | .ne, .string a, .string b => pure (equalityValue op (a == b))
  | .and, .bool a, .bool b => pure (.bool (a && b))
  | .or, .bool a, .bool b => pure (.bool (a || b))
  | .implies, .bool a, .bool b => pure (.bool (!a || b))
  | .iff, .bool a, .bool b => pure (.bool (a == b))
  | _, _, _ => throw .wrongType

def conditional (guard yes no : Expression) : Expression := fun state => do
  match ← guard state with
  | .bool true => yes state
  | .bool false => no state
  | _ => throw .wrongType

/-- Only modified globals are read from entry snapshots; locals and other
globals keep their current meaning, including inside a nested `old`. -/
def old (expression : Expression) : Expression := fun state =>
  expression { state with globals := state.snapshots ++ state.globals }

/-- Lift a native value into its read-only denotation. -/
def constant (value : Value) : Expression := fun _ => .ok value

/-- Require the source annotation's type before applying a primitive. -/
def typedUnary (sort : ValueType) (op : UnaryOp) (operand : Expression) : Expression :=
  fun state => do
    let value ← operand state
    if value.sort = sort then unaryValue op value else .error .wrongType

@[expose] def evalBinary (left right : Expression)
    (applyOp : Value → Value → Except RuntimeError Value) : Expression := fun state => do
  let a ← left state
  let b ← right state
  applyOp a b

@[cbv_opaque, expose] def binary (op : BinaryOp) (left right : Expression) : Expression :=
  evalBinary left right (binaryValue op)

/-- Mathematical domain of a read-only expression. -/
def Defined (expression : Expression) (state : State) : Prop :=
  ∃ value, expression state = .ok value

/-- Both operands must have the type specified by the source expression. -/
def typedBinary (sort : ValueType) (op : BinaryOp) (left right : Expression) : Expression :=
  evalBinary left right fun a b =>
    if a.sort = sort ∧ b.sort = sort then binaryValue op a b else .error .wrongType

/-- Check the selected conditional result without evaluating the other arm. -/
def typedConditional (sort : ValueType) (guard yes no : Expression) : Expression :=
  fun state => do
    let value ← conditional guard yes no state
    if value.sort = sort then .ok value else .error .wrongType


end Expression

/-- Decode native source types. Named/abstract type interpretation remains future work. -/
def sourceSort : Boole.Type → Option ValueType
  | .bool _ => some .bool | .int _ => some .int | .nat _ => some .nat
  | .real _ => some .real | .string _ => some .string | .regex _ => some .regex
  | .bv _ width => match width with
    | .W1 _ => some (.bitvec 1) | .W8 _ => some (.bitvec 8)
    | .W16 _ => some (.bitvec 16) | .W32 _ => some (.bitvec 32)
    | .W64 _ => some (.bitvec 64) | .W128 _ => some (.bitvec 128)
    | _ => none
  | .arrow _ a b => ValueType.arrow <$> sourceSort a <*> sourceSort b
  | .Map _ value key => ValueType.map <$> sourceSort key <*> sourceSort value
  | .Sequence _ element => ValueType.sequence <$> sourceSort element
  | .Set _ element => ValueType.set <$> sourceSort element
  | _ => none
termination_by ty => sizeOf ty

/-- A view of one expression node in terms of Boole constructs. The children
are the original subexpressions and are read when their meanings are built. -/
inductive Expr where
  | literal (value : Value)
  | local (index : Nat)
  | global (name : String)
  | unary (op : UnaryOp) (sort : ValueType) (operand : Boole.Expr)
  | binary (op : BinaryOp) (sort : ValueType) (left right : Boole.Expr)
  | conditional (sort : ValueType) (guard yes no : Boole.Expr)
  | old (annotation : Boole.Type) (operand : Boole.Expr)

private def readSort (ty : Boole.Type) : Except RuntimeError ValueType :=
  match sourceSort ty with
  | some sort => .ok sort
  | none => .error .unsupportedExpression

/-- Keep the exact cast abstract during `cbv` compilation of source programs. -/
@[cbv_opaque, expose] def rationalReal (value : Rat) : _root_.Real := (value : _root_.Real)

@[cbv_eval] private theorem decimal_toRat (d : StrataDDM.Decimal) :
    d.toRat = if d.exponent < 0 then mkRat d.mantissa (10 ^ d.exponent.natAbs)
      else Rat.ofInt (d.mantissa * 10 ^ d.exponent.natAbs) := rfl

inductive ExprReadError where
  | unknownGlobal (index : StrataDDM.FreeVarIndex)
  | zeroDenominator
  | unsupported

/-- Read one generated node and its source range. The type resolver can report
errors about annotations and distinguish explicitly typed infix operators. -/
@[expose] def readExprWith
    (sortOf : StrataDDM.SourceRange → Option BinaryOp → Boole.Type → Except ε ValueType)
    (onError : StrataDDM.SourceRange → ExprReadError → ε)
    (names : StrataDDM.GlobalContext) (expr : Boole.Expr) : Except ε (StrataDDM.SourceRange × Expr) :=
  match expr with
  | .natToInt range n => .ok (range, .literal (.int n.val))
  | .btrue range => .ok (range, .literal (.bool true))
  | .bfalse range => .ok (range, .literal (.bool false))
  | .strLit range s => .ok (range, .literal (.string s.val))
  | .realLit range d => .ok (range, .literal (.real (rationalReal (StrataDDM.Decimal.toRat d.val))))
  | .fracLit range numerator denominator =>
    if denominator.val = 0 then .error (onError range .zeroDenominator)
    else .ok (range, .literal (.real (rationalReal (mkRat (Int.ofNat numerator.val) denominator.val))))
  | .bv1Lit range n => .ok (range, .literal (.bitvec 1 (BitVec.ofNat 1 n.val)))
  | .bv8Lit range n => .ok (range, .literal (.bitvec 8 (BitVec.ofNat 8 n.val)))
  | .bv16Lit range n => .ok (range, .literal (.bitvec 16 (BitVec.ofNat 16 n.val)))
  | .bv32Lit range n => .ok (range, .literal (.bitvec 32 (BitVec.ofNat 32 n.val)))
  | .bv64Lit range n => .ok (range, .literal (.bitvec 64 (BitVec.ofNat 64 n.val)))
  | .bv128Lit range n => .ok (range, .literal (.bitvec 128 (BitVec.ofNat 128 n.val)))
  | .bvar range index => .ok (range, .local index)
  | .fvar range index =>
    match names.nameOf? index with
    | some name => .ok (range, .global name)
    | none => .error (onError range (.unknownGlobal index))
  | .not range a => .ok (range, .unary .not .bool a)
  | .neg_expr range ty a => (sortOf range none ty).map (fun sort => (range, .unary .neg sort a))
  | .add_expr range ty a b => (sortOf range (some .add) ty).map (fun sort => (range, .binary .add sort a b))
  | .sub_expr range ty a b => (sortOf range (some .sub) ty).map (fun sort => (range, .binary .sub sort a b))
  | .mul_expr range ty a b => (sortOf range (some .mul) ty).map (fun sort => (range, .binary .mul sort a b))
  | .div_expr range ty a b => (sortOf range (some .div) ty).map (fun sort => (range, .binary .div sort a b))
  | .mod_expr range ty a b => (sortOf range (some .mod) ty).map (fun sort => (range, .binary .mod sort a b))
  | .lt range ty a b => (sortOf range (some .lt) ty).map (fun sort => (range, .binary .lt sort a b))
  | .le range ty a b => (sortOf range (some .le) ty).map (fun sort => (range, .binary .le sort a b))
  | .gt range ty a b => (sortOf range (some .gt) ty).map (fun sort => (range, .binary .gt sort a b))
  | .ge range ty a b => (sortOf range (some .ge) ty).map (fun sort => (range, .binary .ge sort a b))
  | .equal range ty a b => (sortOf range (some .eq) ty).map (fun sort => (range, .binary .eq sort a b))
  | .not_equal range ty a b => (sortOf range (some .ne) ty).map (fun sort => (range, .binary .ne sort a b))
  | .and range a b => .ok (range, .binary .and .bool a b)
  | .or range a b => .ok (range, .binary .or .bool a b)
  | .implies range a b => .ok (range, .binary .implies .bool a b)
  | .equiv range a b => .ok (range, .binary .iff .bool a b)
  | .if range ty guard yes no => (sortOf range none ty).map (fun sort => (range, .conditional sort guard yes no))
  | .nat_toInt range a => .ok (range, .unary .natToInt .nat a)
  | .nat_fromInt range a => .ok (range, .unary .intToNat .int a)
  | .nat_add range a b => .ok (range, .binary .add .nat a b)
  | .nat_sub range a b => .ok (range, .binary .sub .nat a b)
  | .nat_mul range a b => .ok (range, .binary .mul .nat a b)
  | .nat_div range a b => .ok (range, .binary .div .nat a b)
  | .nat_mod range a b => .ok (range, .binary .mod .nat a b)
  | .nat_lt range a b => .ok (range, .binary .lt .nat a b)
  | .nat_le range a b => .ok (range, .binary .le .nat a b)
  | .nat_gt range a b => .ok (range, .binary .gt .nat a b)
  | .nat_ge range a b => .ok (range, .binary .ge .nat a b)
  | .unaryArithReal range (.real_neg _) a => .ok (range, .unary .neg .real a)
  | .binaryArithBasicReal range f a b =>
    let op := match f with | .real_add _ => BinaryOp.add | .real_sub _ => .sub | .real_mul _ => .mul
    .ok (range, .binary op .real a b)
  | .binaryArithDivModReal range (.real_div _) a b =>
    .ok (range, .binary .div .real a b)
  | .binaryCmpBaseReal range f a b =>
    let op := match f with
      | .real_lt _ => BinaryOp.lt | .real_le _ => .le | .real_gt _ => .gt | .real_ge _ => .ge
    .ok (range, .binary op .real a b)
  | .old range ty a => .ok (range, .old ty a)
  | _ => .error (onError default .unsupported)

/-- Read one node for mathematical evaluation using the built-in types. -/
def readExpr (names : StrataDDM.GlobalContext) (expr : Boole.Expr) : Except RuntimeError Expr :=
  (readExprWith (fun _ _ => readSort) (fun _ err => match err with
    | .zeroDenominator => .divisionByZero
    | _ => .unsupportedExpression) names expr).map Prod.snd

def Expr.children : Expr → List Boole.Expr
  | .unary _ _ operand | .old _ operand => [operand]
  | .binary _ _ left right => [left, right]
  | .conditional _ guard yes no => [guard, yes, no]
  | _ => []

/-- The view only returns immediate AST children, so evaluation recurses on
strictly smaller expressions. -/
theorem readExprWith_child_lt
    {sortOf : StrataDDM.SourceRange → Option BinaryOp → Boole.Type → Except ε ValueType}
    {onError : StrataDDM.SourceRange → ExprReadError → ε}
    {names : StrataDDM.GlobalContext} {expr : Boole.Expr} {range : StrataDDM.SourceRange}
    {view : Expr} (decoded : readExprWith sortOf onError names expr = .ok (range, view))
    {child : Boole.Expr} (mem : child ∈ view.children) : sizeOf child < sizeOf expr := by
  unfold readExprWith at decoded
  split at decoded
  all_goals try simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at decoded
  all_goals repeat' (split at decoded <;> try simp only
    [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at decoded)
  all_goals obtain ⟨_, rfl⟩ := decoded
  all_goals simp [Expr.children] at mem
  all_goals
    first
    | subst child; simp +arith
    | rcases mem with rfl | rfl <;> simp +arith
    | rcases mem with rfl | rfl | rfl <;> simp +arith

private theorem readExpr_child_lt {names : StrataDDM.GlobalContext} {expr : Boole.Expr}
    {view : Expr} (decoded : readExpr names expr = .ok view)
    {child : Boole.Expr} (mem : child ∈ view.children) : sizeOf child < sizeOf expr := by
  unfold readExpr Except.map at decoded
  split at decoded <;> simp_all only [Except.ok.injEq, reduceCtorEq]
  next result h =>
    rcases result with ⟨range, result⟩
    subst view
    exact readExprWith_child_lt h mem

private def readLocal (index : Nat) : Expression := fun state => do
  let some name := state.names.reverse[index]? | .error (.unknownBoundVariable index)
  Expression.read (.local name) state

/-- Construct an expression's mathematical meaning from its Boole constructs. -/
def expressionMeaning (expr : Boole.Expr) (names : StrataDDM.GlobalContext) : Expression :=
  match _decoded : readExpr names expr with
  | .error reason => fun _ => .error reason
  | .ok (.literal value) => Expression.constant value
  | .ok (.local index) => readLocal index
  | .ok (.global name) => Expression.read (.global name)
  | .ok (.unary op sort operand) =>
    Expression.typedUnary sort op (expressionMeaning operand names)
  | .ok (.binary op sort left right) =>
    Expression.typedBinary sort op (expressionMeaning left names) (expressionMeaning right names)
  | .ok (.conditional sort guard yes no) =>
    Expression.typedConditional sort (expressionMeaning guard names)
      (expressionMeaning yes names) (expressionMeaning no names)
  | .ok (.old _ operand) => Expression.old (expressionMeaning operand names)
termination_by sizeOf expr
decreasing_by all_goals exact readExpr_child_lt _decoded (by simp [Expr.children])

end

end Strata.Boole.Semantics
