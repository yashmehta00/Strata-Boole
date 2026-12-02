/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Batteries.Data.List.Basic
public import StrataBoole.Boole
public import StrataBoole.Boole.Semantics.Values

/-! Source-owned mathematical values and expression rules for the int/bool
fragment. Builtins have fixed Lean meanings; no model or factory is a parameter.
Core-specific representations belong only to Adequacy.lean. Reals and other
mathematical domains will use Mathlib when added, not replacement constructions.
The syntax remains the existing generated Boole AST. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open StrataDDM

abbrev Statement := BooleDDM.Statement SourceRange
abbrev Block := BooleDDM.Block SourceRange
/-- The shared carrier universe is larger than this execution fragment. -/
def TypeInFragment : ValueType → Prop
  | .int | .bool => True
  | _ => False

/-- Read an int/bool source type; other types are outside this fragment. -/
def sourceSort : Boole.Type → Option ValueType
  | .int _ => some .int
  | .bool _ => some .bool
  | _ => none

/-- The local store, in Boole binding order. This one list supports positional
expression references and named assignment; there is no separate environment of
locations. No globals or call frames are implemented in this fragment. -/
structure State where
  locals : List (String × Value) := []

def State.lookup (state : State) (name : String) : Option Value :=
  state.locals.findSome? fun (key, value) => if key = name then some value else none

def State.update (state : State) (name : String) (value : Value) : State :=
  ⟨state.locals.map fun (key, previous) => (key, if key = name then value else previous)⟩

def State.declare (state : State) (name : String) (value : Value) : State :=
  ⟨state.locals ++ [(name, value)]⟩

/-- The scope boundary needs names, not a snapshot of their old values. -/
def State.names (state : State) : List String :=
  state.locals.map Prod.fst

/-- Keep current values of entry variables and remove block-local declarations.
Fresh declarations and type-preserving assignments are enforced by `Step`. -/
def State.leaveScope (state : State) (entryNames : List String) : State :=
  ⟨state.locals.filter fun (name, _) => entryNames.contains name⟩

/-- Project current runtime entries to their name/type declarations. -/
def State.bindings (state : State) : List VarDecl :=
  state.locals.map VarDecl.ofEntry

/-- Compare against an independently supplied static context. Deriving a context
from the final store alone would hide type-changing assignments. -/
def State.WF (bindings : List VarDecl) (state : State) : Prop :=
  (bindings.map VarDecl.name).Nodup ∧ state.bindings = bindings ∧
  ∀ binding ∈ bindings, TypeInFragment binding.sort

/-- Closed source operations, not names resolved through a backend factory. -/
inductive UnaryOp where
  | intNeg | boolNot
  deriving DecidableEq, Repr

def UnaryOp.argument : UnaryOp → ValueType
  | .intNeg => .int
  | .boolNot => .bool

abbrev UnaryOp.result := UnaryOp.argument

def UnaryOp.apply : UnaryOp → Value → Option Value
  | .intNeg, .int n => some (.int (-n))
  | .boolNot, .bool b => some (.bool (!b))
  | _, _ => none

inductive BinaryOp where
  | intAdd | intSub | intMul | intLt | intLe | intGt | intGe
  | boolAnd | boolOr | boolImplies | boolEquiv
  deriving DecidableEq, Repr

def BinaryOp.argument : BinaryOp → ValueType
  | .boolAnd | .boolOr | .boolImplies | .boolEquiv => .bool
  | _ => .int

def BinaryOp.result : BinaryOp → ValueType
  | .intAdd | .intSub | .intMul => .int
  | _ => .bool

def BinaryOp.apply : BinaryOp → Value → Value → Option Value
  | .intAdd, .int a, .int b => some (.int (a + b))
  | .intSub, .int a, .int b => some (.int (a - b))
  | .intMul, .int a, .int b => some (.int (a * b))
  | .intLt, .int a, .int b => some (.bool (decide (a < b)))
  | .intLe, .int a, .int b => some (.bool (decide (a ≤ b)))
  | .intGt, .int a, .int b => some (.bool (decide (a > b)))
  | .intGe, .int a, .int b => some (.bool (decide (a ≥ b)))
  | .boolAnd, .bool a, .bool b => some (.bool (a && b))
  | .boolOr, .bool a, .bool b => some (.bool (a || b))
  | .boolImplies, .bool a, .bool b => some (.bool ((!a) || b))
  | .boolEquiv, .bool a, .bool b => some (.bool (a == b))
  | _, _, _ => none

/-- Decode source syntax once, for both typing and evaluation. -/
def unaryOperator : Boole.Expr → Option (UnaryOp × Boole.Expr)
  | .neg_expr _ (.int _) a => some (.intNeg, a)
  | .not _ a => some (.boolNot, a)
  | _ => none

def binaryOperator : Boole.Expr → Option (BinaryOp × Boole.Expr × Boole.Expr)
  | .add_expr _ (.int _) a b => some (.intAdd, a, b)
  | .sub_expr _ (.int _) a b => some (.intSub, a, b)
  | .mul_expr _ (.int _) a b => some (.intMul, a, b)
  | .lt _ (.int _) a b => some (.intLt, a, b)
  | .le _ (.int _) a b => some (.intLe, a, b)
  | .gt _ (.int _) a b => some (.intGt, a, b)
  | .ge _ (.int _) a b => some (.intGe, a, b)
  | .and _ a b => some (.boolAnd, a, b)
  | .or _ a b => some (.boolOr, a, b)
  | .implies _ a b => some (.boolImplies, a, b)
  | .equiv _ a b => some (.boolEquiv, a, b)
  | _ => none

/-- Source declarative typing for the pure fragment. Both conditional branches
are checked, including branches not selected by a particular execution. -/
inductive ExprTyped (bindings : List VarDecl) : Boole.Expr → ValueType → Prop where
  | int : ExprTyped bindings (.natToInt r n) .int
  | true : ExprTyped bindings (.btrue r) .bool
  | false : ExprTyped bindings (.bfalse r) .bool
  | variable : bindings.reverse[index]? = some binding → TypeInFragment binding.sort →
      ExprTyped bindings (.bvar r index) binding.sort
  | unary : unaryOperator e = some (op, a) → ExprTyped bindings a op.argument → ExprTyped bindings e op.result
  | binary : binaryOperator e = some (op, a, b) → ExprTyped bindings a op.argument →
      ExprTyped bindings b op.argument → ExprTyped bindings e op.result
  | equal : sourceSort ty = some sort → ExprTyped bindings a sort → ExprTyped bindings b sort →
      ExprTyped bindings (.equal r ty a b) .bool
  | notEqual : sourceSort ty = some sort → ExprTyped bindings a sort → ExprTyped bindings b sort →
      ExprTyped bindings (.not_equal r ty a b) .bool
  | conditional : sourceSort ty = some sort → ExprTyped bindings c .bool →
      ExprTyped bindings a sort → ExprTyped bindings b sort → ExprTyped bindings (.if r ty c a b) sort

/-- Supported expression syntax is obtained from the typing rules, rather than
maintaining a second inductive grammar. The witnessing context need not be the
actual context; typing in that actual context is required separately. -/
def ExprInFragment (expression : Boole.Expr) : Prop :=
  ∃ bindings sort, ExprTyped bindings expression sort

/-- Atomic source evaluation. Each builtin uses its fixed native meaning.
Nondeterminism belongs to statement transitions, not the meaning of addition. -/
inductive EvalExpr (state : State) : Boole.Expr → Value → Prop where
  | int : EvalExpr state (.natToInt r n) (.int (Int.ofNat n.val))
  | true : EvalExpr state (.btrue r) (.bool true)
  | false : EvalExpr state (.bfalse r) (.bool false)
  | variable : state.locals.reverse[index]? = some (name, value) → TypeInFragment value.sort →
      EvalExpr state (.bvar r index) value
  | unary : unaryOperator e = some (op, a) → EvalExpr state a x → op.apply x = some value →
      EvalExpr state e value
  | binary : binaryOperator e = some (op, a, b) →
      EvalExpr state a x → EvalExpr state b y → op.apply x y = some value → EvalExpr state e value
  | equal : sourceSort ty = some sort → EvalExpr state a x → EvalExpr state b y →
      x.sort = sort → y.sort = sort → (result = true ↔ x = y) →
      EvalExpr state (.equal r ty a b) (.bool result)
  | notEqual : sourceSort ty = some sort → EvalExpr state a x → EvalExpr state b y →
      x.sort = sort → y.sort = sort → (result = true ↔ x ≠ y) →
      EvalExpr state (.not_equal r ty a b) (.bool result)
  | iteTrue : EvalExpr state c (.bool true) → sourceSort ty = some value.sort → EvalExpr state a value →
      EvalExpr state (.if r ty c a b) value
  | iteFalse : EvalExpr state c (.bool false) → sourceSort ty = some value.sort → EvalExpr state b value →
      EvalExpr state (.if r ty c a b) value

/-- A statement to prove, not an established determinism theorem. -/
def ExpressionDeterminism : Prop :=
  ∀ state expression first second,
    EvalExpr state expression first → EvalExpr state expression second → first = second

end Strata.Boole.SOS
