/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Batteries.Data.List.Basic
public import StrataBoole.Boole
public import StrataBoole.Boole.Expressions

/-! Source-owned mathematical values and expression rules under development.
Builtins have fixed Lean meanings; no model or factory is a parameter.
Core-specific representations belong only to Adequacy.lean. Reals and other
mathematical domains will use Mathlib when added, not replacement constructions.
The syntax remains the existing generated Boole AST. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open StrataDDM

abbrev Block := BooleDDM.Block SourceRange

/-- The statement syntax consumed by the step rules. Unsupported source forms
are retained as inert statements so reaching one still has no transition. -/
inductive Statement where
  | declare (binding : VarDecl)
  | initialize (binding : VarDecl) (rhs : Boole.Expr)
  | assign (target : Variable) (rhs : Boole.Expr)
  | assert (expression : Boole.Expr) (label : Option String)
  | assume (expression : Boole.Expr) (label : Option String)
  | branch (guardExpr : Option Boole.Expr) (yes no : List Statement)
  | loop (guardExpr : Option Boole.Expr) (body : List Statement)
  | block (body : List Statement)
  | unsupported

private def readLabel (label : Option (BooleDDM.Label SourceRange)) : Option String :=
  label.map fun | .label _ name => name.val

private def readGuard : BooleDDM.ExprOrNondet SourceRange → Option Boole.Expr
  | .condDet _ expr => some expr
  | .condNondet _ => none

mutual

def readStatement (stmt : BooleDDM.Statement SourceRange) : Statement :=
  match stmt with
  | .varStatement _ _ (.declAtom _ (.bind_mk _ name _ type)) =>
      match sourceSort type with
      | some sort => .declare ⟨name.val, sort⟩
      | none => .unsupported
  | .initStatement _ _ type name rhs =>
      match sourceSort type with
      | some sort => .initialize ⟨name.val, sort⟩ rhs
      | none => .unsupported
  | .assign _ _ _ (.lhsIdent _ name) rhs => .assign (.local name.val) rhs
  | .assert _ _ label expr => .assert expr (readLabel label.val)
  | .assume _ _ label expr => .assume expr (readLabel label.val)
  | .if_statement _ _ guardExpr yes (.else1 _ no) =>
      .branch (readGuard guardExpr) (readBlock yes) (readBlock no)
  | .if_statement _ _ guardExpr yes (.else0 _) =>
      .branch (readGuard guardExpr) (readBlock yes) []
  | .while_statement _ _ guardExpr _ _ body => .loop (readGuard guardExpr) (readBlock body)
  | .block_statement _ _ _ body => .block (readBlock body)
  | _ => .unsupported
termination_by sizeOf stmt
decreasing_by
  all_goals simp_wf
  all_goals omega

def readBlock (block : Block) : List Statement :=
  match block with
  | .block _ statements =>
      statements.val.toList.attach.map fun ⟨stmt, _present⟩ => readStatement stmt
termination_by sizeOf block
decreasing_by
  have smaller := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp _present)
  cases statements
  simp_all
  omega

end

/-- Unary operators in the current typing rules preserve the operand sort. -/
@[expose] def unarySupported : UnaryOp → ValueType → Bool
  | .neg, .int | .neg, .real | .not, .bool => true
  | _, _ => false

/-- Result sort for binary operators in the current typing rules. -/
@[expose] def binaryResult : BinaryOp → ValueType → Option ValueType
  | .eq, _ | .ne, _ => some .bool
  | .add, .int | .sub, .int | .mul, .int => some .int
  | .add, .real | .sub, .real | .mul, .real | .div, .real => some .real
  | .lt, .int | .le, .int | .gt, .int | .ge, .int => some .bool
  | .lt, .real | .le, .real | .gt, .real | .ge, .real => some .bool
  | .and, .bool | .or, .bool | .implies, .bool | .iff, .bool => some .bool
  | _, _ => none

/-- Declarative typing for the current source subset. Both conditional branches
must be well typed. The shared reader supplies the expression syntax. -/
inductive ExprTyped (bindings : List VarDecl) : Boole.Expr → ValueType → Prop where
  | int : readExpr {} e = .ok (.literal (.int n)) → ExprTyped bindings e .int
  | real : readExpr {} e = .ok (.literal (.real r)) → ExprTyped bindings e .real
  | bool : readExpr {} e = .ok (.literal (.bool b)) → ExprTyped bindings e .bool
  | variable : readExpr {} e = .ok (.local index) → bindings.reverse[index]? = some binding →
      ExprTyped bindings e binding.sort
  | unary : readExpr {} e = .ok (.unary op sort a) → unarySupported op sort = true →
      ExprTyped bindings a sort → ExprTyped bindings e sort
  | binary : readExpr {} e = .ok (.binary op sort a b) → binaryResult op sort = some result →
      ExprTyped bindings a sort → ExprTyped bindings b sort → ExprTyped bindings e result
  | conditional : readExpr {} e = .ok (.conditional sort c a b) →
      ExprTyped bindings c .bool → ExprTyped bindings a sort → ExprTyped bindings b sort →
      ExprTyped bindings e sort

/-- Operational expression evaluation is the graph of the shared mathematical
meaning. Statement transitions use this relation; there is no second evaluator. -/
@[expose] def EvalExpr (state : State) (expression : Boole.Expr) (value : Value) : Prop :=
  expressionMeaning expression {} state = .ok value

/-- Expression failures carry their reason, rather than an invented value. -/
@[expose] def EvalExprError (state : State) (expression : Boole.Expr) (reason : RuntimeError) : Prop :=
  expressionMeaning expression {} state = .error reason

/-- An expression guard evaluates to a Boolean or reports an evaluation error.
The guard `*` permits either Boolean. -/
def EvalGuard (state : State) : Option Boole.Expr → Except RuntimeError Bool → Prop
  | some expr, .ok result => EvalExpr state expr (.bool result)
  | some expr, .error reason => EvalExprError state expr reason
  | none, .ok _ => True
  | none, .error _ => False

/-- A statement to prove, not an established determinism theorem. -/
def ExpressionDeterminism : Prop :=
  ∀ state expression first second,
    EvalExpr state expression first → EvalExpr state expression second → first = second

end Strata.Boole.SOS
