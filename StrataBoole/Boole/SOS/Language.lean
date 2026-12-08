/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Expressions

/-! Execution context and relational expression evaluation for the source SOS. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open Strata.Boole.AST

/-- Declarations needed while a program executes. -/
structure ExecutionContext where
  procedure : String → Option Procedure := fun _ => none
  functions : FunctionEnv := fun _ => none

noncomputable def ExecutionContext.ofProgram (program : Program) : ExecutionContext :=
  { procedure := program.findProcedure?, functions := FunctionEnv.ofProgram program }

/-- Operational expression evaluation is the graph of the shared mathematical meaning. -/
@[expose] def EvalExpr (state : State) (expression : Expr) (value : Value)
    (functions : FunctionEnv := fun _ => none) : Prop :=
  expressionMeaningWith functions expression [] state = .ok value

/-- Expression failures carry their reason. -/
@[expose] def EvalExprError (state : State) (expression : Expr) (reason : RuntimeError)
    (functions : FunctionEnv := fun _ => none) : Prop :=
  expressionMeaningWith functions expression [] state = .error reason

/-- An expression guard evaluates to a Boolean or reports an evaluation error.
The guard `*` permits either Boolean. -/
def EvalGuard (state : State) (guard : Option Expr) (result : Except RuntimeError Bool)
    (functions : FunctionEnv := fun _ => none) : Prop :=
  match guard, result with
  | some expr, .ok value => EvalExpr state expr (.bool value) functions
  | some expr, .error reason => EvalExprError state expr reason functions
  | none, .ok _ => True
  | none, .error _ => False

/-- A statement to prove, not an established determinism theorem. -/
def ExpressionDeterminism : Prop :=
  ∀ state expression first second functions,
    EvalExpr state expression first functions → EvalExpr state expression second functions → first = second

end Strata.Boole.SOS
