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

/-- The lookups built at startup. Statements read procedure declarations and
function meanings from this context. Live values are kept in the state. -/
structure ExecutionContext where
  procedure : String → Option Procedure := fun _ => none
  functions : FunctionEnv := fun _ => none

/-- Register one declaration, keeping the first procedure of each name. -/
noncomputable def ExecutionContext.addCommand (context : ExecutionContext) :
    AST.Command → ExecutionContext
  | .procedure procedure =>
    { context with procedure := fun name =>
        (context.procedure name).orElse fun _ =>
          if procedure.name == name then some procedure else none }
  | command => { context with functions := context.functions.addCommand command }

noncomputable def ExecutionContext.ofProgram (program : Program) : ExecutionContext :=
  { procedure := program.findProcedure?, functions := FunctionEnv.ofProgram program }

/-- The successful results of the shared expression evaluator. Statement
rules use the result of the whole expression as a premise. -/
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

/-- A fixed state and function environment determine at most one successful result. -/
def ExpressionDeterminism : Prop :=
  ∀ state expression first second functions,
    EvalExpr state expression first functions → EvalExpr state expression second functions → first = second

theorem expressionDeterminism : ExpressionDeterminism := by
  intro state expression first second functions left right
  exact Except.ok.inj (left.symm.trans right)

end Strata.Boole.SOS
