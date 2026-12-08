/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.AST.BooleAST
public import StrataBoole.Boole.State
import all StrataBoole.Boole.Values

/-! Shared mathematical expression meanings. They are read-only state functions,
not a command interpreter or a Core bridge. Mathlib real operations may be
noncomputable. Error results describe undefined evaluation, not SOS fault steps. -/

public section
namespace Strata.Boole.Semantics
open Strata.Boole.AST

noncomputable section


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

/-- A first-order pure function consumes values and returns a value or evaluation error. -/
abbrev FunctionEnv := String → Option (List Value → Except RuntimeError Value)

/-- Interpret an expression, collecting arguments on the left spine of an application. -/
@[expose] def expressionMeaningWith (functions : FunctionEnv) : Expr → List Expression → Expression
  | .symbol name _, arguments => fun state => do
    let some function := functions name | throw .unsupportedExpression
    function (← arguments.mapM (fun argument => argument state))
  | .apply function argument _, arguments =>
    expressionMeaningWith functions function (expressionMeaningWith functions argument [] :: arguments)
  | .literal value _, [] => Expression.constant value.toValue
  | .variable reference _, [] => Expression.read reference
  | .unary op sort operand _, [] =>
    Expression.typedUnary sort op (expressionMeaningWith functions operand [])
  | .binary op sort left right _, [] =>
    Expression.typedBinary sort op (expressionMeaningWith functions left [])
      (expressionMeaningWith functions right [])
  | .conditional sort guard yes no _, [] =>
    Expression.typedConditional sort (expressionMeaningWith functions guard [])
      (expressionMeaningWith functions yes []) (expressionMeaningWith functions no [])
  | .old _ operand _, [] => Expression.old (expressionMeaningWith functions operand [])
  | _, _ => fun _ => .error .wrongType
termination_by structural expression _ => expression

/-- Meaning of an expression in a fragment without user-defined functions. -/
@[expose] def expressionMeaning (expression : Expr) : Expression :=
  expressionMeaningWith (fun _ => none) expression []

private def defineFunction (previous : FunctionEnv) (name : String)
    (parameters : List AST.Parameter) (result : AST.TypeExpr)
    (specs : List AST.SpecClause) (body : Expr) : FunctionEnv :=
  fun candidate => if candidate != name then previous candidate else some fun arguments => do
    unless arguments.length == parameters.length do throw .wrongType
    for (parameter, value) in parameters.zip arguments do
      let .builtin sort := parameter.type | throw .unsupportedExpression
      unless value.sort == sort do throw .wrongType
    let state : State := { locals := (parameters.map AST.Parameter.name).zip arguments }
    for clause in specs do
      if let .requires condition _ false _ := clause then
        match ← expressionMeaningWith previous condition [] state with
        | .bool true => pure ()
        | .bool false => throw (.functionPrecondition name)
        | _ => throw .wrongType
    let value ← expressionMeaningWith previous body [] state
    let .builtin sort := result | throw .unsupportedExpression
    if value.sort == sort then return value else throw .wrongType

/-- Interpret concrete monomorphic definitions in declaration order. Each body
sees the definitions preceding it. -/
def FunctionEnv.ofProgram (program : AST.Program) : FunctionEnv :=
  program.commands.foldl (init := fun _ => none) fun functions command =>
    match command with
    | .function function =>
      match function.typeParams, function.body with
      | [], some (.expression body) =>
        defineFunction functions function.name function.parameters function.result function.specs body
      | _, _ => functions
    | .constant name type (some body) _ _ => defineFunction functions name [] type [] body
    | _ => functions

end

end Strata.Boole.Semantics
