/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.AST.BooleAST
public import StrataBoole.Boole.State
import all StrataBoole.Boole.Values

/-! Mathematical expression meanings shared by the Boole semantics.

Evaluation reads the current state and returns a value or a runtime error.
It is noncomputable in general because it includes operations on Mathlib reals.
-/

public section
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

namespace Strata.Boole.Semantics
open Strata.Boole.AST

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

noncomputable section

/-- A read-only computation that produces a value or a runtime error. -/
abbrev Expression := State → Except RuntimeError Value

namespace Expression

def read (reference : Variable) : Expression := fun state =>
  match state.lookup reference with
  | some value => .ok value
  | none => .error (.undefinedVariable reference)

/-- A literal's value is independent of the current state. -/
def constant (value : Value) : Expression := fun _ => .ok value

/-- Give entry snapshots priority in global lookup while evaluating `old`.
Locals and globals without snapshots keep their current values. -/
def old (expression : Expression) : Expression := fun state =>
  expression { state with globals := state.snapshots ++ state.globals }

/-- Successful evaluation at this state. -/
def Defined (expression : Expression) (state : State) : Prop :=
  ∃ value, expression state = .ok value

/-- Check the sort before extracting a payload at the requested Lean carrier. -/
def atType (value : Value) (sort : ValueType) : Except RuntimeError (sort.Carrier) :=
  if h : value.sort = sort then .ok (h ▸ value.data) else .error .wrongType

def unaryValue (op : UnaryOp) (value : Value) : Except RuntimeError Value :=
  match op, value with
  | .mapConst .., _ | .seqLength, _ | .seqDropFirst, _ => throw .unsupportedExpression
  | .fst, ⟨.pair a _, p⟩ => pure ⟨a, p.1⟩
  | .snd, ⟨.pair _ b, p⟩ => pure ⟨b, p.2⟩
  | .isPair, ⟨.pair .., _⟩ => pure (.bool true)
  | .optionSome, x => pure (.some x)
  | .isSome, ⟨.option _, x⟩ => pure (.bool x.isSome)
  | .optionGet, ⟨.option t, x⟩ =>
    match x with
    | some v => pure ⟨t, v⟩
    | none => throw .emptyOption
  | .neg, .int value => pure (.int (-value))
  | .intToNat, .int value => pure (.nat value.toNat)
  | .natToInt, .nat value => pure (.int (Int.ofNat value))
  | .neg, .bitvec width value => pure (.bitvec width (-value))
  | .neg, .real value => pure (.real (-value))
  | .not, .bool value => pure (.bool (!value))
  | _, _ => throw .wrongType

@[cbv_opaque] def unary (op : UnaryOp) (expression : Expression) : Expression :=
  fun state => (expression state).bind (unaryValue op)

/-- Real division has a quotient only when the denominator is nonzero. -/
def safeDivideReal (numerator denominator : _root_.Real) : Option _root_.Real :=
  if denominator = 0 then none else some (numerator / denominator)

private def equalityValue (op : BinaryOp) (equal : Bool) : Value :=
  .bool (match op with | .eq => equal | _ => !equal)

/-- Mathematical interpretation of a binary primitive on native values. -/
def binaryValue (op : BinaryOp) (left right : Value) : Except RuntimeError Value := do
  match op, left, right with
  | .pair, x, y => return .pair x y
  | .getOrElse, ⟨.option t, x⟩, fallback =>
    let d ← atType fallback t
    return ⟨t, x.getD d⟩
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
    -- Recover the right operand at the left operand's width.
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
  | .and, .bool a, .bool b => pure (.bool (a && b))
  | .or, .bool a, .bool b => pure (.bool (a || b))
  | .implies, .bool a, .bool b => pure (.bool (!a || b))
  | .iff, .bool a, .bool b => pure (.bool (a == b))

  | _, ⟨.map .., _⟩, _ | _, ⟨.sequence _, _⟩, _ => throw .unsupportedExpression
  | .eq, .string a, .string b | .ne, .string a, .string b => pure (equalityValue op (a == b))
  | _, _, _ => throw .wrongType

/-- Evaluate left then right in the same state before applying the primitive.
Boolean operators use this same operand order and evaluate both operands
when the left operand succeeds. -/
@[expose] def evalBinary (left right : Expression)
    (applyOp : Value → Value → Except RuntimeError Value) : Expression := fun state => do
  let a ← left state
  let b ← right state
  applyOp a b

/-- Apply a binary primitive to the two evaluated values. -/
@[cbv_opaque, expose] def binary (op : BinaryOp) (left right : Expression) : Expression :=
  evalBinary left right (binaryValue op)

/-- Evaluate the guard and then the selected arm. -/
def conditional (guard yes no : Expression) : Expression := fun state => do
  match ← guard state with
  | .bool true => yes state
  | .bool false => no state
  | _ => throw .wrongType

/-- Validate an inline result annotation at the point where the node produces
a value. Hand-built, unannotated terms retain their ordinary value semantics. -/
@[expose] def annotated (type? : Option TypeExpr) (eval : Expression) : Expression :=
  match type? with
  | none => eval
  | some type => fun state => do
    let value ← eval state
    let some sort := interpretType type | throw (.unsupportedType type)
    if value.sort = sort then return value else throw .wrongType

/-- Interpretation of user-defined datatypes. The native carriers implement
pairs and options directly. Other representations supply a constructor name
and its fields in declaration order. -/
abbrev ConstructorView := Value → Except RuntimeError (String × List Value)

mutual

/-- A mismatch tries the next arm. An invalid pattern raises an error. -/
def matchPattern (pattern : Pattern) (value : Value)
    (inspect : ConstructorView := fun _ => .error .unsupportedExpression) :
    Except RuntimeError (Option Store) := do
  match pattern, value with
  | .wildcard, _ => return some []
  | .bind binding, v =>
    let some sort := interpretType binding.type | throw (.unsupportedType binding.type)
    unless v.sort = sort do throw .wrongType
    return some [(binding.name, v)]
  | .pair p q, ⟨.pair a b, x⟩ =>
    let some left ← matchPattern p ⟨a, x.1⟩ inspect | return none
    let some right ← matchPattern q ⟨b, x.2⟩ inspect | return none
    return some (left ++ right)
  | .none, ⟨.option _, x⟩ => return if x.isNone then some [] else none
  | .some p, ⟨.option t, x⟩ =>
    let some y := x | return none
    matchPattern p ⟨t, y⟩ inspect
  | .ctor name args, v =>
    let (actual, fields) ← inspect v
    if actual != name then return none
    matchFields args fields inspect
  | _, _ => throw .wrongType
termination_by structural pattern

private def matchFields (patterns : List Pattern) (fields : List Value)
    (inspect : ConstructorView) : Except RuntimeError (Option Store) := do
  match patterns, fields with
  | [], [] => return some []
  | p :: ps, v :: vs =>
    let some bindings ← matchPattern p v inspect | return none
    let some rest ← matchFields ps vs inspect | return none
    return some (bindings ++ rest)
  | _, _ => throw .wrongType
termination_by structural patterns

end

end Expression

/-- Look up a pure function or constant by name. A definition consumes evaluated arguments. -/
abbrev FunctionEnv := String → Option (List Value → Except RuntimeError Value)

mutual

/-- Give a source expression its read-only meaning. Start with an empty list
of arguments. An application such as `(f a) b` collects the meanings of
`a` and `b` in source order before reaching the symbol `f`. -/
@[expose] def expressionMeaningIn (inspect : Expression.ConstructorView) (functions : FunctionEnv)
    (expression : Expr) (arguments : List Expression) : Expression :=
  -- An application spine evaluates to the outermost application's type.
  -- The head and partial applications describe functions, not this result.
  Expression.annotated (if arguments.isEmpty then expression.type? else none) <|
  match expression, arguments with
  | .ident .., _ => fun _ => .error .unsupportedExpression
  | .apply callee argument _, arguments =>
    -- Walk toward the head of the application, deferring evaluation of arguments.
    let argumentMeaning := expressionMeaningIn inspect functions argument []
    expressionMeaningIn inspect functions callee (argumentMeaning :: arguments)
  | .symbol name _, arguments => fun state => do
    let some function := functions name | throw .unsupportedExpression
    -- All actual arguments see the caller's state.
    let values ← arguments.mapM (fun argument => argument state)
    function values
  | .literal value _, [] => Expression.constant value.toValue
  | .variable reference _, [] => Expression.read reference
  | .unary op operand _, [] =>
    Expression.unary op (expressionMeaningIn inspect functions operand [])
  | .binary op left right _, [] =>
    Expression.binary op (expressionMeaningIn inspect functions left [])
      (expressionMeaningIn inspect functions right [])
  | .optionNone t _, [] => fun _ => do
    let some sort := interpretType t | throw (.unsupportedType t)
    return .none sort
  | .pattern_match scrutinee arms _, [] => fun state => do
    let value ← expressionMeaningIn inspect functions scrutinee [] state
    evalMatchArms functions value arms inspect state
  | Expr.quant.forall .., _ | Expr.quant.exists .., _
  | .lambda .., _ | .let_in .., _
  | .ternary .., [] | .seqLiteral .., [] => fun _ => .error .unsupportedExpression
  | .conditional guard yes no _, [] =>
    Expression.conditional (expressionMeaningIn inspect functions guard [])
      (expressionMeaningIn inspect functions yes []) (expressionMeaningIn inspect functions no [])
  | .old operand _, [] => Expression.old (expressionMeaningIn inspect functions operand [])
  -- A non-symbol head cannot consume pending arguments in this first-order evaluator.
  | _, _ => fun _ => .error .wrongType
termination_by structural expression

/-- Arms are tried in order. Only the selected body sees the bindings.
A body error propagates without falling through to later arms. -/
@[expose] def evalMatchArms (functions : FunctionEnv) (value : Value)
    (arms : List (Pattern × Expr)) (inspect : Expression.ConstructorView) : Expression := fun state => do
  match arms with
  | [] => throw .nonExhaustiveMatch
  | (pattern, body) :: rest =>
    let some bindings ← Expression.matchPattern pattern value inspect
      | return ← evalMatchArms functions value rest inspect state
    unless (bindings.map Prod.fst).Nodup do throw .wrongType
    expressionMeaningIn inspect functions body [] { state with locals := bindings ++ state.locals }
termination_by structural arms

end

/-- The default semantics does not assign a representation to arbitrary named types. -/
@[expose] def expressionMeaningWith (functions : FunctionEnv)
    (expression : Expr) (arguments : List Expression) : Expression :=
  expressionMeaningIn (fun _ => .error .unsupportedExpression) functions expression arguments

/-- Meaning of an expression in a fragment without user-defined functions. -/
@[expose] def expressionMeaning (expression : Expr) : Expression :=
  expressionMeaningWith (fun _ => none) expression []

/-- Extend the lookup with a definition whose body sees the previous environment. -/
private def defineFunction (previous : FunctionEnv) (name : String)
    (parameters : List AST.Parameter) (result : AST.TypeExpr)
    (specs : List AST.SpecClause) (body : Expr) : FunctionEnv :=
  fun candidate =>
    if candidate != name then previous candidate
    else some fun arguments => do
      unless arguments.length == parameters.length do throw .wrongType
      let bindings := parameters.zip arguments
      for (parameter, value) in bindings do
        let some sort := interpretType parameter.type | throw .unsupportedExpression
        unless value.sort == sort do throw .wrongType
      -- The callee's state contains just its parameter bindings.
      let state : State := { locals := bindings.map fun (parameter, value) => (parameter.name, value) }
      -- Check non-free preconditions before evaluating the body.
      for clause in specs do
        if let .requires condition _ false _ := clause then
          match ← expressionMeaningWith previous condition [] state with
          | .bool true => pure ()
          | .bool false => throw (.functionPrecondition name)
          | _ => throw .wrongType
      let value ← expressionMeaningWith previous body [] state
      let some sort := interpretType result | throw .unsupportedExpression
      if value.sort == sort then return value else throw .wrongType

/-- Register a monomorphic expression body or a defined constant.
Constants are functions with zero arguments. -/
def FunctionEnv.addCommand (functions : FunctionEnv) : AST.Command → FunctionEnv
  | .function function =>
    match function.typeParams, function.body with
    | [], some (.expression body) =>
      defineFunction functions function.name function.parameters function.result function.specs body
    | _, _ => functions
  | .constant name type (some body) _ _ => defineFunction functions name [] type [] body
  | _ => functions

/-- Process commands in order so each definition sees the earlier ones. -/
def FunctionEnv.ofProgram (program : AST.Program) : FunctionEnv :=
  program.commands.foldl FunctionEnv.addCommand (fun _ => none)

end

end Strata.Boole.Semantics
