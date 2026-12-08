/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Values
public import StrataDDM.Util.SourceRange

/-! Source syntax shared by Boole's semantics. -/

public section
namespace Strata.Boole.AST

open Strata.Boole.Semantics
open StrataDDM (SourceRange)

inductive UnaryOp where
  | neg | not | intToNat | natToInt
  deriving DecidableEq, Repr

inductive BinaryOp where
  | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge
  | and | or | implies | iff
  deriving DecidableEq, Repr

/-- Exact constants as written in source syntax. -/
inductive Literal where
  | bool (value : Bool)
  | int (value : Int)
  | nat (value : Nat)
  | real (value : Rat)
  | string (value : String)
  | bitvec (width : Nat) (value : BitVec width)

inductive Expr where
  | literal (value : Literal) (range : SourceRange := default)
  | variable (reference : Variable) (range : SourceRange := default)
  | symbol (name : String) (range : SourceRange := default)
  | apply (function argument : Expr) (range : SourceRange := default)
  | unary (op : UnaryOp) (sort : ValueType) (operand : Expr) (range : SourceRange := default)
  | binary (op : BinaryOp) (sort : ValueType) (left right : Expr) (range : SourceRange := default)
  | conditional (sort : ValueType) (guard yes no : Expr) (range : SourceRange := default)
  | old (sort : ValueType) (operand : Expr) (range : SourceRange := default)

inductive AttributeValue where
  | text (value : String)
  | expression (value : Expr)

structure Attribute where
  qualifier : Option String
  name : String
  value : Option AttributeValue
  range : SourceRange

structure SourceInfo where
  range : SourceRange := default
  attributes : List Attribute := []

structure Invariant where
  label : Option String
  condition : Expr
  range : SourceRange

structure LoopSpec where
  invariants : List Invariant := []
  decreases : Option Expr := none

inductive Statement where
  | declare (binding : VarDecl) (source : SourceInfo := {})
  | initialize (binding : VarDecl) (rhs : Expr) (source : SourceInfo := {})
  | assign (target : Variable) (rhs : Expr) (source : SourceInfo := {})
  | assert (expression : Expr) (label : Option String) (source : SourceInfo := {})
  | assume (expression : Expr) (label : Option String) (source : SourceInfo := {})
  | cover (expression : Expr) (label : Option String) (source : SourceInfo := {})
  | branch (guard : Option Expr) (yes no : List Statement) (source : SourceInfo := {})
  | loop (guard : Option Expr) (body : List Statement) (spec : LoopSpec := {})
      (source : SourceInfo := {})
  | block (body : List Statement) (label : String) (source : SourceInfo := {})
  | call (procedure : String) (inputs : List Expr) (outputs : List Variable) (source : SourceInfo := {})
  | havoc (target : Variable) (source : SourceInfo := {})
  | choose (target : Variable) (witness : VarDecl) (predicate : Expr) (source : SourceInfo := {})
  | exit (label : String) (source : SourceInfo := {})

inductive SpecClause where
  | requires (condition : Expr) (label : Option String) (free : Bool) (range : SourceRange)
  | ensures (condition : Expr) (label : Option String) (free : Bool) (range : SourceRange)
  | modifies (globals : List String) (range : SourceRange)

structure Procedure where
  name : String
  inputs : List VarDecl
  outputs : List VarDecl
  body : Option (List Statement)
  specs : List SpecClause := []
  decreases : Option Expr := none
  typeParams : List String := []
  opaqueBody : Bool := false
  source : SourceInfo := {}

def Procedure.modifiedGlobals (procedure : Procedure) : List String :=
  procedure.specs.flatMap fun
    | .modifies names _ => names
    | _ => []

/-- Source types used by declarations that may introduce type parameters. -/
inductive TypeExpr where
  | builtin (sort : ValueType)
  | parameter (name : String)
  | named (name : String) (arguments : List TypeExpr)
  | arrow (domain codomain : TypeExpr)

structure Parameter where
  name : String
  type : TypeExpr
  cases : Bool := false

inductive FunctionBody where
  | expression (body : Expr)
  | choice (witness : Parameter) (predicate : Expr)

structure Function where
  name : String
  parameters : List Parameter := []
  result : TypeExpr
  typeParams : List String := []
  specs : List SpecClause := []
  body : Option FunctionBody := none
  decreases : Option Expr := none
  inlineBody : Bool := false
  source : SourceInfo := {}

structure Proposition where
  label : Option String := none
  typeParams : List String := []
  parameters : List Parameter := []
  triggers : List (List Expr) := []
  condition : Expr
  source : SourceInfo := {}

structure DatatypeConstructor where
  name : String
  fields : List Parameter

structure Datatype where
  name : String
  typeParams : List String
  constructors : List DatatypeConstructor

inductive Command where
  | global (binding : VarDecl) (range : SourceRange)
  | procedure (procedure : Procedure)
  | constant (name : String) (type : TypeExpr) (value : Option Expr) (inlineValue : Bool)
      (source : SourceInfo)
  | function (function : Function)
  | recursiveFunctions (functions : List Function) (source : SourceInfo)
  | typeDeclaration (name : String) (parameters : List String) (source : SourceInfo)
  | typeAlias (name : String) (parameters typeParams : List String) (body : TypeExpr)
      (source : SourceInfo)
  | datatypes (types : List Datatype) (source : SourceInfo)
  | axiom (proposition : Proposition)
  | lemma (proposition : Proposition)
  | distinct (expressions : List Expr) (label : Option String) (source : SourceInfo)
  | block (body : List Statement) (range : SourceRange)

structure Program where
  commands : List Command
  range : SourceRange := default

def Program.globals (program : Program) : List VarDecl :=
  program.commands.filterMap fun
    | .global binding _ => some binding
    | _ => none

def Program.findProcedure? (program : Program) (name : String) : Option Procedure :=
  program.commands.findSome? fun
    | .procedure procedure => if procedure.name == name then some procedure else none
    | _ => none

def Expr.range : Expr → SourceRange
  | .literal _ range | .variable _ range | .symbol _ range | .apply _ _ range
  | .unary _ _ _ range | .binary _ _ _ _ range
  | .conditional _ _ _ _ range | .old _ _ range => range

/-- Exact real literals share a cast with the Hoare compiler. Keeping the cast
opaque to `cbv` lets reflection reduce syntax without unfolding Mathlib reals. -/
@[cbv_opaque, expose] noncomputable def rationalReal (value : Rat) : _root_.Real := (value : _root_.Real)

/-- Take a source constant to the mathematical value used during evaluation. -/
@[expose] noncomputable def Literal.toValue : Literal → Value
  | .bool value => .bool value
  | .int value => .int value
  | .nat value => .nat value
  | .real value => .real (rationalReal value)
  | .string value => .string value
  | .bitvec width value => .bitvec width value

end Strata.Boole.AST
