/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Std
public import StrataDDM.Util.SourceRange

/-! Source syntax shared by Boole's semantics. -/

public section
namespace Strata.Boole.AST

open StrataDDM (SourceRange)

/-- Source types retain parameters and user-defined names independently of execution. -/
inductive TypeExpr where
  | bool | int | nat | real | string | regex
  | bitvec (width : Nat)
  | arrow (domain codomain : TypeExpr)
  | map (key value : TypeExpr)
  | sequence (element : TypeExpr)
  | set (element : TypeExpr)
  | pair (first second : TypeExpr)
  | option (element : TypeExpr)
  | parameter (name : String)
  | named (name : String) (arguments : List TypeExpr)
  deriving Repr

-- The derived BEq for nested inductives is opaque to kernel reduction.
-- Hoare certificates reduce type comparisons on concrete programs.
mutual
@[expose] def TypeExpr.equal : TypeExpr → TypeExpr → Bool
  | .bool, .bool | .int, .int | .nat, .nat | .real, .real
  | .string, .string | .regex, .regex => true
  | .bitvec a, .bitvec b => a == b
  | .parameter a, .parameter b => a == b
  | .named a xs, .named b ys => a == b && equalArgs xs ys
  | .sequence a, .sequence b | .set a, .set b | .option a, .option b => a.equal b
  | .arrow a b, .arrow c d | .map a b, .map c d | .pair a b, .pair c d =>
    a.equal c && b.equal d
  | _, _ => false
termination_by structural a _ => a

@[expose] def TypeExpr.equalArgs : List TypeExpr → List TypeExpr → Bool
  | [], [] => true
  | a :: xs, b :: ys => a.equal b && equalArgs xs ys
  | _, _ => false
termination_by structural xs _ => xs
end

instance : BEq TypeExpr := ⟨TypeExpr.equal⟩

structure Binding where
  name : String
  type : TypeExpr
  deriving Repr, BEq

inductive Variable where
  | global (name : String)
  | local (name : String)
  deriving DecidableEq, Repr

/-- A checked sequence operation has a bounds precondition. -/
inductive BoundsCheck where
  | checked | unchecked
  deriving Repr, BEq

/-- Only explicit source parameters belong to operators. In particular the
key type in `mapConst<K>(v)` cannot be recovered from the value. -/
inductive UnaryOp where
  | neg | not | intToNat | natToInt | bitNot | asUInt | asSInt
  | intToBitvec (width : Nat)
  | mapConst (key : TypeExpr)
  | seqLength | seqDropFirst
  | fst | snd | isPair | optionSome | isSome | optionGet
  deriving Repr, BEq

inductive BinaryOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge | extEq
  | bitAnd | bitOr | bitXor | shl | logicalShr | arithmeticShr
  | signedDiv | signedMod | signedLt | signedLe | signedGt | signedGe
  | and | or | implies | iff
  | mapGet
  | seqSelect (check : BoundsCheck)
  | seqTake (check : BoundsCheck)
  | seqDrop (check : BoundsCheck)
  | seqAppend | seqBuild | seqContains
  | pair | getOrElse
  deriving Repr, BEq

inductive TernaryOp where
  | mapSet
  | seqUpdate (check : BoundsCheck)
  | seqSubrange
  deriving Repr, BEq

/-- Exact constants as written in source syntax. -/
inductive Literal where
  | bool (value : Bool)
  | int (value : Int)
  | nat (value : Nat)
  | real (value : Rat)
  | string (value : String)
  | bitvec (width : Nat) (value : BitVec width)

/-- Destructuring syntax. A binding introduces a name only in its arm. -/
inductive Pattern where
  | wildcard
  | bind (binding : Binding)
  | pair (first second : Pattern)
  | some (value : Pattern)
  | none
  | ctor (name : String) (args : List Pattern)
  deriving Repr

/-- Source order of the declarations introduced by a pattern. -/
def Pattern.bindings : Pattern → List Binding
  | .wildcard | .none => []
  | .bind binding => [binding]
  | .pair a b => a.bindings ++ b.bindings
  | .some p => p.bindings
  | .ctor _ args => args.flatMap Pattern.bindings

/-- The parser supplies the range. Type inference fills in the result type. -/
structure ExprInfo where
  range : SourceRange := default
  type? : Option TypeExpr := none
  deriving Inhabited

inductive Expr where
  | literal (value : Literal) (info : ExprInfo := {})
  | ident (name : String) (info : ExprInfo := {})
  | variable (reference : Variable) (info : ExprInfo := {})
  | symbol (name : String) (info : ExprInfo := {})
  | apply (function argument : Expr) (info : ExprInfo := {})
  -- Both quantifiers bind their variables in the triggers and the body.
  | quant.forall (bindings : List Binding) (triggers : List (List Expr))
      (body : Expr) (info : ExprInfo := {})
  | quant.exists (bindings : List Binding) (triggers : List (List Expr))
      (body : Expr) (info : ExprInfo := {})
  | lambda (parameters : List Binding) (body : Expr) (info : ExprInfo := {})
  | let_in (binding : Binding) (value body : Expr) (info : ExprInfo := {})
  | pattern_match (scrutinee : Expr) (arms : List (Pattern × Expr)) (info : ExprInfo := {})
  | unary (op : UnaryOp) (operand : Expr) (info : ExprInfo := {})
  | binary (op : BinaryOp) (left right : Expr) (info : ExprInfo := {})
  | ternary (op : TernaryOp) (first second third : Expr) (info : ExprInfo := {})
  | seqLiteral (element : TypeExpr) (values : List Expr) (info : ExprInfo := {})
  | optionNone (element : TypeExpr) (info : ExprInfo := {})
  | conditional (guard yes no : Expr) (info : ExprInfo := {})
  | old (operand : Expr) (info : ExprInfo := {})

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
  | declare (binding : Binding) (source : SourceInfo := {})
  | initialize (binding : Binding) (rhs : Expr) (source : SourceInfo := {})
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
  | choose (target : Variable) (witness : Binding) (predicate : Expr) (source : SourceInfo := {})
  | exit (label : String) (source : SourceInfo := {})

inductive SpecClause where
  | requires (condition : Expr) (label : Option String) (free : Bool) (range : SourceRange)
  | ensures (condition : Expr) (label : Option String) (free : Bool) (range : SourceRange)
  | modifies (globals : List String) (range : SourceRange)

structure Procedure where
  name : String
  inputs : List Binding
  outputs : List Binding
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
  | global (binding : Binding) (range : SourceRange)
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

def Program.globals (program : Program) : List Binding :=
  program.commands.filterMap fun
    | .global binding _ => some binding
    | _ => none

def Program.findProcedure? (program : Program) (name : String) : Option Procedure :=
  program.commands.findSome? fun
    | .procedure procedure => if procedure.name == name then some procedure else none
    | _ => none

@[expose] def Expr.info : Expr → ExprInfo
  | .literal _ i | .ident _ i | .variable _ i | .symbol _ i | .apply _ _ i
  | Expr.quant.forall _ _ _ i | Expr.quant.exists _ _ _ i
  | .lambda _ _ i | .let_in _ _ _ i | .pattern_match _ _ i
  | .unary _ _ i | .binary _ _ _ i | .ternary _ _ _ _ i | .seqLiteral _ _ i
  | .optionNone _ i | .conditional _ _ _ i | .old _ i => i

@[expose] def Expr.range (e : Expr) : SourceRange := e.info.range
@[expose] def Expr.type? (e : Expr) : Option TypeExpr := e.info.type?

end Strata.Boole.AST
