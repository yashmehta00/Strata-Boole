/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.AST.BooleAST
public import Batteries.Data.List.Basic

/-! Declarative typing over Boole source types. A type or operation can have
a source typing rule before it has an executable interpretation. -/

public section
namespace Strata.Boole.Typing

open Strata.Boole.AST

def literalSort : Literal → TypeExpr
  | .int _ => .int | .bool _ => .bool | .nat _ => .nat | .real _ => .real
  | .string _ => .string | .bitvec width _ => .bitvec width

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
  match op, a, b with
  | .pair, x, y => some (.pair x y)
  | .mapGet, .map k v, i => if k == i then some v else none
  | .seqSelect _, .sequence t, .int => some t
  | .seqTake _, .sequence t, .int | .seqDrop _, .sequence t, .int => some (.sequence t)
  | .seqBuild, .sequence t, x => if t == x then some (.sequence t) else none
  | .seqContains, .sequence t, x => if t == x then some .bool else none
  | .getOrElse, .option t, d => if t == d then some t else none
  | .and, .bool, .bool | .or, .bool, .bool | .implies, .bool, .bool | .iff, .bool, .bool =>
    some .bool
  | _, x, y =>
    if x != y then none else
    match op, x with
    | .eq, _ | .ne, _ | .extEq, .map .. => some .bool
    | .seqAppend, .sequence _ => some x
    | .div, .real | .div, .nat | .div, .int | .mod, .nat | .mod, .int
    | .div, .bitvec _ | .mod, .bitvec _ => some x
    | .bitAnd, .bitvec _ | .bitOr, .bitvec _ | .bitXor, .bitvec _
    | .shl, .bitvec _ | .logicalShr, .bitvec _ | .arithmeticShr, .bitvec _
    | .signedDiv, .bitvec _ | .signedMod, .bitvec _ => some x
    | .signedLt, .bitvec _ | .signedLe, .bitvec _
    | .signedGt, .bitvec _ | .signedGe, .bitvec _ => some .bool
    | _, .int | _, .nat | _, .real | _, .bitvec _ =>
      match op with
      | .add | .sub | .mul => some x
      | .lt | .le | .gt | .ge => some .bool
      | _ => none
    | _, _ => none

@[expose] def ternaryResult : TernaryOp → TypeExpr → TypeExpr → TypeExpr → Option TypeExpr
  | .mapSet, .map k v, i, x => if k == i && v == x then some (.map k v) else none
  | .seqUpdate _, .sequence t, .int, x => if t == x then some (.sequence t) else none
  | .seqSubrange, .sequence t, .int, .int => some (.sequence t)
  | _, _, _, _ => none

@[expose] def globalsUnderOld (nameOf : α → String) (globals : List α) (unavailable : List String) : List α :=
  globals.filter fun binding => !unavailable.contains (nameOf binding)

/-- A nested binder hides any earlier binding of the same local name. -/
def bindLocals (locals bindings : List Binding) : List Binding :=
  bindings ++ locals.filter fun localVar => !(bindings.any (·.name == localVar.name))

/-- Instantiate the type of a constructor field at the scrutinee's type arguments. -/
def instantiate (params : List (String × TypeExpr)) : TypeExpr → TypeExpr
  | .parameter name => (params.lookup name).getD (.parameter name)
  | .pair a b => .pair (instantiate params a) (instantiate params b)
  | .option a => .option (instantiate params a)
  | .sequence a => .sequence (instantiate params a)
  | .set a => .set (instantiate params a)
  | .map a b => .map (instantiate params a) (instantiate params b)
  | .arrow a b => .arrow (instantiate params a) (instantiate params b)
  | .named name args => .named name (args.map (instantiate params))
  | t => t

def DatatypeIn (commands : List Command) (dt : Datatype) : Prop :=
  ∃ group source, Command.datatypes group source ∈ commands ∧ dt ∈ group

def fieldTypes (dt : Datatype) (args : List TypeExpr) (ctor : DatatypeConstructor) :
    List TypeExpr :=
  ctor.fields.map fun f => instantiate (dt.typeParams.zip args) f.type

mutual

/-- Check a pattern against an expected type, including constructor ownership and arity. -/
def PatternTyped (commands : List Command) (p : Pattern) (t : TypeExpr) : Prop :=
  match p, t with
  | .wildcard, _ => True
  | .bind binding, t => binding.type = t
  | .pair x y, .pair a b => PatternTyped commands x a ∧ PatternTyped commands y b
  | .none, .option _ => True
  | .some x, .option a => PatternTyped commands x a
  | .ctor name ps, .named ty args =>
    ∃ dt, DatatypeIn commands dt ∧ dt.name = ty ∧ dt.typeParams.length = args.length ∧
      ∃ c ∈ dt.constructors, c.name = name ∧ PatternsTyped commands ps (fieldTypes dt args c)
  | _, _ => False
termination_by structural p

def PatternsTyped (commands : List Command) (ps : List Pattern) (ts : List TypeExpr) : Prop :=
  match ps, ts with
  | [], [] => True
  | p :: rest, t :: types => PatternTyped commands p t ∧ PatternsTyped commands rest types
  | _, _ => False
termination_by structural ps

end

/-- The same conservative coverage criterion used by the Boole frontend.
Constructor arms must cover all payloads of the constructor. -/
def irrefutable : Pattern → Bool
  | .wildcard | .bind _ => true
  | .pair a b => irrefutable a && irrefutable b
  | _ => false

def Exhaustive (commands : List Command) (t : TypeExpr) (ps : List Pattern) : Prop :=
  ps.any irrefutable ∨ match t with
  | .option _ => .none ∈ ps ∧ ∃ p, .some p ∈ ps ∧ irrefutable p
  | .named name _ => ∃ dt, DatatypeIn commands dt ∧ dt.name = name ∧
      ∀ c ∈ dt.constructors, ∃ args, .ctor c.name args ∈ ps ∧ args.all irrefutable
  | _ => False

mutual

/-- Named functions and lambdas have curried arrow types. Application checks
one argument against the domain of the function expression. -/
def ExprTyped (locals globals : List Binding) (expr : Expr) (sort : TypeExpr)
    (commands : List Command := []) (unavailableUnderOld : List String := []) : Prop :=
  (expr.type? = none ∨ expr.type? = some sort) ∧
  match expr with
  | .ident .. => False
  | .literal value _ => literalSort value = sort
  | .optionNone t _ => sort = .option t
  | .variable (.local name) _ => ⟨name, sort⟩ ∈ locals
  | .variable (.global name) _ => ⟨name, sort⟩ ∈ globals
  | Expr.quant.forall bindings triggers body _
  | Expr.quant.exists bindings triggers body _ =>
    let inner := bindLocals locals bindings
    sort = .bool ∧ bindings ≠ [] ∧ (bindings.map Binding.name).Nodup ∧
      TriggersTyped inner globals triggers commands unavailableUnderOld ∧
      ExprTyped inner globals body .bool commands unavailableUnderOld
  | .lambda parameters body _ =>
    parameters ≠ [] ∧ (parameters.map Binding.name).Nodup ∧
      ∃ result, sort = (parameters.map Binding.type).foldr TypeExpr.arrow result ∧
        ExprTyped (bindLocals locals parameters) globals body result commands unavailableUnderOld
  | .pattern_match scrutinee arms _ =>
    arms ≠ [] ∧ ∃ input,
      ExprTyped locals globals scrutinee input commands unavailableUnderOld ∧
      Exhaustive commands input (arms.map Prod.fst) ∧
      ArmsTyped locals globals arms input sort commands unavailableUnderOld
  | .let_in binding value body _ =>
    sort = .bool ∧ ExprTyped locals globals value binding.type commands unavailableUnderOld ∧
      ExprTyped (bindLocals locals [binding]) globals body .bool commands unavailableUnderOld
  | .unary op operand _ =>
    ∃ a, ExprTyped locals globals operand a commands unavailableUnderOld ∧
      unaryResult op a = some sort
  | .binary op left right _ =>
    ∃ a, ExprTyped locals globals left a commands unavailableUnderOld ∧
      ∃ b, ExprTyped locals globals right b commands unavailableUnderOld ∧
        binaryResult op a b = some sort
  | .ternary op x y z _ =>
    ∃ a, ExprTyped locals globals x a commands unavailableUnderOld ∧
      ∃ b, ExprTyped locals globals y b commands unavailableUnderOld ∧
        ∃ c, ExprTyped locals globals z c commands unavailableUnderOld ∧
          ternaryResult op a b c = some sort
  | .seqLiteral element values _ =>
    sort = .sequence element ∧ ExprsTyped locals globals values element commands unavailableUnderOld
  | .conditional guard yes no _ =>
    ExprTyped locals globals guard .bool commands unavailableUnderOld ∧
    ExprTyped locals globals yes sort commands unavailableUnderOld ∧
    ExprTyped locals globals no sort commands unavailableUnderOld
  | .old operand _ =>
    ExprTyped locals (globalsUnderOld Binding.name globals unavailableUnderOld)
      operand sort commands unavailableUnderOld
  | .symbol name _ =>
    ∃ command ∈ commands, match command with
      | .function function => function.name = name ∧ function.typeParams = [] ∧
        (function.parameters.map Parameter.type).foldr TypeExpr.arrow function.result = sort
      | .datatypes group _ =>
        ∃ dt ∈ group, ∃ c ∈ dt.constructors, c.name = name ∧
          ∃ args : List TypeExpr, dt.typeParams.length = args.length ∧
            (fieldTypes dt args c).foldr TypeExpr.arrow (.named dt.name args) = sort
      | .constant constant result (some _) _ _ =>
        constant = name ∧ result = sort
      | _ => False
  | .apply function argument _ =>
    ∃ input, ExprTyped locals globals function (.arrow input sort) commands unavailableUnderOld ∧
      ExprTyped locals globals argument input commands unavailableUnderOld
termination_by structural expr

def ArmsTyped (locals globals : List Binding) (arms : List (Pattern × Expr))
    (input result : TypeExpr) (commands : List Command) (unavailableUnderOld : List String) : Prop :=
  match arms with
  | [] => True
  | (p, body) :: rest =>
    PatternTyped commands p input ∧ (p.bindings.map Binding.name).Nodup ∧
    ExprTyped (bindLocals locals p.bindings) globals body result commands unavailableUnderOld ∧
    ArmsTyped locals globals rest input result commands unavailableUnderOld
termination_by structural arms

def ExprsTyped (locals globals : List Binding) (values : List Expr) (element : TypeExpr)
    (commands : List Command) (unavailableUnderOld : List String) : Prop :=
  match values with
  | [] => True
  | x :: xs => ExprTyped locals globals x element commands unavailableUnderOld ∧
      ExprsTyped locals globals xs element commands unavailableUnderOld
termination_by structural values

/-- Trigger expressions can have different types within the same group. -/
def TriggerTyped (locals globals : List Binding) (terms : List Expr)
    (commands : List Command) (unavailableUnderOld : List String) : Prop :=
  match terms with
  | [] => True
  | x :: xs => (∃ t, ExprTyped locals globals x t commands unavailableUnderOld) ∧
      TriggerTyped locals globals xs commands unavailableUnderOld
termination_by structural terms

def TriggersTyped (locals globals : List Binding) (groups : List (List Expr))
    (commands : List Command) (unavailableUnderOld : List String) : Prop :=
  match groups with
  | [] => True
  | g :: gs => TriggerTyped locals globals g commands unavailableUnderOld ∧
      TriggersTyped locals globals gs commands unavailableUnderOld
termination_by structural groups

end

def localsAfter (locals : List Binding) : Statement → List Binding
  | .declare binding _ | .initialize binding _ _ => locals ++ [binding]
  | _ => locals

@[expose] def freshName (nameOf : α → String) (locals globals : List α) (name : String) : Bool :=
  !(locals ++ globals).any (fun binding => nameOf binding == name)

@[expose] def writeAllowed (inputs modifies : List String) : Variable → Bool
  | .local name => !inputs.contains name
  | .global name => modifies.contains name

def Writable (program : Program) (locals : List Binding) (target : Variable) (sort : TypeExpr)
    (procedure : Option Procedure := none) : Prop :=
  writeAllowed ((procedure.elim [] Procedure.inputs).map Binding.name)
    (procedure.elim [] Procedure.modifiedGlobals) target ∧
  match target with
  | .local name => ⟨name, sort⟩ ∈ locals
  | .global name => ⟨name, sort⟩ ∈ program.globals

mutual

def StatementTyped (program : Program) (locals : List Binding) (statement : Statement)
    (procedure : Option Procedure := none) (labels : List String := []) : Prop :=
  let typed (expr : Expr) (sort : TypeExpr) := ExprTyped locals program.globals expr sort program.commands
  match statement with
  | .declare binding _ => freshName Binding.name locals program.globals binding.name
  | .initialize binding rhs _ => freshName Binding.name locals program.globals binding.name ∧ typed rhs binding.type
  | .assign target rhs _ => ∃ sort, Writable program locals target sort procedure ∧ typed rhs sort
  | .havoc target _ => ∃ sort, Writable program locals target sort procedure
  | .exit label _ => label ∈ labels
  | .assert condition .. | .assume condition .. => typed condition .bool
  | .branch guard yes no _ =>
    (∀ condition ∈ guard, typed condition .bool) ∧
    BlockTyped program locals yes procedure labels ∧ BlockTyped program locals no procedure labels
  | .loop guard body spec _ =>
    (∀ condition ∈ guard, typed condition .bool) ∧
    (∀ invariant ∈ spec.invariants, typed invariant.condition .bool) ∧
    (∀ measure ∈ spec.decreases, typed measure .int) ∧ BlockTyped program locals body procedure labels
  | .block body label _ => label ∉ labels ∧ BlockTyped program locals body procedure (label :: labels)
  | .call name arguments targets _ =>
    ∃ callee, program.findProcedure? name = some callee ∧
      List.Forall₂ (fun arg binding => typed arg binding.type) arguments callee.inputs ∧
      List.Forall₂ (fun target binding => Writable program locals target binding.type procedure) targets callee.outputs ∧
      targets.Nodup ∧ (∀ name ∈ callee.modifiedGlobals,
        name ∈ procedure.elim [] Procedure.modifiedGlobals ∧ Variable.global name ∉ targets)
  | .cover .. | .choose .. => False
termination_by structural statement

def BlockTyped (program : Program) (locals : List Binding) (statements : List Statement)
    (procedure : Option Procedure := none) (labels : List String := []) : Prop :=
  match statements with
  | [] => True
  | first :: rest => StatementTyped program locals first procedure labels ∧
      BlockTyped program (localsAfter locals first) rest procedure labels
termination_by structural statements

end

structure ProcedureWellFormed (program : Program) (procedure : Procedure) : Prop where
  transparentBody : procedure.opaqueBody = false
  monomorphic : procedure.typeParams = []
  names : ((procedure.inputs ++ procedure.outputs ++ program.globals).map Binding.name).Nodup
  specs : ∀ clause ∈ procedure.specs, match clause with
    | .requires condition .. =>
      ExprTyped procedure.inputs program.globals condition .bool program.commands procedure.modifiedGlobals
    | .ensures condition .. =>
      ExprTyped (procedure.inputs ++ procedure.outputs) program.globals condition .bool program.commands
    | .modifies names _ => ∀ name ∈ names, name ∈ program.globals.map Binding.name
  decreases : ∀ measure ∈ procedure.decreases,
    ExprTyped procedure.inputs program.globals measure .int program.commands
  body : ∃ statements, procedure.body = some statements ∧
    BlockTyped program (procedure.inputs ++ procedure.outputs) statements (some procedure) [procedure.name]

/-- Executable definitions must type-check. Other declarations can be present
without an interpretation in the executable fragment. -/
def CommandTyped (program : Program) (earlier : List Command) : Command → Prop
  | .procedure procedure =>
    match procedure.body with
    | some _ => ProcedureWellFormed program procedure
    | none => True
  | .function function =>
    match function.typeParams, function.body with
    | [], some (.expression body) =>
      let parameters := function.parameters.map fun p => Binding.mk p.name p.type
      (parameters.map Binding.name).Nodup ∧ ExprTyped parameters [] body function.result earlier ∧
        (∀ clause ∈ function.specs, match clause with
          | .requires condition .. => ExprTyped parameters [] condition .bool earlier
          | _ => False)
    | _, _ => True
  | .constant _ sort (some value) _ _ => ExprTyped [] [] value sort earlier
  | .block .. => False
  | _ => True

structure ProgramWellFormed (program : Program) : Prop where
  globalNames : (program.globals.map Binding.name).Nodup
  functionNames : (program.commands.flatMap fun
    | .function function => [function.name]
    | .recursiveFunctions functions _ => functions.map Function.name
    | .constant name .. => [name]
    | _ => []).Nodup
  procedureNames : (program.commands.filterMap fun
    | .procedure procedure => some procedure.name
    | _ => none).Nodup
  commands : ∀ before command after, program.commands = before ++ (command :: after) →
    CommandTyped program before command

end Strata.Boole.Typing
