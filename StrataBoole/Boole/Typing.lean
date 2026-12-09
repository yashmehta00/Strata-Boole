/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.AST.BooleAST

/-! Declarative typing for the executable Boole fragment. Uninterpreted declarations can accompany it. -/

public section
namespace Strata.Boole.Typing

open Strata.Boole.AST
open Strata.Boole.Semantics

def literalSort : Literal → ValueType
  | .int _ => .int | .bool _ => .bool | .nat _ => .nat | .real _ => .real
  | .string _ => .string | .bitvec width _ => .bitvec width

@[expose] def unaryResult : UnaryOp → ValueType → Option ValueType
  | .neg, .int => some .int
  | .neg, .real => some .real
  | .neg, .bitvec width => some (.bitvec width)
  | .not, .bool => some .bool
  | .intToNat, .int => some .nat
  | .natToInt, .nat => some .int
  | _, _ => none

@[expose] def binaryResult (op : BinaryOp) (sort : ValueType) : Option ValueType :=
  let numeric := match sort with
    | .int | .nat | .real | .bitvec _ => true
    | _ => false
  match op, sort with
  | .eq, _ | .ne, _ =>
    if numeric || sort == .bool || sort == .string then some .bool else none
  | .add, sort | .sub, sort | .mul, sort => if numeric then some sort else none
  | .lt, _ | .le, _ | .gt, _ | .ge, _ => if numeric then some .bool else none
  | .div, .real => some .real
  | .div, .nat | .mod, .nat => some .nat
  | .and, .bool | .or, .bool | .implies, .bool | .iff, .bool => some .bool
  | _, _ => none

@[expose] def globalsUnderOld (globals : List VarDecl) (unavailable : List String) : List VarDecl :=
  globals.filter fun binding => !unavailable.contains binding.name

/-- Expression typing uses the declarations in scope, which have unique names
in a well-formed program. `commands` supplies visible function and constant
declarations, and `remaining` tracks the parameter sorts still to be supplied. -/
def ExprTyped (locals globals : List VarDecl) (expr : Expr) (sort : ValueType)
    (commands : List Command := []) (unavailableUnderOld : List String := [])
    (remaining : List ValueType := []) : Prop :=
  match expr, remaining with
  | .literal value _, [] => literalSort value = sort
  | .variable (.local name) _, [] => ⟨name, sort⟩ ∈ locals
  | .variable (.global name) _, [] => ⟨name, sort⟩ ∈ globals
  | .unary op input operand _, [] =>
    unaryResult op input = some sort ∧ ExprTyped locals globals operand input commands unavailableUnderOld
  | .binary op input left right _, [] =>
    binaryResult op input = some sort ∧
    ExprTyped locals globals left input commands unavailableUnderOld ∧
    ExprTyped locals globals right input commands unavailableUnderOld
  | .conditional result guard yes no _, [] =>
    result = sort ∧ ExprTyped locals globals guard .bool commands unavailableUnderOld ∧
    ExprTyped locals globals yes sort commands unavailableUnderOld ∧
    ExprTyped locals globals no sort commands unavailableUnderOld
  | .old result operand _, [] =>
    result = sort ∧ ExprTyped locals (globalsUnderOld globals unavailableUnderOld)
      operand sort commands unavailableUnderOld
  | .symbol name _, remaining =>
    ∃ command ∈ commands, match command with
      | .function function => function.name = name ∧ function.typeParams = [] ∧
        function.parameters.map Parameter.type = remaining.map TypeExpr.builtin ∧
        function.result = .builtin sort
      | .constant constant (.builtin result) (some _) _ _ =>
        constant = name ∧ remaining = [] ∧ result = sort
      | _ => False
  | .apply function argument _, remaining =>
    ∃ input, ExprTyped locals globals function sort commands unavailableUnderOld (input :: remaining) ∧
      ExprTyped locals globals argument input commands unavailableUnderOld
  | _, _ => False
termination_by structural expr

def localsAfter (locals : List VarDecl) : Statement → List VarDecl
  | .declare binding _ | .initialize binding _ _ => locals ++ [binding]
  | _ => locals

@[expose] def freshName (locals globals : List VarDecl) (name : String) : Bool :=
  !(locals ++ globals).any (·.name == name)

@[expose] def writeAllowed (inputs modifies : List String) : Variable → Bool
  | .local name => !inputs.contains name
  | .global name => modifies.contains name

def Writable (program : Program) (locals : List VarDecl) (target : Variable) (sort : ValueType)
    (procedure : Option Procedure := none) : Prop :=
  writeAllowed ((procedure.elim [] Procedure.inputs).map VarDecl.name)
    (procedure.elim [] Procedure.modifiedGlobals) target ∧
  match target with
  | .local name => ⟨name, sort⟩ ∈ locals
  | .global name => ⟨name, sort⟩ ∈ program.globals

mutual

def StatementTyped (program : Program) (locals : List VarDecl) (statement : Statement)
    (procedure : Option Procedure := none) (labels : List String := []) : Prop :=
  let typed (expr : Expr) (sort : ValueType) := ExprTyped locals program.globals expr sort program.commands
  match statement with
  | .declare binding _ => freshName locals program.globals binding.name
  | .initialize binding rhs _ => freshName locals program.globals binding.name ∧ typed rhs binding.sort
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
      List.Forall₂ (fun arg binding => typed arg binding.sort) arguments callee.inputs ∧
      List.Forall₂ (fun target binding => Writable program locals target binding.sort procedure) targets callee.outputs ∧
      targets.Nodup ∧ (∀ name ∈ callee.modifiedGlobals,
        name ∈ procedure.elim [] Procedure.modifiedGlobals ∧ Variable.global name ∉ targets)
  | .cover .. | .choose .. => False
termination_by structural statement

def BlockTyped (program : Program) (locals : List VarDecl) (statements : List Statement)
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
  names : ((procedure.inputs ++ procedure.outputs ++ program.globals).map VarDecl.name).Nodup
  specs : ∀ clause ∈ procedure.specs, match clause with
    | .requires condition .. =>
      ExprTyped procedure.inputs program.globals condition .bool program.commands procedure.modifiedGlobals
    | .ensures condition .. =>
      ExprTyped (procedure.inputs ++ procedure.outputs) program.globals condition .bool program.commands
    | .modifies names _ => ∀ name ∈ names, name ∈ program.globals.map VarDecl.name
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
      ∃ parameters sort, function.result = .builtin sort ∧
        List.Forall₂ (fun param binding => param.name = binding.name ∧ param.type = .builtin binding.sort)
          function.parameters parameters ∧
        (parameters.map VarDecl.name).Nodup ∧ ExprTyped parameters [] body sort earlier ∧
        (∀ clause ∈ function.specs, match clause with
          | .requires condition .. => ExprTyped parameters [] condition .bool earlier
          | _ => False)
    | _, _ => True
  | .constant _ (.builtin sort) (some value) _ _ => ExprTyped [] [] value sort earlier
  | .constant _ _ (some _) _ _ | .block .. => False
  | _ => True

structure ProgramWellFormed (program : Program) : Prop where
  globalNames : (program.globals.map VarDecl.name).Nodup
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
