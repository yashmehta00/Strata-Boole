/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.AST.BooleAST
public import StrataBoole.Boole.State
import StrataBoole.Boole.Typing

/-! # Source bindings, scopes and procedure interfaces -/

public section
namespace Strata.Boole.Hoare
open Strata.Boole.Semantics
open StrataDDM

/-- An individual specification clause, used by the Hoare compiler. -/
structure Clause (E : Type) where
  label : String
  free : Bool
  condition : E

/-- Contracts remain separate from procedure-body execution. -/
structure Contract (E : Type) where
  requires : List (Clause E) := []
  ensures : List (Clause E) := []
  modifies : List String := []

/-- A procedure's interface, contract meanings and body meaning. -/
structure ProcedureData (E S : Type) where
  name : String
  inputs : List VarDecl
  outputs : List VarDecl
  contract : Contract E
  body : S

/-- Program declarations containing meanings, not another statement AST. -/
structure ProgramData (E S : Type) where
  globals : List VarDecl
  procedures : List (ProcedureData E S)

/-- An unsupported construct or invalid source binding, with its source location. -/
structure CompileError where
  range : SourceRange
  message : String
  deriving Repr

/-- Named bindings visible while compiling Hoare expressions and statements. -/
structure Scope where
  globals : List VarDecl := []
  locals : List VarDecl := []
  modifies : List String := []
  labels : List String := []

abbrev CompileM := StateT Scope (Except CompileError)

def reject (range : SourceRange) (message : String) : CompileM α :=
  throw ⟨range, message⟩

def withScope (action : CompileM α) : CompileM α := do
  let saved ← get
  let result ← action
  set saved
  return result

def findBinding (name : String) (bindings : List VarDecl) : Option VarDecl :=
  bindings.find? (fun b => b.name == name)

def fresh (range : SourceRange) (binding : VarDecl) : CompileM Unit := do
  let scope ← get
  if binding.name.isEmpty || binding.name.contains ' ' then
    reject range "Variable names must be nonempty and contain no spaces"
  unless Typing.freshName VarDecl.name scope.locals scope.globals binding.name do
    reject range s!"Duplicate or shadowed variable '{binding.name}' is outside this fragment"

def lookupBinding (range : SourceRange) (reference : Variable) : CompileM VarDecl := do
  let scope ← get
  match reference with
  | .local name =>
    let some binding := findBinding name scope.locals | reject range s!"Unknown local '{name}'"
    return binding
  | .global name =>
    let some binding := findBinding name scope.globals | reject range s!"Unknown global '{name}'"
    return binding

def sourceLabel (range : SourceRange) (label : Option String) : String :=
  label.getD s!"at_{range.start}"

end Strata.Boole.Hoare
