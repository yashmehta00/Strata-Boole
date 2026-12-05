/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.SOS.Semantics

/-! Read-only views of existing source declarations. These helpers extract names,
types, and the original body; they do not compile or interpret the body. -/

public section
namespace Strata.Boole.SOS
open Strata.Boole.Semantics
open StrataDDM

/-- Only the source fields needed to select and enter a procedure body. -/
structure Procedure where
  name : String
  inputs : List VarDecl
  outputs : List VarDecl
  body : Block

def readParameter : BooleDDM.Binding SourceRange → Option VarDecl
  | .mkBinding _ name (.expr ty) => (sourceSort ty).map fun sort => ⟨name.val, sort⟩
  | _ => none

def readParameters : BooleDDM.Bindings SourceRange → Option (List VarDecl)
  | .mkBindings _ bindings => bindings.val.toList.mapM readParameter

def readOutputDeclarations : BooleDDM.MonoDeclList SourceRange → Option (List VarDecl)
  | .monoDeclAtom _ (.mono_bind_mk _ name ty) => do
      return [⟨name.val, ← sourceSort ty⟩]
  | .monoDeclPush _ rest (.mono_bind_mk _ name ty) => do
      return (← readOutputDeclarations rest) ++ [⟨name.val, ← sourceSort ty⟩]

def readOutputs : Option (BooleDDM.MonoDeclList SourceRange) → Option (List VarDecl)
  | none => some []
  | some declarations => readOutputDeclarations declarations

/-- Connect the source view to a real declaration, without screening its body
or specifications. Header decoding remains explicit; execution rules and typing
are separate. No contract correctness or execution completeness is asserted. -/
inductive ProcedureDeclaration : BooleDDM.Command SourceRange → Procedure → Prop where
  | boole : readParameters inputs = some ins → readOutputs outputs.val = some outs →
      ProcedureDeclaration
        (.boole_procedure r name ⟨tr, none⟩ inputs outputs ⟨dr, none⟩ specs ⟨br, some body⟩)
        ⟨name.val, ins, outs, body⟩
  | inherited : readParameters inputs = some ins →
      ProcedureDeclaration
        (.command_procedure r ⟨ar, none⟩ name ⟨tr, none⟩ inputs specs ⟨orr, none⟩ ⟨br, some body⟩)
        ⟨name.val, ins, [], body⟩

def programCommands : Boole.Program → List (BooleDDM.Command SourceRange)
  | .prog _ commands => commands.val.toList

def ProcedureInProgram (program : Boole.Program) (procedure : Procedure) : Prop :=
  ∃ command ∈ programCommands program, ProcedureDeclaration command procedure

end Strata.Boole.SOS
