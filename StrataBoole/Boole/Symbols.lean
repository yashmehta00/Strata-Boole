/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Expr
import all StrataBoole.Boole.Typing

/-! Construct the symbol environment for typed expressions. Pure functions
check their own requirements when fully applied. Procedure contracts belong
to statement execution. -/

public section
namespace Strata.Boole.Semantics.Typed
open Strata.Boole.AST Strata.Boole.Typing Expression

noncomputable section

/-- Preconditions are checked in declaration order, once all arguments are
bound. A false precondition and an error in its expression remain distinct. -/
private def preconditions {Γ : ExprScope} (name : String) (symbols : Symbols) (specs : List SpecClause)
    (typed : ∀ clause ∈ specs, match clause with
      | .requires e .. => ExprTyped Γ e .bool
      | _ => False) : Build (Meaning Unit) :=
  match specs with
  | [] => .ok (constant ())
  | .requires e _ free _ :: rest => do
    let later ← preconditions name symbols rest
      (fun c hc => typed c (List.mem_cons_of_mem _ hc))
    if free then return later
    let check ← denoteExpr e .bool (typed _ List.mem_cons_self) symbols
    return fun σ => do
      unless ← check σ do throw (.functionPrecondition name)
      later σ
  | .ensures .. :: _ | .modifies .. :: _ => False.elim (typed _ List.mem_cons_self)

/-- A caller can request any sort from `Symbols`. Validate a matching name's
signature once, then pass the equality to the definition. -/
private def defineSymbol (symbols : Symbols) (name : String) (declared : TypeExpr)
    (meaning : (t : ValueType) → t.toTypeExpr = declared → Build (Expression t)) :
    Symbols := fun n t =>
  if n != name then symbols n t else do
    let ⟨actual, eq⟩ ← requireSort declared
    if same : t = actual then meaning t (same.symm ▸ eq) else throw .unsupportedOperation

/-- A named definition closes over earlier symbols only. No caller locals
or mutable globals are visible in a pure function's defining environment. -/
private def addCommand {program : Program} {earlier : List Command}
    (symbols : Symbols) (command : Command)
    (typed : CommandTyped program earlier command) :
    Symbols :=
  match command with
  | .constant name ty (some value) _ _ =>
    defineSymbol symbols name ty fun t eq => do
      let body ← denoteExpr value t (by rw [eq]; exact typed) symbols
      return fun _ => body {}
  | .function {name, parameters, result, typeParams := [], specs,
               body := some (.expression body), ..} =>
    let params := parameters.map fun p => Binding.mk p.name p.type
    let declared := (params.map Binding.type).foldr TypeExpr.arrow result
    defineSymbol symbols name declared fun t signature => do
      have ⟨_, bodyTyped, specsTyped⟩ := typed
      let ⟨r, eq⟩ ← requireSort result
      let check ← preconditions name symbols specs specsTyped
      let value ← denoteExpr body r (by rw [eq]; exact bodyTyped) symbols
      let fn := abstractOver (r := r) (fun σ => do check σ; value σ) params t
        (by rw [eq]; exact signature)
      return fun _ => fn {}
  | .function f => fun n t => if n == f.name then .error .unsupportedOperation else symbols n t
  | _ => symbols

/-- Each command is interpreted with exactly the prefix used in its typing rule. -/
def Symbols.ofProgram (program : Program) (checked : ProgramWellFormed program) : Symbols :=
  go [] program.commands rfl noSymbols
where
  go (before rest : List Command) (split : program.commands = before ++ rest)
      (symbols : Symbols) : Symbols :=
    match rest with
    | [] => symbols
    | c :: cs =>
      go (before ++ [c]) cs (by simpa using split)
        (addCommand symbols c
          (checked.commands before c cs split))

end
end Strata.Boole.Semantics.Typed
