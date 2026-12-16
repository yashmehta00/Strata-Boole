/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Typing
import all StrataBoole.Boole.Typing

/-! # What a successful Boole frontend must deliver

The declarative typing rules also apply to trees with missing annotations.
The frontend has a stronger obligation, including in declarations that the
execution semantics leaves uninterpreted. This specification is independent
of the parser, resolver and checker used to produce the tree.
-/

public section
namespace Strata.Boole.Frontend
open AST Typing

/-- Every expression has a source type and every identifier has been classified
as a local, global or symbol. Scope and type agreement are separate typing rules. -/
def Resolved (e : Expr) : Prop :=
  e.type?.isSome ∧
  match e with
  | .ident .. => False
  | .literal .. | .variable .. | .symbol .. | .optionNone .. => True
  | .unary _ x _ | .old x _ | .lambda _ x _ => Resolved x
  | .apply x y _ | .binary _ x y _ | .let_in _ x y _ => Resolved x ∧ Resolved y
  | .ternary _ x y z _ | .conditional x y z _ => Resolved x ∧ Resolved y ∧ Resolved z
  | .seqLiteral _ xs _ => terms xs
  | Expr.quant.forall _ triggers body _ | Expr.quant.exists _ triggers body _ =>
    Resolved body ∧ groups triggers
  | .pattern_match x cases _ => Resolved x ∧ arms cases
termination_by structural e
where
  terms : List Expr → Prop
    | [] => True
    | x :: xs => Resolved x ∧ terms xs
  groups : List (List Expr) → Prop
    | [] => True
    | xs :: rest => terms xs ∧ groups rest
  arms : List (Pattern × Expr) → Prop
    | [] => True
    | (_, body) :: rest => Resolved body ∧ arms rest

/-- The annotation is data in the AST. Resolution guarantees it is present. -/
def Resolved.type {e : Expr} (r : Resolved e) : TypeExpr :=
  e.type?.get (by rw [Resolved.eq_def] at r; exact r.1)

/-- A consumer can recover the exact source type from a resolved, typed node. -/
theorem Resolved.annotation {e : Expr} {Γ t}
    (resolved : Resolved e) (typed : ExprTyped Γ e t) :
    e.type? = some t := by
  rw [Resolved.eq_def] at resolved
  have present := resolved.1
  rw [ExprTyped.eq_def] at typed
  exact typed.1.resolve_left (by intro h; simp [h] at present)

/-- Include all expression positions, even attributes, specifications of
bodyless procedures and declarations accepted without a body typing rule. -/
def ResolvedProgram (p : Program) : Prop :=
  ∀ c ∈ p.commands, command c
where
  source (s : SourceInfo) : Prop :=
    ∀ a ∈ s.attributes, ∀ e, a.value = some (.expression e) → Resolved e

  specs (cs : List SpecClause) : Prop :=
    ∀ c ∈ cs, match c with
      | .requires e .. | .ensures e .. => Resolved e
      | .modifies .. => True

  statement : Statement → Prop
    | .declare _ s | .havoc _ s | .exit _ s => source s
    | .initialize _ e s | .assign _ e s | .assert e _ s | .assume e _ s
    | .cover e _ s | .choose _ _ e s => source s ∧ Resolved e
    | .call _ args _ s => source s ∧ ∀ e ∈ args, Resolved e
    | .block body _ s => source s ∧ ∀ stmt ∈ body, statement stmt
    | .branch guard yes no s => source s ∧ (∀ e ∈ guard, Resolved e) ∧
        (∀ stmt ∈ yes, statement stmt) ∧ (∀ stmt ∈ no, statement stmt)
    | .loop guard body spec s => source s ∧ (∀ e ∈ guard, Resolved e) ∧
        (∀ inv ∈ spec.invariants, Resolved inv.condition) ∧
        (∀ e ∈ spec.decreases, Resolved e) ∧ (∀ stmt ∈ body, statement stmt)

  function (f : AST.Function) : Prop :=
    source f.source ∧ specs f.specs ∧ (∀ e ∈ f.decreases, Resolved e) ∧
    ∀ body ∈ f.body, match body with
      | .expression e | .choice _ e => Resolved e

  command : Command → Prop
    | .global .. => True
    | .typeDeclaration _ _ s | .typeAlias _ _ _ _ s | .datatypes _ s => source s
    | .constant _ _ value _ s => source s ∧ ∀ e ∈ value, Resolved e
    | .distinct es _ s => source s ∧ ∀ e ∈ es, Resolved e
    | .function f => function f
    | .recursiveFunctions fs s => source s ∧ ∀ f ∈ fs, function f
    | .axiom prop | .lemma prop => source prop.source ∧ Resolved prop.condition ∧
        ∀ group ∈ prop.triggers, ∀ e ∈ group, Resolved e
    | .block body _ => ∀ stmt ∈ body, statement stmt
    | .procedure proc => source proc.source ∧ specs proc.specs ∧
        (∀ e ∈ proc.decreases, Resolved e) ∧ ∀ body ∈ proc.body, ∀ stmt ∈ body, statement stmt

/-- The postcondition of successful checking. No claim about the draft resolver
or about support for every well-typed feature in a particular semantics. -/
structure Checked (program : Program) : Prop where
  resolved : ResolvedProgram program
  wellFormed : ProgramWellFormed program

/-- The obligation for a future frontend, independent of its input and diagnostic types. -/
def Sound {Input Error : Type} (check : Input → Except Error Program) : Prop :=
  ∀ input program, check input = .ok program → Checked program

end Strata.Boole.Frontend
