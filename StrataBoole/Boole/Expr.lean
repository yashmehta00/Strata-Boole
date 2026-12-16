/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.State
public import StrataBoole.Boole.FrontendDraft.Specification
import all StrataBoole.Boole.FrontendDraft.Specification
import all StrataBoole.Boole.Typing
import all StrataBoole.Boole.Values

/-! # Typed expression meanings

Start with `Expression t` and `denoteExpr`. For `x + 1` with integer
`x`, we choose integer addition once. Each use of the resulting function
reads `x` from the supplied state. The operator cases follow the AST traversal.

* `Resolved` guarantees that every node has an annotation. `ExprTyped` justifies it.
* `Build` reports unsupported features and unknown symbols.
* Applying a meaning to a state reports runtime errors such as division by zero.
* `evaluate` packages a successful result for a heterogeneous store.
-/

public section
namespace Strata.Boole.Semantics.Typed
open Strata.Boole.AST Strata.Boole.Typing
open Strata.Boole.Frontend

noncomputable section

/-- A read-only computation. A Boole expression fixes its result to the carrier of t. -/
abbrev Meaning (α : Type) := State → Except RuntimeError α
abbrev Expression (t : ValueType) := Meaning t.Carrier

@[expose] section
namespace Expression
variable {α β γ : Type}

def constant (x : α) : Meaning α := fun _ => .ok x

def lift (f : α → β) (x : Meaning α) : Meaning β := fun σ => f <$> x σ

/-- Both operands see the same state. Propagate the first error. -/
def lift₂ (f : α → β → γ) (x : Meaning α) (y : Meaning β) : Meaning γ :=
  fun σ => do return f (← x σ) (← y σ)

/-- Use this variant when the operation itself can fail, as in division. -/
def lift₂M (f : α → β → Except RuntimeError γ) (x : Meaning α) (y : Meaning β) :
    Meaning γ := fun σ => do f (← x σ) (← y σ)

/-- Only the selected arm runs. Boolean guards use this operation too. -/
def branch (test : Meaning Bool) (yes no : Meaning α) : Meaning α :=
  fun σ => do if ← test σ then yes σ else no σ

def old (x : Meaning α) : Meaning α :=
  fun σ => x { σ with globals := σ.snapshots ++ σ.globals }

/-- The heterogeneous store is the boundary at which a value carries a tag. -/
def read (t : ValueType) (ref : Variable) : Expression t := fun σ => do
  let some v := σ.lookup ref | throw (.undefinedVariable ref)
  if h : v.sort = t then return h ▸ v.data else throw .wrongType

def pack {t : ValueType} (e : Expression t) : Meaning Value :=
  lift (fun x => ⟨t, x⟩) e

/-- A closure can fail when applied, independently of evaluating the argument. -/
def apply {a b : ValueType} (f : Expression (.arrow a b)) (x : Expression a) :
    Expression b := lift₂M (fun g v => g v) f x

def Defined (e : Meaning α) (σ : State) : Prop := ∃ v, e σ = .ok v

/-- A quantifier has no evaluation order. Every instance must be defined,
even if another instance already witnesses truth or falsity. -/
def quantify (all : Bool) (body : α → Meaning Bool) : Meaning Bool := fun σ =>
  open Classical in
  if ∀ x, Defined (body x) σ then
    let holds := fun x => body x σ = .ok true
    .ok (decide (if all then ∀ x, holds x else ∃ x, holds x))
  else .error .undefinedQuantifier

end Expression
end

/-! ## From source types to native carriers -/

inductive InterpretationError where
  | unsupportedType (type : TypeExpr)
  | unsupportedOperation
  | missingSymbol (name : String)
  deriving Repr

abbrev Build := Except InterpretationError

/-- Interpret a source annotation, retaining its equality for the typing proof. -/
private def requireSort (type : TypeExpr) : Build {t : ValueType // t.toTypeExpr = type} :=
  match h : interpretType type with
  | none => .error (.unsupportedType type)
  | some t => .ok ⟨t, toTypeExpr_of_interpretType h⟩

/-! ## Lexical bindings -/
open Expression

/-- Extend this expression’s lexical scope. A new name may shadow a local. -/
private def bindValue (σ : State) (name : String) (v : Value) : State :=
  { σ with locals := (name, v) :: σ.locals }

/-- A pattern either contributes local bindings or misses. Even an empty
list of bindings is a success. PatternTyped excludes ill-sorted patterns. -/
private def matchPattern {commands : List Command} (p : Pattern) (a : ValueType)
    (typed : PatternTyped commands p a.toTypeExpr) : a.Carrier → Option Store :=
  match p with
  | .wildcard => fun _ => some []
  | .bind b => fun x => some [(b.name, ⟨a, x⟩)]
  | .pair l r => by
    cases a with
    | pair s t =>
      have ⟨hl, hr⟩ := typed
      let left := matchPattern l s hl
      let right := matchPattern r t hr
      exact fun (x, y) => do return (← left x) ++ (← right y)
    | _ => exact False.elim typed
  | .none => by
    cases a with
    | option _ => exact fun | none => some [] | some _ => none
    | _ => exact False.elim typed
  | .some inner => by
    cases a with
    | option s => exact fun v => v.bind (matchPattern inner s typed)
    | _ => exact False.elim typed
  -- A constructor pattern requires a named type, outside ValueType for now.
  | .ctor .. => by cases a <;> exact False.elim typed
termination_by structural p

/-- Build curried functions one parameter at a time. The lexical state is
captured on creation, and the last application evaluates the body. -/
private def abstractOver {r : ValueType} (body : Expression r) (bs : List Binding)
    (t : ValueType) (type : t.toTypeExpr = (bs.map Binding.type).foldr TypeExpr.arrow r.toTypeExpr) :
    Expression t :=
  match bs with
  | [] => (ValueType.toTypeExpr_injective type).symm ▸ body
  | b :: bs => by
    -- The signature must be an arrow. Its codomain types the remaining binders.
    cases t <;> try cases type
    rename_i a t
    let inner := abstractOver (r := r) body bs t (TypeExpr.arrow.inj type).2
    exact fun σ => .ok fun x => inner (bindValue σ b.name ⟨a, x⟩)

private def quantifyOver (all : Bool) (body : Meaning Bool) : List Binding → Build (Meaning Bool)
  | [] => .ok body
  | b :: bs => do
    let ⟨a, _⟩ ← requireSort b.type
    let inner ← quantifyOver all body bs
    return quantify all fun x σ => inner (bindValue σ b.name ⟨a, x⟩)

/-- Meanings of named constants and pure functions. For example, `Γ` says
`inc : Int → Int`, while `symbols` supplies the function that adds one.
Mutable variables are read from the state instead. -/
abbrev Symbols := String → (t : ValueType) → Build (Expression t)

def noSymbols : Symbols := fun name _ => .error (.missingSymbol name)

variable {Γ : ExprScope}

/-- Recover a child's type from its annotation and its typing proof from the parent.
For example, inverting the rule for `f x : t` at `x` gives three things:
the domain `a`, a proof of `x : a`, and the remaining proof of `f : a → t`.
The existential proof alone cannot supply the domain as Lean data. -/
private def invertTyping {child : Expr} (resolved : Resolved child) {remaining : TypeExpr → Prop}
    (rule : ∃ a, ExprTyped Γ child a ∧ remaining a) :
    Build {a : ValueType // ExprTyped Γ child a.toTypeExpr ∧ remaining a.toTypeExpr} := do
  let ⟨a, eq⟩ ← requireSort resolved.type
  return ⟨a, by
    obtain ⟨source, typed, rest⟩ := rule
    have same : resolved.type = source := Option.get_of_eq_some _ (resolved.annotation typed)
    rw [eq, same]
    exact ⟨typed, rest⟩⟩

-- The false cases allow different operand sorts. For every other operator,
-- operandSortsEqual proves that both operands share a carrier.
private def requiresSameSort : BinaryOp → Bool
  | .pair | .mapGet | .getOrElse | .seqBuild | .seqContains
  | .seqSelect _ | .seqTake _ | .seqDrop _ => false
  | _ => true

private theorem operandSortsEqual {op : BinaryOp} {a b t : ValueType} (h : requiresSameSort op)
    (rule : binaryResult op a.toTypeExpr b.toTypeExpr = some t.toTypeExpr) : a = b := by
  have same := (ValueType.toTypeExpr_beq a b).mp
  generalize ha : a.toTypeExpr = x, hb : b.toTypeExpr = y at same rule
  unfold binaryResult at rule
  split at rule <;> try cases h
  all_goals try exact ValueType.toTypeExpr_injective (ha.trans hb.symm)
  split at rule
  · contradiction
  · apply same; simpa [bne] using ‹¬(_ != _) = true›

/-! ## From checked syntax to mathematical functions -/

/-- Given Γ ⊢ e : t, construct ⟦e⟧ : State → Except RuntimeError t.Carrier.
The two proofs follow the syntax tree. At each node the first component
concerns its annotation (already accounted for), and the rest describes
its children. In the patterns below, `rx` certifies that `x` is resolved
and `hx` certifies its type. Lean erases both proofs. -/
def denoteExpr {Γ : ExprScope} (e : Expr) (t : ValueType)
    (resolved : Resolved e) (typed : ExprTyped Γ e t.toTypeExpr)
    (symbols : Symbols := noSymbols) : Build (Expression t) :=
  match e, resolved, typed with
  -- Variable names refer to the state. Constants and pure functions refer to symbols.
  | .literal lit _, _, ⟨_, sort⟩ =>
    typedResult lit.toValue.sort (by cases lit <;> exact sort) (constant lit.toValue.data)
  | .variable ref _, _, _ => .ok (read t ref)
  | .symbol name _, _, _ => symbols name t
  | .ident .., ⟨_, impossible⟩, _ => False.elim impossible
  | .optionNone ty _, _, ⟨_, result⟩ => by
    cases t <;> cases result
    exact .ok (constant none)

  -- For x + y the rule gives ∃ a, x : a ∧ ∃ b, y : b ∧ add(a, b) = t.
  -- Each inversion consumes one existential, leaving the rest of that rule.
  | .unary op x _, ⟨_, rx⟩, ⟨_, rule⟩ => do
    let ⟨a, hx, signature⟩ ← invertTyping rx rule
    unary op a signature (← denoteExpr x a rx hx symbols)
  | .binary op x y _, ⟨_, rx, ry⟩, ⟨_, rule⟩ => do
    let ⟨a, hx, rightRule⟩ ← invertTyping rx rule
    let ⟨b, hy, signature⟩ ← invertTyping ry rightRule
    let left ← denoteExpr x a rx hx symbols
    let right ← denoteExpr y b ry hy symbols
    binary op a b signature left right
  | .ternary op x y z _, ⟨_, rx, ry, rz⟩, ⟨_, rule⟩ => do
    let ⟨a, hx, yzRule⟩ ← invertTyping rx rule
    let ⟨b, hy, zRule⟩ ← invertTyping ry yzRule
    let ⟨c, hz, signature⟩ ← invertTyping rz zRule
    let first ← denoteExpr x a rx hx symbols
    let second ← denoteExpr y b ry hy symbols
    let third ← denoteExpr z c rz hz symbols
    ternary op a b c signature first second third

  -- Construct both branches. Only the selected one sees the state.
  | .conditional g yes no _, ⟨_, rg, ry, rn⟩, ⟨_, hg, hy, hn⟩ => do
    let guard ← denoteExpr g .bool rg hg symbols
    let thenArm ← denoteExpr yes t ry hy symbols
    let elseArm ← denoteExpr no t rn hn symbols
    return branch guard thenArm elseArm
  | .old x _, ⟨_, rx⟩, ⟨_, hx⟩ => do
    return old (← denoteExpr x t rx hx symbols)

  -- Application recovers the domain from the argument, abstraction the range
  -- from the body. Both rules put that child's typing premise second.
  | .apply f x _, ⟨_, rf, rx⟩, ⟨_, rule⟩ => do
    let ⟨a, hx, hf⟩ ← invertTyping rx (rule.imp fun _ => And.symm)
    let fn ← denoteExpr f (.arrow a t) rf hf symbols
    let arg ← denoteExpr x a rx hx symbols
    return Expression.apply fn arg
  | .lambda bs body _, ⟨_, rb⟩, ⟨_, _, _, rule⟩ => do
    let ⟨r, hb, signature⟩ ← invertTyping rb (rule.imp fun _ => And.symm)
    let inner ← denoteExpr body r rb hb symbols
    return abstractOver (r := r) inner bs t signature
  | .let_in b x body _, ⟨_, rx, rb⟩, ⟨_, result, hx, hb⟩ => do
    let ⟨a, eq⟩ ← requireSort b.type
    let value ← denoteExpr x a rx (eq.symm ▸ hx) symbols
    let inner ← denoteExpr body .bool rb hb symbols
    typedResult .bool result.symm fun σ => do inner (bindValue σ b.name ⟨a, ← value σ⟩)

  -- Triggers guide solvers. Only the bound variables and body affect truth.
  | Expr.quant.forall bs _ body _, ⟨_, rb, _⟩, ⟨_, result, _, _, _, hb⟩ => do
    let inner ← denoteExpr body .bool rb hb symbols
    typedResult .bool result.symm (← quantifyOver true inner bs)
  | Expr.quant.exists bs _ body _, ⟨_, rb, _⟩, ⟨_, result, _, _, _, hb⟩ => do
    let inner ← denoteExpr body .bool rb hb symbols
    typedResult .bool result.symm (← quantifyOver false inner bs)

  | .seqLiteral ty xs _, ⟨_, elements⟩, ⟨_, result, items⟩ => by
    cases t <;> cases result
    exact sequenceMeaning xs _ elements items
  -- Evaluate x once. The first matching pattern chooses the body and its locals.
  | .pattern_match x arms _, ⟨_, rx, ra⟩, ⟨_, _, rule⟩ => do
    let ⟨a, hx, _, armsTyped⟩ ← invertTyping rx rule
    let scrutinee ← denoteExpr x a rx hx symbols
    let select ← armsMeaning arms a t ra armsTyped
    return fun σ => do select (← scrutinee σ) σ
termination_by structural e
where
  -- Sequence elements are evaluated from left to right in the same state.
  sequenceMeaning {Γ : ExprScope} (xs : List Expr) (a : ValueType)
      (resolved : Resolved.terms xs) (h : ExprsTyped Γ xs a.toTypeExpr)
      : Build (Expression (.sequence a)) :=
    match xs, resolved, h with
    | [], _, _ => .ok (constant [])
    | x :: rest, ⟨rx, rs⟩, ⟨hx, hs⟩ => do
      return lift₂ List.cons (← denoteExpr x a rx hx symbols) (← sequenceMeaning rest a rs hs)
  termination_by structural xs

  /-- Try arms in source order. Once a pattern matches, an error in its body
  is the result of the whole match. Only that body sees the new bindings. -/
  armsMeaning {Γ : ExprScope} (arms : List (Pattern × Expr)) (a t : ValueType)
      (resolved : Resolved.arms arms) (typed : ArmsTyped Γ arms a.toTypeExpr t.toTypeExpr)
      : Build (a.Carrier → Expression t) :=
    match arms, resolved, typed with
    -- A suffix may be empty even though the complete match must be exhaustive.
    | [], _, _ => .ok fun _ _ => .error .nonExhaustiveMatch
    | (p, body) :: rest, ⟨rb, rs⟩, ⟨hp, _, hb, hs⟩ => do
      let bindingsFor := matchPattern p a hp
      let arm ← denoteExpr body t rb hb symbols
      let next ← armsMeaning rest a t rs hs
      return fun value =>
        match bindingsFor value with
        | none => next value
        | some bindings => fun σ => arm { σ with locals := bindings ++ σ.locals }
  termination_by structural arms

  -- An expression built at sort a can be used at the requested sort t
  -- because the typing rule proves their source types equal. No runtime cast.
  typedResult (a : ValueType) (eq : a.toTypeExpr = t.toTypeExpr) (x : Expression a) :
      Build (Expression t) := .ok (ValueType.toTypeExpr_injective eq ▸ x)

  -- Operator signatures return an Option. For example, integer negation
  -- gives some .int = some t.toTypeExpr. Cancel both wrappers here.
  opResult (a : ValueType) (rule : some a.toTypeExpr = some t.toTypeExpr) :=
    typedResult a (Option.some.inj rule)

  /- Unary operators -/
  unary (op : UnaryOp) (a : ValueType)
      (rule : unaryResult op a.toTypeExpr = some t.toTypeExpr) (x : Expression a) :
      Build (Expression t) :=
    match op, a with
    | .neg, .int => opResult .int rule (lift (- ·) x)
    | .neg, .real => opResult .real rule (lift (- ·) x)
    | .neg, .bitvec w => opResult (.bitvec w) rule (lift (- ·) x)
    | .not, .bool => opResult .bool rule (lift (! ·) x)
    | .bitNot, .bitvec w => opResult (.bitvec w) rule (lift (~~~ ·) x)
    | .asUInt, .bitvec _ => opResult .int rule (lift (fun v => Int.ofNat v.toNat) x)
    | .asSInt, .bitvec _ => opResult .int rule (lift BitVec.toInt x)
    | .intToBitvec w, .int => opResult (.bitvec w) rule (lift (BitVec.ofInt w) x)
    | .intToNat, .int => opResult .nat rule (lift Int.toNat x)
    | .natToInt, .nat => opResult .int rule (lift Int.ofNat x)
    | .fst, .pair l _ => opResult l rule (lift Prod.fst x)
    | .snd, .pair _ r => opResult r rule (lift Prod.snd x)
    | .isPair, .pair .. => opResult .bool rule (lift (fun _ => true) x)
    | .optionSome, s => opResult (.option s) rule (lift some x)
    | .isSome, .option _ => opResult .bool rule (lift Option.isSome x)
    | .optionGet, .option s => opResult s rule fun σ => do
      let some v ← x σ | throw .emptyOption
      return v
    | .mapConst key, s => do
      let ⟨k, eq⟩ ← requireSort key
      opResult (.map k s) (by rw [ValueType.toTypeExpr, eq]; exact rule) (lift (fun v _ => v) x)
    | .seqLength, .sequence _ => opResult .int rule (lift (fun l => Int.ofNat l.length) x)
    | .seqDropFirst, .sequence s => opResult (.sequence s) rule fun σ => do
      let _ :: tail ← x σ | throw .indexOutOfBounds
      return tail
    | _, _ => .error .unsupportedOperation

  /- Arithmetic and comparisons shared by numeric sorts -/
  checkedDiv {α : Type} [Zero α] [DecidableEq α] (op : α → α → α) (x y : α) :
      Except RuntimeError α :=
    if y = 0 then .error .divisionByZero else .ok (op x y)

  -- Arithmetic preserves the operand sort. Comparisons always produce Bool.
  numeric (a : ValueType) [Add a.Carrier] [Sub a.Carrier] [Mul a.Carrier]
      [LT a.Carrier] [LE a.Carrier] [DecidableLT a.Carrier] [DecidableLE a.Carrier]
      (x y : Expression a) (op : BinaryOp)
      (rule : binaryResult op a.toTypeExpr a.toTypeExpr = some t.toTypeExpr) :
      Build (Expression t) :=
    match op with
    | .add | .sub | .mul =>
      have out : a.toTypeExpr = t.toTypeExpr := by
        cases a <;> simp [binaryResult, ValueType.toTypeExpr, bne] at rule ⊢ <;> exact rule.2
      let f : a.Carrier → a.Carrier → a.Carrier := match op with
        | .add => (· + ·)
        | .sub => (· - ·)
        | _ => (· * ·)
      typedResult a out (lift₂ f x y)
    | .lt | .le | .gt | .ge =>
      have out : TypeExpr.bool = t.toTypeExpr := by
        cases a <;> simp [binaryResult, ValueType.toTypeExpr, bne] at rule ⊢ <;> exact rule.2
      let compare (u v : a.Carrier) := match op with
        | .lt => decide (u < v)
        | .le => decide (u ≤ v)
        | .gt => decide (u > v)
        | _ => decide (u ≥ v)
      typedResult .bool out (lift₂ compare x y)
    | _ => .error .unsupportedOperation

  /-- Concrete scalar equalities reduce in Lean. Higher-order domains can use
  mathematical equality even when no executable comparison is available. -/
  equality : (a : ValueType) → DecidableEq a.Carrier
    | .int | .nat | .bool | .string | .bitvec _ | .real => inferInstance
    | _ => Classical.typeDecidableEq _

  -- Discharge the equality guard in the signature for same-sort operators.
  sameResult {a : ValueType} (r : ValueType)
      (rule : (if a.toTypeExpr != a.toTypeExpr then none else some r.toTypeExpr) = some t.toTypeExpr) :=
    opResult r (by split at rule <;> first | contradiction | exact rule)

  /- Binary operators whose operands share a carrier -/
  sameSort (op : BinaryOp) (l : ValueType)
      (rule : binaryResult op l.toTypeExpr l.toTypeExpr = some t.toTypeExpr)
      (x y : Expression l) : Build (Expression t) := open Classical in
    match op, l with
    | .eq, a | .ne, a =>
      letI := equality a
      sameResult .bool rule
        (lift₂ (fun u v => if op == .ne then decide (u ≠ v) else decide (u = v)) x y)
    | .extEq, .map k v =>
      sameResult .bool rule
        (lift₂ (fun x y => decide (x = y)) x y)
    -- Logical guards restrict the domain on which the right operand must be defined.
    | .and, .bool => opResult .bool rule (branch x y (constant false))
    | .or, .bool => opResult .bool rule (branch x (constant true) y)
    | .implies, .bool => opResult .bool rule (branch x y (constant true))
    | .iff, .bool => opResult .bool rule (lift₂ (· == ·) x y)
    | .div, .int => opResult .int rule (lift₂M (checkedDiv (· / ·)) x y)
    | .div, .nat => opResult .nat rule (lift₂M (checkedDiv (· / ·)) x y)
    | .div, .real => opResult .real rule (lift₂M (checkedDiv (· / ·)) x y)
    | .mod, .int => opResult .int rule (lift₂ (· % ·) x y)
    | .mod, .nat => opResult .nat rule (lift₂ (· % ·) x y)
    | .seqAppend, .sequence s => sameResult (.sequence s) rule (lift₂ List.append x y)
    | arith, .int => numeric .int x y arith rule
    | arith, .nat => numeric .nat x y arith rule
    | arith, .real => numeric .real x y arith rule
    | .bitAnd, .bitvec w => sameResult (.bitvec w) rule (lift₂ (· &&& ·) x y)
    | .bitOr, .bitvec w => sameResult (.bitvec w) rule (lift₂ (· ||| ·) x y)
    | .bitXor, .bitvec w => sameResult (.bitvec w) rule (lift₂ (· ^^^ ·) x y)
    | .shl, .bitvec w => sameResult (.bitvec w) rule (lift₂ (· <<< ·) x y)
    | .logicalShr, .bitvec w => sameResult (.bitvec w) rule (lift₂ (· >>> ·) x y)
    | .arithmeticShr, .bitvec w => sameResult (.bitvec w) rule (lift₂ (fun u v => u.sshiftRight v.toNat) x y)
    | .signedLt, .bitvec w => sameResult .bool rule (lift₂ BitVec.slt x y)
    | .signedLe, .bitvec w => sameResult .bool rule (lift₂ BitVec.sle x y)
    | .signedGt, .bitvec w => sameResult .bool rule (lift₂ (flip BitVec.slt) x y)
    | .signedGe, .bitvec w => sameResult .bool rule (lift₂ (flip BitVec.sle) x y)
    | .div, .bitvec w => sameResult (.bitvec w) rule (lift₂M (checkedDiv BitVec.udiv) x y)
    | .signedDiv, .bitvec w => sameResult (.bitvec w) rule (lift₂M (checkedDiv BitVec.sdiv) x y)
    | .mod, .bitvec w => sameResult (.bitvec w) rule (lift₂ BitVec.umod x y)
    | .signedMod, .bitvec w => sameResult (.bitvec w) rule (lift₂ BitVec.smod x y)
    | arith, .bitvec w => numeric (.bitvec w) x y arith rule
    | _, _ => .error .unsupportedOperation

  -- For a lookup m[i], the index must have the map’s key type. Extract
  -- that equality and the result type from the same signature rule.
  matchingSorts {a b : ValueType} {r : TypeExpr}
      (rule : (if a.toTypeExpr == b.toTypeExpr then some r else none) = some t.toTypeExpr) :
      a = b ∧ some r = some t.toTypeExpr := by
    split at rule
    · exact ⟨(ValueType.toTypeExpr_beq a b).mp ‹_›, rule⟩
    · contradiction

  binary (op : BinaryOp) (a b : ValueType)
      (rule : binaryResult op a.toTypeExpr b.toTypeExpr = some t.toTypeExpr)
      (x : Expression a) (y : Expression b) : Build (Expression t) :=
    if h : requiresSameSort op then
      have eq := operandSortsEqual h rule
      sameSort op a (by subst b; exact rule) x (eq.symm ▸ y)
    else match op, a, b with
    | .pair, l, r => opResult (.pair l r) rule (lift₂ Prod.mk x y)
    | .mapGet, .map k v, i =>
      have ⟨eq, resultType⟩ := matchingSorts rule
      opResult v resultType (lift₂ (fun f j => f j) x (eq.symm ▸ y))
    | .getOrElse, .option s, d =>
      have ⟨eq, resultType⟩ := matchingSorts rule
      opResult s resultType (lift₂ Option.getD x (eq.symm ▸ y))
    | .seqBuild, .sequence s, r =>
      have ⟨eq, resultType⟩ := matchingSorts rule
      opResult (.sequence s) resultType (lift₂ (fun xs v => xs ++ [v]) x (eq.symm ▸ y))
    | .seqContains, .sequence s, r =>
      have ⟨eq, resultType⟩ := matchingSorts rule
      letI := equality s
      opResult .bool resultType (lift₂ (fun xs v => decide (v ∈ xs)) x (eq.symm ▸ y))
    | .seqSelect .checked, .sequence s, .int =>
      opResult s rule (lift₂M (fun xs i => do
        if i < 0 then throw .indexOutOfBounds
        let some v := xs[i.toNat]? | throw .indexOutOfBounds
        return v) x y)
    | .seqTake .checked, .sequence s, .int | .seqDrop .checked, .sequence s, .int =>
      opResult (.sequence s) rule (lift₂M (fun xs i => do
        unless 0 ≤ i ∧ i ≤ xs.length do throw .indexOutOfBounds
        return if op == .seqTake .checked then xs.take i.toNat else xs.drop i.toNat) x y)
    -- Unchecked sequence operations still need a meaning for out-of-range indices.
    | _, _, _ => .error .unsupportedOperation

  /- Map and sequence updates, and sequence slices -/
  ternary (op : TernaryOp) (a b c : ValueType)
      (rule : ternaryResult op a.toTypeExpr b.toTypeExpr c.toTypeExpr = some t.toTypeExpr)
      (x : Expression a) (y : Expression b) (z : Expression c) :
      Build (Expression t) :=
    match op, a, b, c with
    | .mapSet, .map k v, i, r =>
      have ⟨keyType, valueType, resultType⟩ :
          k = i ∧ v = r ∧ some (.map k v : ValueType).toTypeExpr = some t.toTypeExpr := by
        simpa [ternaryResult, ValueType.toTypeExpr, and_assoc] using rule
      opResult (.map k v) resultType fun σ => do
        let f ← x σ
        let key ← (keyType.symm ▸ y : Expression k) σ
        let replacement ← (valueType.symm ▸ z : Expression v) σ
        return fun j =>
          letI := equality k
          if j = key then replacement else f j
    | .seqUpdate .checked, .sequence s, .int, r =>
      have ⟨eq, resultType⟩ := matchingSorts rule
      opResult (.sequence s) resultType fun σ => do
        let xs ← x σ
        let i ← y σ
        let value ← (eq.symm ▸ z : Expression s) σ
        unless 0 ≤ i ∧ i < xs.length do throw .indexOutOfBounds
        return xs.set i.toNat value
    | .seqSubrange, .sequence s, .int, .int =>
      opResult (.sequence s) rule fun σ => do
        let xs ← x σ
        let lo ← y σ
        let hi ← z σ
        unless 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ xs.length do throw .indexOutOfBounds
        return (xs.drop lo.toNat).take (hi - lo).toNat
    | _, _, _, _ => .error .unsupportedOperation

/-- At a statement boundary only, package the result for the existing store.
A failed construction is separate from an error reached in a particular state. -/
def evaluate (e : Expr) (t : ValueType)
    (resolved : Resolved e) (h : ExprTyped Γ e t.toTypeExpr)
    (symbols : Symbols := noSymbols) : Build (Meaning Value) := do
  let meaning ← denoteExpr e t resolved h symbols
  return pack (t := t) meaning

/-! ## Named functions and constants -/

/-- Preconditions are checked in declaration order, once all arguments are
bound. A false precondition and an error in its expression remain distinct. -/
private def preconditions {Γ : ExprScope} (name : String) (symbols : Symbols) (specs : List SpecClause)
    (resolved : ResolvedProgram.specs specs)
    (typed : ∀ clause ∈ specs, match clause with
      | .requires e .. => ExprTyped Γ e .bool
      | _ => False) : Build (Meaning Unit) :=
  match specs with
  | [] => .ok (constant ())
  | .requires e _ free _ :: rest => do
    let later ← preconditions name symbols rest
      (fun c hc => resolved c (List.mem_cons_of_mem _ hc))
      (fun c hc => typed c (List.mem_cons_of_mem _ hc))
    if free then return later
    let check ← denoteExpr e .bool (resolved _ List.mem_cons_self) (typed _ List.mem_cons_self) symbols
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
    (resolved : ResolvedProgram.command command) (typed : CommandTyped program earlier command) :
    Symbols :=
  match command with
  | .constant name ty (some value) _ _ =>
    defineSymbol symbols name ty fun t eq => do
      let body ← denoteExpr value t (resolved.2 _ rfl) (by rw [eq]; exact typed) symbols
      return fun _ => body {}
  | .function {name, parameters, result, typeParams := [], specs,
               body := some (.expression body), ..} =>
    let params := parameters.map fun p => Binding.mk p.name p.type
    let declared := (params.map Binding.type).foldr TypeExpr.arrow result
    defineSymbol symbols name declared fun t signature => do
      have ⟨_, bodyTyped, specsTyped⟩ := typed
      have ⟨_, specsResolved, _, bodyResolved⟩ := resolved
      let ⟨r, eq⟩ ← requireSort result
      let check ← preconditions name symbols specs specsResolved specsTyped
      let value ← denoteExpr body r (bodyResolved _ rfl) (by rw [eq]; exact bodyTyped) symbols
      let fn := abstractOver (r := r) (fun σ => do check σ; value σ) params t
        (by rw [eq]; exact signature)
      return fun _ => fn {}
  | .function f => fun n t => if n == f.name then .error .unsupportedOperation else symbols n t
  | _ => symbols

/-- Each command is interpreted with exactly the prefix used in its typing rule. -/
def Symbols.ofProgram (program : Program) (checked : Checked program) : Symbols :=
  go [] program.commands rfl noSymbols
where
  go (before rest : List Command) (split : program.commands = before ++ rest)
      (symbols : Symbols) : Symbols :=
    match rest with
    | [] => symbols
    | c :: cs =>
      go (before ++ [c]) cs (by simpa using split)
        (addCommand symbols c (checked.resolved c (by rw [split]; simp))
          (checked.wellFormed.commands before c cs split))

/-! ## Reasoning about constructed meanings -/

namespace Expression
variable {α β γ : Type}

theorem lift₂_ok (f : α → β → γ) {x : Meaning α} {y : Meaning β} {σ a b}
    (hx : x σ = .ok a) (hy : y σ = .ok b) :
    lift₂ f x y σ = .ok (f a b) := by
  simp [lift₂, hx, hy]
  rfl

theorem quantify_defined {all : Bool} {body : α → Meaning Bool} {σ} :
    Defined (quantify all body) σ ↔ ∀ x, Defined (body x) σ := by
  unfold Defined quantify
  split
  · exact ⟨fun _ => by assumption, fun _ => ⟨_, rfl⟩⟩
  · simp_all [Defined]

theorem forall_true {body : α → Meaning Bool} {σ} :
    quantify true body σ = .ok true ↔ ∀ x, body x σ = .ok true := by
  unfold quantify
  split
  · simp
  · rename_i undef
    exact iff_of_false (by simp) (fun h => undef fun x => ⟨true, h x⟩)

theorem exists_true {body : α → Meaning Bool} {σ} :
    quantify false body σ = .ok true ↔
      (∀ x, Defined (body x) σ) ∧ ∃ x, body x σ = .ok true := by
  unfold quantify
  split <;> simp_all

end Expression

end
end Strata.Boole.Semantics.Typed
