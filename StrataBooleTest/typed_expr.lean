/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all StrataBoole.Boole.Expr
import all StrataBoole.Boole.FrontendDraft.Specification
import all StrataBoole.Boole.AST.BooleAST
import all StrataBoole.Boole.Typing
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Values

namespace Strata.Boole.TypedExpressionTest
open AST Typing Semantics Semantics.Typed Frontend
noncomputable section

-- Test trees carry the same annotations as a successful frontend result.
attribute [local simp] Resolved Resolved.terms Resolved.groups Resolved.arms Expr.info Expr.type?

@[local simp] private def intInfo : ExprInfo := { type? := some .int }
@[local simp] private def boolInfo : ExprInfo := { type? := some .bool }
@[local simp] private def fnInfo : ExprInfo := { type? := some (.arrow .int .int) }

@[local simp] private def int (n : Int) := Expr.literal (.int n) { type? := some .int }
@[local simp] private def x := Expr.variable (.local "x") { type? := some .int }
@[local simp] private def param : Binding := ⟨"x", .int⟩
@[local simp] private def plusOne := Expr.binary .add x (int 1) { type? := some .int }
@[local simp] private def app := Expr.apply (.lambda [param] plusOne fnInfo) (int 3) intInfo

private theorem typedApp : ExprTyped {} app .int := by
  refine ⟨.inr rfl, .int, ⟨.inr rfl, by simp, by simp, .int, rfl, ?_⟩, ⟨.inr rfl, rfl⟩⟩
  exact ⟨.inr rfl, .int, ⟨.inr rfl, List.mem_cons_self⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩

-- Interpret the entire AST, including the lambda and application.
example :
    denoteExpr app .int (by simp) typedApp = .ok (fun _ => .ok 4) := by
  rfl

example :
    evaluate app .int (by simp) typedApp = .ok (fun _ => .ok (.int 4)) := by
  rfl

-- The second application retains the first argument in the closure.
@[local simp] private def curried :=
  let f := Expr.lambda [param, ⟨"y", .int⟩] plusOne { type? := some (.arrow .int (.arrow .int .int)) }
  Expr.apply (.apply f (int 3) fnInfo) (int 8) intInfo
private theorem typedCurried : ExprTyped {} curried .int := by
  refine ⟨.inr rfl, .int, ⟨.inr rfl, .int, ?_, ⟨.inr rfl, rfl⟩⟩, ⟨.inr rfl, rfl⟩⟩
  refine ⟨.inr rfl, by simp, by simp [param], .int, rfl, ?_⟩
  exact ⟨.inr rfl, .int, ⟨.inr rfl, by simp [bindLocals, param]⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩

example : denoteExpr curried .int (by simp) typedCurried = .ok (fun _ => .ok 4) := by rfl

-- A typed expression can be evaluated in many states.
example (n : Int) :
    let h : ExprTyped { locals := [param] } plusOne .int :=
      ⟨.inr rfl, .int, ⟨.inr rfl, List.mem_cons_self⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩
    (denoteExpr plusOne .int (by simp) h).map
      (fun run => run { locals := [("x", .int n)] }) = .ok (.ok (n + 1)) := by rfl

-- A static scope describes declarations. A supplied state can still violate it.
example :
    let h : ExprTyped { locals := [param] } x .int := ⟨.inr rfl, List.mem_cons_self⟩
    (denoteExpr x .int (by simp) h).map (fun run =>
      run { locals := [("x", .bool false)] }) = .ok (.error .wrongType) := by rfl

-- A lambda can be constructed safely and then fail on a particular argument.
@[local simp] private def divide := Expr.binary .div (int 4) x { type? := some .int }
@[local simp] private def bad := Expr.apply (.lambda [param] divide fnInfo) (int 0) { type? := some .int }
private theorem typedBad : ExprTyped {} bad .int := by
  refine ⟨.inr rfl, .int, ⟨.inr rfl, by simp, by simp, .int, rfl, ?_⟩, ⟨.inr rfl, rfl⟩⟩
  exact ⟨.inr rfl, .int, ⟨.inr rfl, rfl⟩, .int, ⟨.inr rfl, List.mem_cons_self⟩, rfl⟩

example : denoteExpr bad .int (by simp) typedBad = .ok (fun _ => .error .divisionByZero) := by rfl

-- An unselected branch never executes its division.
example :
    let e := Expr.conditional (.literal (.bool false) boolInfo) bad (int 7) intInfo
    let h : ExprTyped {} e .int :=
      ⟨.inr rfl, ⟨.inr rfl, rfl⟩, typedBad, ⟨.inr rfl, rfl⟩⟩
    denoteExpr e .int (by simp [e]) h = .ok (fun _ => .ok 7) := by rfl

@[local simp] private def boolean (b : Bool) := Expr.literal (.bool b) { type? := some .bool }
@[local simp] private def badTest := Expr.binary .lt bad (int 0) { type? := some .bool }
private theorem typedTest : ExprTyped {} badTest .bool :=
  ⟨.inr rfl, .int, typedBad, .int, ⟨.inr rfl, rfl⟩, rfl⟩

example :
    let e := Expr.binary .implies (boolean false) badTest boolInfo
    let h : ExprTyped {} e .bool :=
      ⟨.inr rfl, .bool, ⟨.inr rfl, rfl⟩, .bool, typedTest, rfl⟩
    denoteExpr e .bool (by simp [e]) h = .ok (fun _ => .ok true) := by rfl

-- Typing alone permits a missing annotation, but denoteExpr also needs Resolved.
example :
    let e := Expr.unary .neg (.literal (.int 2)) intInfo
    ExprTyped {} e .int ∧ ¬ Resolved e :=
  ⟨⟨.inr rfl, .int, ⟨.inl rfl, rfl⟩, rfl⟩, by simp⟩

-- Quantification is over the entire mathematical domain.
example (σ : State) :
    Expression.quantify true (fun n : Int => fun _ => .ok (decide (n ≤ n))) σ = .ok true := by
  rw [Expression.forall_true]
  simp

-- Even an existential with a true witness must have a defined body everywhere.
example (σ : State) :
    Expression.quantify false
      (fun b : Bool => fun _ => if b then .ok true else .error .emptyOption) σ =
      .error .undefinedQuantifier := by
  simp [Expression.quantify, Expression.Defined]

@[local simp] private def ge := Expr.binary .ge x (int 0) { type? := some .bool }
private theorem geTyped : ExprTyped { locals := [param] } ge .bool :=
  ⟨.inr rfl, .int, ⟨.inr rfl, List.mem_cons_self⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩

example :
    let e := Expr.quant.exists [param] [] ge boolInfo
    let h : ExprTyped {} e .bool :=
      ⟨.inr rfl, rfl, by simp, by simp, trivial, geTyped⟩
    (denoteExpr e .bool (by simp [e]) h).map (fun run => run {}) = .ok (.ok true) := by
  change Except.ok (Expression.quantify false
    (fun n : Int => fun _ => .ok (decide (n ≥ 0))) {}) = _
  congr 1
  rw [Expression.exists_true]
  exact ⟨fun _ => ⟨_, rfl⟩, 0, rfl⟩

-- A guarded, partial operation is defined on the whole quantifier domain.
@[local simp] private def nonzero := Expr.binary .ne x (int 0) { type? := some .bool }
@[local simp] private def divSelf := Expr.binary .div x x { type? := some .int }
@[local simp] private def one := Expr.binary .eq divSelf (int 1) { type? := some .bool }
@[local simp] private def guarded :=
  Expr.quant.forall [param] [] (.binary .implies nonzero one boolInfo) boolInfo
private theorem typedGuard : ExprTyped {} guarded .bool := by
  have hx : ExprTyped { locals := [param] } x .int := ⟨.inr rfl, List.mem_cons_self⟩
  have hd : ExprTyped { locals := [param] } divSelf .int := ⟨.inr rfl, .int, hx, .int, hx, rfl⟩
  refine ⟨.inr rfl, rfl, by simp, by simp, trivial, .inr rfl, .bool, ?_, .bool, ?_, rfl⟩
  · exact ⟨.inr rfl, .int, hx, .int, ⟨.inr rfl, rfl⟩, rfl⟩
  · exact ⟨.inr rfl, .int, hd, .int, ⟨.inr rfl, rfl⟩, rfl⟩

example (σ : State) : (denoteExpr guarded .bool (by simp) typedGuard).map (fun run => run σ) =
    .ok (.ok true) := by
  change Except.ok (Expression.quantify true (fun n : Int =>
    Expression.branch (fun _ => .ok (decide (n ≠ 0)))
      (Expression.lift₂ (fun a b : Int => decide (a = b))
        (fun _ => if n = 0 then .error .divisionByZero else .ok (n / n)) (fun _ => .ok 1))
      (fun _ => .ok true)) σ) = _
  congr 1
  rw [Expression.forall_true]
  intro n
  unfold Expression.branch Expression.lift₂
  by_cases hn : n = 0
  · subst n; rfl
  · simp [hn, Int.ediv_self hn, Bind.bind, Except.bind]
    rfl

-- Snapshot lookup, independent of the current global.
example :
    let e := Expr.old (.variable (.global "g") intInfo) intInfo
    let h : ExprTyped { globals := [⟨"g", .int⟩] } e .int := ⟨.inr rfl, .inr rfl, List.mem_cons_self⟩
    (denoteExpr e .int (by simp [e]) h).map (fun run =>
      run { globals := [("g", .int 5)], snapshots := [("g", .int 1)] }) = .ok (.ok 1) := by rfl

-- Real division uses Mathlib only on the nonzero branch.
@[local simp] private def realQuotient := Expr.binary .div
  (.variable (.local "a") { type? := some .real })
  (.variable (.local "b") { type? := some .real }) { type? := some .real }

private theorem typedQuotient : ExprTyped { locals := [⟨"a", .real⟩, ⟨"b", .real⟩] } realQuotient .real :=
  ⟨.inr rfl, .real, ⟨.inr rfl, List.mem_cons_self⟩,
    .real, ⟨.inr rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩

example (a b : Real) :
    (denoteExpr realQuotient .real (by simp) typedQuotient).map (fun run =>
      run { locals := [("a", .real a), ("b", .real b)] }) =
      .ok (if b = 0 then .error .divisionByZero else .ok (a / b)) := by rfl

example :
    let e := Expr.optionNone .int { type? := some (.option .int) }
    let h : ExprTyped {} e (.option .int) := ⟨.inr rfl, rfl⟩
    denoteExpr e (.option .int) (by simp [e]) h = .ok (fun _ => .ok none) := by rfl

-- An option arm shadows the surrounding variable only in that body.
@[local simp] private def someThree := Expr.unary .optionSome (int 3) { type? := some (.option .int) }
@[local simp] private def chooseArm := Expr.pattern_match someThree
    [(.some (.bind param), plusOne), (.wildcard, int 0)] intInfo
private theorem typedArm : ExprTyped { locals := [param] } chooseArm .int := by
  refine ⟨.inr rfl, by simp, .option .int,
    ⟨.inr rfl, .int, ⟨.inr rfl, rfl⟩, rfl⟩, .inl rfl, ?_⟩
  exact ⟨rfl, by simp [Pattern.bindings],
    ⟨.inr rfl, .int, ⟨.inr rfl, by simp [Pattern.bindings, bindLocals, param]⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩,
    trivial, by simp [Pattern.bindings], ⟨.inr rfl, rfl⟩, trivial⟩

example : denoteExpr chooseArm .int (by simp) typedArm = .ok (fun _ => .ok 4) := by rfl

-- The first component binds x. Only a complete match may shadow the outer x.
example (outer : Int) (input : Option Int) :
    let arg := Expr.variable (.local "arg") { type? := some (.option .int) }
    let pair := Expr.binary .pair (int 2) arg { type? := some (.pair .int (.option .int)) }
    let e := Expr.pattern_match pair [(.pair (.bind param) .none, x), (.wildcard, x)] intInfo
    let h : ExprTyped { locals := [param, ⟨"arg", .option .int⟩] } e .int := by
      refine ⟨.inr rfl, by simp, .pair .int (.option .int), ?_, .inl rfl, ?_⟩
      · exact ⟨.inr rfl, .int, ⟨.inr rfl, rfl⟩, .option .int,
          ⟨.inr rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩
      · refine ⟨⟨rfl, trivial⟩, by simp [Pattern.bindings], ⟨.inr rfl, ?_⟩, trivial,
          by simp [Pattern.bindings], ⟨.inr rfl, ?_⟩, trivial⟩ <;>
          simp [Pattern.bindings, bindLocals, param]
    (denoteExpr e .int (by simp [e, pair, arg]) h).map (fun run =>
      run { locals := [("x", .int outer), ("arg", ⟨.option .int, input⟩)] }) =
      .ok (.ok (if input.isNone then 2 else outer)) := by cases input <;> rfl

-- Both patterns match. An error in the first body must not try the second.
example :
    let e := Expr.pattern_match someThree [(.wildcard, bad), (.wildcard, int 7)] intInfo
    let h : ExprTyped {} e .int :=
      ⟨.inr rfl, by simp, .option .int, ⟨.inr rfl, .int, ⟨.inr rfl, rfl⟩, rfl⟩,
        .inl rfl, trivial, by simp [Pattern.bindings],
        by simpa [bindLocals, Pattern.bindings] using typedBad,
        trivial, by simp [Pattern.bindings], ⟨.inr rfl, rfl⟩, trivial⟩
    denoteExpr e .int (by simp [e]) h = .ok (fun _ => .error .divisionByZero) := by rfl

-- The typing rule supplies both the key and the value sort for a map update.
-- Read the new value and an unchanged value through the same typed map.
@[local simp] private def zeroMap := Expr.unary (.mapConst .bool) (int 0)
  { type? := some (.map .bool .int) }
@[local simp] private def updated := Expr.ternary .mapSet zeroMap (boolean true) (int 7)
  { type? := some (.map .bool .int) }
private theorem typedGet (key : Bool) :
    ExprTyped {} (.binary .mapGet updated (boolean key) intInfo) .int := by
  refine ⟨.inr rfl, .map .bool .int, ?_, .bool, ⟨.inr rfl, rfl⟩, rfl⟩
  exact ⟨.inr rfl, .map .bool .int, ⟨.inr rfl, .int, ⟨.inr rfl, rfl⟩, rfl⟩,
    .bool, ⟨.inr rfl, rfl⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩

example (key : Bool) :
    denoteExpr (.binary .mapGet updated (boolean key) intInfo) .int (by simp) (typedGet key) =
      .ok (fun _ => .ok (if key then 7 else 0)) := by cases key <;> rfl

-- Three operands, with the sequence at a different sort from its bounds.
example :
    let xs := Expr.seqLiteral .int [int 2, int 5] { type? := some (.sequence .int) }
    let e := Expr.ternary .seqSubrange xs (int 1) (int 2) { type? := some (.sequence .int) }
    let h : ExprTyped {} e (.sequence .int) :=
      ⟨.inr rfl, .sequence .int,
        ⟨.inr rfl, rfl, ⟨.inr rfl, rfl⟩, ⟨.inr rfl, rfl⟩, trivial⟩,
        .int, ⟨.inr rfl, rfl⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩
    denoteExpr e (.sequence .int) (by simp [e, xs]) h = .ok (fun _ => .ok [5]) := by rfl

-- Selection into a native sequence distinguishes a domain error from
-- an unchecked operator for which the language leaves the result unspecified.
@[local simp] private def atOne (mode : BoundsCheck) := Expr.binary (.seqSelect mode)
    (.seqLiteral .int [int 2] { type? := some (.sequence .int) }) (int 1) intInfo
private theorem typedAtOne (mode : BoundsCheck) : ExprTyped {} (atOne mode) .int :=
  ⟨.inr rfl, .sequence .int, ⟨.inr rfl, rfl, ⟨.inr rfl, rfl⟩, trivial⟩,
    .int, ⟨.inr rfl, rfl⟩, rfl⟩

example : denoteExpr (atOne .checked) .int (by simp) (typedAtOne .checked) =
    .ok (fun _ => .error .indexOutOfBounds) := by rfl
example : denoteExpr (atOne .unchecked) .int (by simp) (typedAtOne .unchecked) =
    .error .unsupportedOperation := by rfl

@[local simp] private def inc : AST.Function :=
  { name := "inc", parameters := [⟨"x", .int, false⟩], result := .int
    specs := [.requires ge none false default], body := some (.expression plusOne) }
@[local simp] private def program : AST.Program := { commands := [.function inc] }
private theorem wf : ProgramWellFormed program := by
  refine ⟨by simp [program, Program.globals], by simp [program], by simp [program], ?_⟩
  intro before cmd after eq
  cases before with
  | nil =>
    have : .function inc = cmd := (List.cons.inj eq).1
    subst cmd
    refine ⟨by simp [inc], ?_, ?_⟩
    · exact ⟨.inr rfl, .int, ⟨.inr rfl, List.mem_cons_self⟩, .int, ⟨.inr rfl, rfl⟩, rfl⟩
    · intro clause mem
      obtain rfl := List.mem_singleton.mp mem
      exact geTyped
  | cons c cs => simp [program] at eq

private theorem checked : Checked program := by
  refine ⟨?_, wf⟩
  simp [ResolvedProgram, ResolvedProgram.command, ResolvedProgram.function,
    ResolvedProgram.source, ResolvedProgram.specs, program, inc]

@[local simp] private def call (n : Int) := Expr.apply (.symbol "inc" fnInfo) (int n) intInfo
private theorem typedCall (n : Int) : ExprTyped { commands := program.commands } (call n) .int :=
  ⟨.inr rfl, .int, ⟨.inr rfl, _, List.mem_cons_self, rfl, rfl, rfl⟩, ⟨.inr rfl, rfl⟩⟩

example : denoteExpr (call 3) .int (by simp) (typedCall 3) (Symbols.ofProgram program checked) =
    .ok (fun _ => .ok 4) := by rfl
example : denoteExpr (call (-1)) .int (by simp) (typedCall (-1)) (Symbols.ofProgram program checked) =
    .ok (fun _ => .error (.functionPrecondition "inc")) := by rfl

-- The open symbol interface also accepts direct queries at an incorrect sort.
example : Symbols.ofProgram program checked "inc" .bool = .error .unsupportedOperation := by rfl

end
end Strata.Boole.TypedExpressionTest
