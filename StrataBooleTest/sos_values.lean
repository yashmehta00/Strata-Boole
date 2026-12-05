/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all StrataBoole.Boole.Values
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.SOS.Semantics
import all StrataBoole.Boole.SOS.Language
meta import all StrataBoole.Boole.Values
meta import all StrataBoole.Boole.State

namespace Strata.Boole.SOS.ValueTest
open Strata.Boole.Semantics

-- Concrete mathematical evaluation uses kernel proofs, not execution of the
-- noncomputable evaluator. Store-only checks remain executable.
example : Expression.unary .neg (Expression.constant (.int 4)) {} = .ok (.int (-4)) := rfl
example : Expression.unary .not (Expression.constant (.bool true)) {} = .ok (.bool false) := rfl
example : Expression.unary .neg (Expression.constant (.bool true)) {} = .error .wrongType := rfl
example : Expression.binaryValue .add (.int 4) (.int 5) = .ok (.int 9) := rfl
example : Expression.binaryValue .lt (.int 4) (.int 5) = .ok (.bool true) := rfl
example : Expression.binaryValue .add (.int 4) (.bool true) = .error .wrongType := rfl

-- The source annotation still constrains operations on otherwise compatible values.
example : Expression.typedBinary .int .add
    (Expression.constant (.nat 4)) (Expression.constant (.nat 5)) {} = .error .wrongType := rfl

-- Arithmetic, ordering, and equality all require the same bitvector width.
example : Expression.binaryValue .add (.bitvec 8 4) (.bitvec 8 5) = .ok (.bitvec 8 9) := rfl
example : Expression.binaryValue .lt (.bitvec 8 4) (.bitvec 16 5) = .error .wrongType := rfl
example : Expression.binaryValue .eq (.bitvec 8 4) (.bitvec 16 4) = .error .wrongType := rfl
example : Expression.binaryValue .ne (.bitvec 8 4) (.bitvec 8 5) = .ok (.bool true) := rfl

private def entry : State := { locals := [("x", .int 4)] }
private def after : State := (entry.declare "temporary" (.bool true)).update (.local "x") (.int 5)
private def nested : State := (after.declare "inner" (.int 8)).update (.local "x") (.int 6)
#guard (after.leaveScope entry.names).bindings == [⟨"x", .int⟩]
#guard (after.leaveScope entry.names).lookup (.local "temporary") |>.isNone
#guard (nested.leaveScope []).names == []
#guard after.bindings == [⟨"x", .int⟩, ⟨"temporary", .bool⟩]
#guard after.names.reverse[0]? == some "temporary"
#guard after.names.reverse[1]? == some "x"
#guard after.names.reverse[2]? == none
#guard (after.leaveScope entry.names).names.reverse[0]? == some "x"

example : (after.leaveScope entry.names).lookup (.local "x") = some (.int 5) := rfl
example : ((nested.leaveScope after.names).leaveScope entry.names).lookup (.local "x") = some (.int 6) := rfl
example : entry.WF [⟨"x", .int⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, entry, Value.int]
example : ¬ entry.WF [⟨"x", .bool⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, entry, Value.int]
example : (State.mk [] [("x", .nat 4)] []).WF [⟨"x", .nat⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, Value.nat]

private theorem binaryMeaning {expr : Boole.Expr} {names : StrataDDM.GlobalContext}
    {op : BinaryOp} {sort : ValueType} {left right : Boole.Expr}
    (decoded : readExpr names expr = .ok (.binary op sort left right)) :
    expressionMeaning expr names =
      Expression.typedBinary sort op (expressionMeaning left names) (expressionMeaning right names) := by
  rw [expressionMeaning.eq_def]
  split <;> simp_all

private theorem conditionalMeaning {expr : Boole.Expr} {names : StrataDDM.GlobalContext}
    {sort : ValueType} {guard yes no : Boole.Expr}
    (decoded : readExpr names expr = .ok (.conditional sort guard yes no)) :
    expressionMeaning expr names =
      Expression.typedConditional sort (expressionMeaning guard names)
        (expressionMeaning yes names) (expressionMeaning no names) := by
  rw [expressionMeaning.eq_def]
  split <;> simp_all

-- Leaf expressions can be unfolded directly once their outer constructors are known.
local macro "eval_leaf" : tactic => `(tactic|
  (unfold expressionMeaning
   simp only [readExpr, readExprWith, Except.map, Prod.snd] <;> rfl))

-- EvalExpr is the graph of the shared mathematical evaluator.
example : EvalExpr { locals := [("x", .nat 4)] } (.bvar default 0) (.nat 4) := by
  unfold EvalExpr
  eval_leaf
example : EvalExpr after (.bvar default 1) (.int 5) := by
  unfold EvalExpr
  eval_leaf
example : EvalExpr after (.bvar default 0) (.bool true) := by
  unfold EvalExpr
  eval_leaf
example (value : Value) : EvalExpr { locals := [("x", value)] } (.bvar default 0) value := by
  unfold EvalExpr
  eval_leaf
example : expressionMeaning (.bvar default 7) {} entry = .error (.unknownBoundVariable 7) := by
  eval_leaf

private def number (n : Nat) : Boole.Expr := .natToInt default ⟨default, n⟩
private def addition : Boole.Expr := .add_expr default (.int default) (number 4) (number 5)

example : ExprTyped [] addition .int := by
  apply ExprTyped.binary (op := .add) (sort := .int) (a := number 4) (b := number 5)
  · simp [addition, readExpr, readExprWith, readSort, sourceSort, Except.map]
  · rfl
  · exact .int (n := 4) rfl
  · exact .int (n := 5) rfl

-- Both real addition spellings expose the same operation and child expressions.
example (left right : Boole.Expr) :
    readExpr {} (.add_expr default (.real default) left right) =
      readExpr {} (.binaryArithBasicReal default (.real_add default) left right) := by
  simp [readExpr, readExprWith, readSort, sourceSort, Except.map]

private theorem additionMeaning :
    expressionMeaning addition {} =
      Expression.typedBinary .int .add (expressionMeaning (number 4) {}) (expressionMeaning (number 5) {}) :=
  binaryMeaning (by simp [addition, readExpr, readExprWith, readSort, sourceSort, Except.map])

example : EvalExpr {} addition (.int 9) := by
  unfold EvalExpr
  rw [additionMeaning]
  simp only [number]
  eval_leaf

example : EvalExpr {} (.if default (.int default) (.btrue default) (number 4) (.bvar default 7)) (.int 4) := by
  unfold EvalExpr
  rw [conditionalMeaning (sort := .int) (guard := .btrue default) (yes := number 4)
    (no := .bvar default 7) (by simp [readExpr, readExprWith, readSort, sourceSort, Except.map])]
  simp only [number]
  eval_leaf

-- Hoare uses the same native operations; the two consumers agree on arithmetic.
example : Expression.binary .add (Expression.constant (.int 4)) (Expression.constant (.int 5)) {} =
    expressionMeaning addition {} {} := by
  rw [additionMeaning]
  simp only [number]
  eval_leaf

-- Sharing State must not let SOS's local updates or scope exit erase other data.
private def withHistory : State :=
  { entry with globals := [("g", .int 8)], snapshots := [("g", .int 2)] }
example : ((withHistory.declare "temp" (.bool true)).update (.local "x") (.int 5)).globals =
    withHistory.globals := rfl
example : ((withHistory.declare "temp" (.bool true)).leaveScope withHistory.names).snapshots =
    withHistory.snapshots := rfl
example : Expression.old (Expression.read (.global "g")) withHistory = .ok (.int 2) := rfl
example : Expression.read (.global "g") withHistory = .ok (.int 8) := rfl

-- General mathematical real comparisons remain available to both consumers.
example (x : _root_.Real) :
    Expression.binaryValue .eq (.real x) (.real x) = .ok (.bool true) := by
  simp [Expression.binaryValue, Expression.equalityValue, pure, Except.pure]

example : Expression.binaryValue .div (.nat 4) (.nat 0) = .error .divisionByZero := rfl

-- Division is partial, with a total explicit-result interface.
example (a : _root_.Real) : Expression.safeDivideReal a 0 = none := by
  simp [Expression.safeDivideReal]
example (a b : _root_.Real) (h : b ≠ 0) :
    Expression.safeDivideReal a b = some (a / b) := by
  simp [Expression.safeDivideReal, h]

private def zeroState : State := { locals := [("a", .real 4), ("b", .real 0)] }
private def badDivision : Boole.Expr :=
  .div_expr default (.real default) (.bvar default 1) (.bvar default 0)
-- Real division is well typed even when its execution encounters a zero divisor.
example : ExprTyped [⟨"a", .real⟩, ⟨"b", .real⟩] badDivision .real := by
  apply ExprTyped.binary (op := .div) (sort := .real) (a := .bvar default 1) (b := .bvar default 0)
  · simp [badDivision, readExpr, readExprWith, readSort, sourceSort, Except.map]
  · rfl
  · apply ExprTyped.variable (index := 1) (binding := ⟨"a", .real⟩) <;> rfl
  · apply ExprTyped.variable (index := 0) (binding := ⟨"b", .real⟩) <;> rfl

example : EvalExpr {} (.fracLit default ⟨default, 3⟩ ⟨default, 2⟩)
    (.real ((mkRat 3 2 : Rat) : _root_.Real)) := by
  unfold EvalExpr
  eval_leaf

example : EvalExprError {} (.fracLit default ⟨default, 3⟩ ⟨default, 0⟩) .divisionByZero := by
  unfold EvalExprError
  eval_leaf

private def badAssign : Statement :=
  .assign (.local "a") badDivision

private theorem divisionError : EvalExprError zeroState badDivision .divisionByZero := by
  unfold EvalExprError
  rw [binaryMeaning (op := .div) (sort := .real) (left := .bvar default 1) (right := .bvar default 0)
    (by simp [badDivision, readExpr, readExprWith, readSort, sourceSort, Except.map])]
  unfold expressionMeaning
  simp [readExpr, readExprWith, Except.map, zeroState, readLocal,
    Expression.typedBinary, Expression.evalBinary, Expression.binaryValue, Expression.safeDivideReal,
    Expression.read, State.lookup, State.names, Store.lookup, Value.real,
    bind, Except.bind]
  rfl

private theorem badAssignStep :
    Step ⟨.statement badAssign, zeroState⟩ [] ⟨.error .divisionByZero, zeroState⟩ :=
  Step.assign (previous := .real 4) ⟨rfl, .inr ⟨_, divisionError, rfl⟩⟩

example : Step ⟨.seq (.statement badAssign) [], zeroState⟩ [] ⟨.error .divisionByZero, zeroState⟩ :=
  .seqStep badAssignStep
example : ¬ RuntimeSafe ⟨.statement badAssign, zeroState⟩ := by
  intro safe
  exact safe [] .divisionByZero zeroState (.tail .refl badAssignStep) trivial

-- Conditional evaluation never evaluates an unselected erroneous arm.
example : EvalExpr zeroState
    (.if default (.int default) (.btrue default) (number 7) badDivision) (.int 7) := by
  unfold EvalExpr
  rw [conditionalMeaning (sort := .int) (guard := .btrue default) (yes := number 7)
    (no := badDivision) (by simp [readExpr, readExprWith, readSort, sourceSort, Except.map])]
  simp only [number]
  eval_leaf

private def passed : Condition := ⟨entry, .btrue default, none⟩
example : Step ⟨.statement (.assert passed.expression passed.label), entry⟩
    [.assert passed] ⟨.terminal, entry⟩ := by
  refine Step.assert (.inl ⟨rfl, .inl ⟨?_, rfl⟩⟩)
  unfold EvalExpr passed
  eval_leaf

private def failed : Condition := ⟨after, .bfalse default, some "check"⟩

private def failStmt : Statement :=
  .assert failed.expression failed.label

private def laterAssignment : Statement :=
  .assign (.local "x") (number 99)

private def nondetIf : Statement :=
  .branch none [laterAssignment] []

example :
    readStatement (.if_statement default ⟨default, none⟩ (.condNondet default)
      (.block default ⟨default, #[.assign default ⟨default, none⟩ (.int default)
        (.lhsIdent default ⟨default, "x"⟩) (number 99)]⟩) (.else0 default)) = nondetIf := by
  simp [readStatement, readBlock, readGuard, nondetIf, laterAssignment]

-- A nondeterministic guard admits both branches, including an absent else.
example : Step ⟨.statement nondetIf, after⟩ [] ⟨.scoped after [laterAssignment], after⟩ :=
  .branch (.inl ⟨trivial, rfl⟩)

example : Step ⟨.statement nondetIf, after⟩ [] ⟨.scoped after [], after⟩ :=
  .branch (.inr (.inl ⟨trivial, rfl⟩))

-- Scope exit drops the temporary local and preserves the assignment to the outer one.
example : Steps ⟨.scope entry.names (.statement laterAssignment), after⟩ []
    ⟨.terminal, { locals := [("x", .int 99)] }⟩ := by
  have assigned : Step ⟨.statement laterAssignment, after⟩ []
      ⟨.terminal, after.update (.local "x") (.int 99)⟩ := by
    refine Step.assign (previous := .int 5) ⟨rfl, .inl ⟨.int 99, ?_, rfl, rfl⟩⟩
    unfold EvalExpr number
    eval_leaf
  exact .tail (.tail .refl (.scopeStep assigned)) .scopeDone

private theorem failStep : Step ⟨.statement failStmt, after⟩ [.assert failed] ⟨.assertion_failure failed.expression failed.label, after⟩ := by
  refine Step.assert (.inl ⟨rfl, .inr ⟨?_, rfl⟩⟩)
  unfold EvalExpr failed
  eval_leaf

example : ¬ Step ⟨.assertion_failure failed.expression failed.label, after⟩ events next := by
  intro step
  cases step

example : Step
    ⟨.scope entry.names (.seq (.scope after.names (.statement failStmt)) [laterAssignment]), after⟩
    [.assert failed] ⟨.assertion_failure failed.expression failed.label, after⟩ :=
  .scopeStep (.seqStep (.scopeStep failStep))

private def failureLoop : Statement :=
  .loop (some (.btrue default)) [failStmt, laterAssignment]

private theorem enterFailureLoop : Step ⟨.statement failureLoop, after⟩ []
    ⟨.seq (.scope after.names (.statements [failStmt, laterAssignment])) [failureLoop], after⟩ := by
  refine Step.loop (.inl ⟨?_, rfl⟩)
  change EvalExpr after (.btrue default) (.bool true)
  unfold EvalExpr
  eval_leaf

example : Steps ⟨.statement failureLoop, after⟩ [.assert failed] ⟨.assertion_failure failed.expression failed.label, after⟩ := by
  have start := Steps.tail .refl enterFailureLoop
  have statement := start.tail (.seqStep (.scopeStep .cons))
  exact statement.tail (.seqStep (.scopeStep (.seqStep failStep)))

example : failed.state.lookup (.local "temporary") = some (.bool true) := rfl
example : failed.label = some "check" := rfl

-- A false assumption keeps its observation but makes the later assertion infeasible.
example : AssertionsValid [.assume failed, .assert failed] := by
  intro holds
  exact ⟨holds, trivial⟩

example : ¬ AssumptionsHold [.assume failed, .assert failed] := by
  intro assumptions
  have evaluation := assumptions.1
  unfold Condition.Holds EvalExpr failed at evaluation
  unfold expressionMeaning at evaluation
  simp [readExpr, readExprWith, Except.map, Expression.constant, Value.bool] at evaluation

private def badCheck : Boole.Expr :=
  .equal default (.real default) badDivision (.bvar default 0)

example : Step ⟨.statement (.assert badCheck none), zeroState⟩
    [] ⟨.error .divisionByZero, zeroState⟩ := by
  refine Step.assert (.inr ⟨.divisionByZero, ?_, rfl, rfl⟩)
  have err := divisionError
  unfold EvalExprError at err ⊢
  rw [binaryMeaning (op := .eq) (sort := .real) (left := badDivision) (right := .bvar default 0)
    (by simp [badCheck, readExpr, readExprWith, readSort, sourceSort, Except.map])]
  unfold Expression.typedBinary Expression.evalBinary
  rw [err]
  rfl

end Strata.Boole.SOS.ValueTest
