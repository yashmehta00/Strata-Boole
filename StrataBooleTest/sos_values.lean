/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean.HashCommands
import StrataBoole.Boole.Hoare.Reflect
meta import StrataBoole.Grammar
meta import StrataBoole.Boole.Hoare.Reflect
import all StrataBoole.Boole.Values
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.AST.ASTAdapter
import all StrataBoole.Boole.AST.BooleAST
import all StrataBoole.Boole.SOS.Semantics
import all StrataBoole.Boole.SOS.Language
import all StrataBoole.Boole.Typing
meta import all StrataBoole.Boole.Values
meta import all StrataBoole.Boole.State

namespace Strata.Boole.SOS.ValueTest
open Strata.Boole.Semantics
open Strata.Boole.Typing
open Strata.Boole.AST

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

example : (after.leaveScope entry.names).lookup (.local "x") = some (.int 5) := rfl
example : ((nested.leaveScope after.names).leaveScope entry.names).lookup (.local "x") = some (.int 6) := rfl
example : entry.WF [⟨"x", .int⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, entry, Value.int]
example : ¬ entry.WF [⟨"x", .bool⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, entry, Value.int]
example : (State.mk [] [("x", .nat 4)] []).WF [⟨"x", .nat⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, Value.nat]

-- EvalExpr is the graph of the shared mathematical evaluator.
example : EvalExpr { locals := [("x", .nat 4)] } (.variable (.local "x")) (.nat 4) := rfl
example : EvalExpr after (.variable (.local "x")) (.int 5) := rfl
example : EvalExpr after (.variable (.local "temporary")) (.bool true) := rfl
example (value : Value) : EvalExpr { locals := [("x", value)] } (.variable (.local "x")) value := rfl

private def number (n : Nat) : AST.Expr := .literal (.int n)
private def sourceNumber (n : Nat) : Boole.Expr := .natToInt default ⟨default, n⟩
private def addition : AST.Expr := .binary .add .int (number 4) (number 5)

example : ExprTyped [] [] addition .int := ⟨rfl, rfl, rfl⟩
example : EvalExpr {} addition (.int 9) := rfl

-- Function arguments use the surrounding expression's variable scope.
example : ExprTyped [⟨"x", .int⟩] []
    (.apply (.symbol "f") (.variable (.local "x"))) .bool
    [.function { name := "f", parameters := [⟨"arg", .builtin .int, false⟩], result := .builtin .bool }] := by
  exact ⟨.int, by simp [ExprTyped], by simp [ExprTyped]⟩

-- The global is visible normally, but a precondition cannot read its snapshot.
example : ExprTyped [] [⟨"g", .int⟩] (.variable (.global "g")) .int [] ["g"] := by
  simp [ExprTyped]
example : ¬ ExprTyped [] [⟨"g", .int⟩] (.old .int (.variable (.global "g"))) .int [] ["g"] := by
  simp [ExprTyped, globalsUnderOld]

-- Both real addition spellings build the same recursive expression.
example (left right : Boole.Expr) :
    readExpr {} (.add_expr default (.real default) left right) =
      readExpr {} (.binaryArithBasicReal default (.real_add default) left right) := rfl

-- The lexical context resolves every index before evaluation.
example :
    readExpr { locals := ["inner", "outer"] }
      (.add_expr default (.int default) (.bvar default 1) (.bvar default 0)) =
    .ok (.binary .add .int (.variable (.local "outer")) (.variable (.local "inner"))) := rfl

example : (readExpr { locals := ["x"] } (.bvar default 7)).isOk = false := by
  cbv

-- Hoare uses the same native operations.
example : Expression.binary .add (Expression.constant (.int 4)) (Expression.constant (.int 5)) {} =
    expressionMeaning addition {} := rfl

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
private def badDivision : AST.Expr :=
  .binary .div .real (.variable (.local "a")) (.variable (.local "b"))

-- Real division is well typed even when its execution encounters a zero divisor.
example : ExprTyped [⟨"a", .real⟩, ⟨"b", .real⟩] [] badDivision .real := by
  simp [ExprTyped, badDivision, binaryResult]

example : readExpr {} (.fracLit default ⟨default, 3⟩ ⟨default, 2⟩) =
    .ok (.literal (.real (mkRat 3 2))) := by
  rw [readExpr.eq_def]
  rfl

example : readExpr {} (.fracLit default ⟨default, 3⟩ ⟨default, 0⟩) =
    .error ⟨default, "fracLit: denominator must be non-zero"⟩ := by
  rw [readExpr.eq_def]
  rfl

private def badAssign : Statement :=
  .assign (.local "a") badDivision

private theorem divisionError : EvalExprError zeroState badDivision .divisionByZero := by
  simp [EvalExprError, expressionMeaningWith, badDivision, Expression.read, zeroState,
    Expression.typedBinary, Expression.evalBinary, Expression.binaryValue, Expression.safeDivideReal,
    State.lookup, Store.lookup, Value.real, bind, Except.bind]
  rfl

private theorem badAssignStep :
    Step ⟨.statement badAssign, zeroState⟩ [] ⟨.error .divisionByZero, zeroState⟩ :=
  Step.assign ⟨rfl, .inr ⟨_, divisionError, rfl⟩⟩

example : Step ⟨.seq (.statement badAssign) [], zeroState⟩ [] ⟨.error .divisionByZero, zeroState⟩ :=
  .seqStep badAssignStep
example : ¬ RuntimeSafe ⟨.statement badAssign, zeroState⟩ := by
  intro safe
  exact safe [] .divisionByZero zeroState (.tail .refl badAssignStep) trivial

-- Conditional evaluation never evaluates an unselected erroneous arm.
example : EvalExpr zeroState
    (.conditional .int (.literal (.bool true)) (number 7) badDivision) (.int 7) := rfl

private def passed : Condition := ⟨entry, .literal (.bool true), none⟩
example : Step ⟨.statement (.assert passed.expression passed.label), entry⟩
    [.assert passed] ⟨.terminal, entry⟩ :=
  Step.assert (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)

private def failed : Condition := ⟨after, .literal (.bool false), some "check"⟩

private def failStmt : Statement :=
  .assert failed.expression failed.label

private def laterAssignment : Statement :=
  .assign (.local "x") (number 99)

private def nondetIf : Statement :=
  .branch none [laterAssignment] []

example :
    readStatement { locals := ["x"] } (.if_statement default ⟨default, none⟩ (.condNondet default)
      (.block default ⟨default, #[.assign default ⟨default, none⟩ (.int default)
        (.lhsIdent default ⟨default, "x"⟩) (sourceNumber 99)]⟩) (.else0 default)) = .ok nondetIf := by
  simp [readStatement, readBlock, readStatements, readSource, readGuard, readTarget,
    readExpr, bind, Except.bind, pure, Except.pure,
    nondetIf, laterAssignment, number, sourceNumber]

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
    refine Step.assign ⟨rfl, .inl ⟨.int 99, ?_, rfl⟩⟩
    rfl
  exact .tail (.tail .refl (.scopeStep assigned)) .scopeDone

private theorem failStep : Step ⟨.statement failStmt, after⟩ [.assert failed] ⟨.assertion_failure failed.expression failed.label, after⟩ := by
  refine Step.assert (.inl ⟨rfl, .inr ⟨?_, rfl⟩⟩)
  rfl

example : ¬ Step ⟨.assertion_failure failed.expression failed.label, after⟩ events next := by
  intro step
  cases step

example : Step
    ⟨.scope entry.names (.seq (.scope after.names (.statement failStmt)) [laterAssignment]), after⟩
    [.assert failed] ⟨.assertion_failure failed.expression failed.label, after⟩ :=
  .scopeStep (.seqStep (.scopeStep failStep))

private def failureLoop : Statement :=
  .loop (some (.literal (.bool true))) [failStmt, laterAssignment]

private theorem enterFailureLoop : Step ⟨.statement failureLoop, after⟩ []
    ⟨.seq (.scope after.names (.statements [failStmt, laterAssignment])) [failureLoop], after⟩ := by
  refine Step.loop (.inl ⟨?_, rfl⟩)
  rfl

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
  simp [expressionMeaningWith, Literal.toValue, Expression.constant, Value.bool] at evaluation

private def badCheck : AST.Expr :=
  .binary .eq .real badDivision (.variable (.local "b"))

example : Step ⟨.statement (.assert badCheck none), zeroState⟩
    [] ⟨.error .divisionByZero, zeroState⟩ := by
  refine Step.assert (.inr ⟨.divisionByZero, ?_, rfl, rfl⟩)
  have err := divisionError
  unfold EvalExprError at err ⊢
  change Expression.typedBinary .real .eq (expressionMeaningWith (fun _ => none) badDivision [])
    (Expression.read (.local "b")) zeroState = _
  unfold Expression.typedBinary Expression.evalBinary
  rw [err]
  rfl

-- A parsed program keeps declarations and annotations the SOS does not execute.
private def frontend :=
#strata
program Boole;
var g : int;

procedure driver(x : int) returns (r : int)
decreases x
spec
{
  modifies g;
  requires x >= 0;
  ensures g == old(g) + r;
}
{
  var a : int, b : int;
  var y : int := x;
  while (y > 0)
  decreases y
  invariant [nonneg]: y >= 0
  {
    var z : int := y;
    y := z - 1;
  }
  r := y;
  g := g + r;
  call r := driver(y);
};
#end

private def parsed : Boole.Hoare.Source := boole% frontend

private def retained : Except AdapterError Boole.AST.Program → Bool
  | .ok ⟨[.global ⟨"g", .int⟩ _, .procedure proc], _⟩ =>
    match proc.specs, proc.decreases, proc.body with
    | [.modifies ["g"] _, .requires _ _ _ _,
        .ensures (.binary .eq _ (.variable (.global "g") _)
          (.binary .add _ (.old _ (.variable (.global "g") _) _) (.variable (.local "r") _) _) _) _ _ _],
        some (.variable (.local "x") _),
        some [.declare ⟨"a", .int⟩ _, .declare ⟨"b", .int⟩ _,
          .initialize ⟨"y", .int⟩ (.variable (.local "x") _) _,
          .loop _ [.initialize ⟨"z", .int⟩ (.variable (.local "y") _) _,
            .assign (.local "y") (.binary .sub _ (.variable (.local "z") _) _ _) _]
            ⟨[⟨some "nonneg", _, _⟩], some (.variable (.local "y") _)⟩ _,
          .assign (.local "r") (.variable (.local "y") _) _,
          .assign (.global "g") _ _, .call "driver" [(.variable (.local "y") _)] [.local "r"] _] => true
    | _, _, _ => false
  | _ => false

example : retained (readProgram parsed.ast parsed.names) = true := by
  native_decide

private def topLevelSource :=
#strata
program Boole;
type Element;
type Number := int;
datatype Box (T : Type) { MkBox(value : T) };
const first : int;
inline const second : int := 2;
function identity<T>(x : T) : T { x }
function plusOne(x : int) : int { x + 1 }
function unspecified(x : int) : int;
function chosen(x : int) : int :=
  ε z : int :: z == x;
rec function countdown(x : int) : int
decreases x
{ countdown(x) };
axiom [positive] (x : int): plusOne(x) > x;
lemma [trivial]: true;
distinct [pairwise]: [first, second];
{ assert true; };
#end

private def parsedTopLevel : Boole.Hoare.Source := boole% topLevelSource

private def topLevelPreserved : Except AdapterError Boole.AST.Program → Bool
  | .ok ⟨[
      .typeDeclaration "Element" [] _,
      .typeAlias "Number" [] [] (.builtin .int) _,
      .datatypes [⟨"Box", ["T"], [⟨"MkBox", [⟨"value", .parameter "T", false⟩]⟩]⟩] _,
      .constant "first" (.builtin .int) none false _,
      .constant "second" (.builtin .int) (some (.literal (.int 2) _)) true _,
      .function identity, .function plusOne, .function unspecified, .function chosen,
      .recursiveFunctions [countdown] _, .axiom axiomDecl, .lemma lemmaDecl,
      .distinct [.symbol "first" _, .symbol "second" _] (some "pairwise") _,
      .block [.assert (.literal (.bool true) _) none _] _], _⟩ =>
    match identity.name, identity.typeParams, identity.result, identity.parameters, identity.body,
        plusOne.name, plusOne.body, unspecified.name, unspecified.body, chosen.name, chosen.body,
        countdown.name, countdown.decreases, countdown.body,
        axiomDecl.label, axiomDecl.condition, lemmaDecl.label, lemmaDecl.condition with
    | "identity", ["T"], .parameter "T", [⟨"x", .parameter "T", false⟩],
        some (.expression (.variable (.local "x") _)),
        "plusOne", some (.expression (.binary .add .int (.variable (.local "x") _) (.literal (.int 1) _) _)),
        "unspecified", none, "chosen", some (.choice ⟨"z", .builtin .int, false⟩
          (.binary .eq .int (.variable (.local "z") _) (.variable (.local "x") _) _)),
        "countdown", some (.variable (.local "x") _),
        some (.expression (.apply (.symbol "countdown" _) (.variable (.local "x") _) _)),
        some "positive", .binary .gt .int
          (.apply (.symbol "plusOne" _) (.variable (.local "x") _) _) (.variable (.local "x") _) _,
        some "trivial", .literal (.bool true) _ => true
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

example : topLevelPreserved (readProgram parsedTopLevel.ast parsedTopLevel.names) = true := by
  native_decide

private def addFunction : AST.Function :=
  { name := "add"
    parameters := [⟨"x", .builtin .int, false⟩, ⟨"y", .builtin .int, false⟩]
    result := .builtin .int
    body := some (.expression (.binary .add .int (.variable (.local "x")) (.variable (.local "y")))) }

private def addCall : AST.Expr :=
  .apply (.apply (.symbol "add") (.variable (.local "result"))) (.literal (.int 2))

private def callCaller : State :=
  { locals := [("result", .int 3)], globals := [("g", .int 11)], snapshots := [("g", .int 10)] }

private def callBody : List Statement :=
  [.assign (.global "g") (.variable (.local "in")),
   .assign (.local "out") (.variable (.local "in"))]

private def callPost : AST.Expr :=
  .binary .eq .int (.old .int (.variable (.global "g"))) (.literal (.int 11))

private def callee : AST.Procedure :=
  { name := "write"
    inputs := [⟨"in", .int⟩]
    outputs := [⟨"out", .int⟩]
    body := some callBody
    specs := [.modifies ["g"] default, .ensures callPost (some "entry snapshot") false default] }

private noncomputable def calls : ExecutionContext :=
  .ofProgram { commands := [.function addFunction, .procedure callee] }

example : EvalExpr callCaller addCall (.int 5) calls.functions := rfl

private def writeCall : Statement := .call "write" [addCall] [.local "result"]

private def finishWrite : Option String → State → Except RuntimeError (Option String × State) :=
  returnFromCall "write" callCaller [("out", .local "result")]

private def writeEntry : State :=
  { globals := [("g", .int 11)], locals := [("in", .int 5), ("out", .int 3)],
    snapshots := [("g", .int 11)] }

private def writePost : Statement := .assert callPost (some "entry snapshot")

private theorem enterWrite :
    Step ⟨.statement writeCall, callCaller⟩ []
      ⟨.scopeWith finishWrite (.statements [.block callBody "write", writePost]), writeEntry⟩ calls :=
  .call rfl

private def writeGlobal : State := writeEntry.update (.global "g") (.int 5)
private def writeFinal : State := writeGlobal.update (.local "out") (.int 5)

private theorem writeStep :
    Step ⟨.statement (.assign (.global "g") (.variable (.local "in"))), writeEntry⟩ []
      ⟨.terminal, writeGlobal⟩ calls :=
  .assign ⟨rfl, .inl ⟨.int 5, rfl, rfl⟩⟩

private theorem outputStep :
    Step ⟨.statement (.assign (.local "out") (.variable (.local "in"))), writeGlobal⟩ []
      ⟨.terminal, writeFinal⟩ calls :=
  .assign ⟨rfl, .inl ⟨.int 5, rfl, rfl⟩⟩

private def writeAfter : State := (callCaller.update (.global "g") (.int 5)).update (.local "result") (.int 5)

-- A global destination receives an explicit output after the callee's globals are carried forward.
example : returnFromCall "write" { callCaller with globals := callCaller.globals ++ [("h", .int 0)] }
    [("out", .global "h")] none { writeFinal with globals := writeFinal.globals ++ [("h", .int 0)] } =
    .ok (none, { callCaller with globals := [("g", .int 5), ("h", .int 5)] }) := rfl

private theorem postStep :
    Step ⟨.statement writePost, writeFinal⟩
      [.assert ⟨writeFinal, callPost, some "entry snapshot"⟩] ⟨.terminal, writeFinal⟩ calls :=
  .assert (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)

-- The whole call runs its body and checks its postcondition in the callee state.
example : Steps ⟨.statement writeCall, callCaller⟩
    [.assert ⟨writeFinal, callPost, some "entry snapshot"⟩] ⟨.terminal, writeAfter⟩ calls := by
  have run := Steps.tail .refl enterWrite
  have run := run.tail (.scopeStep .cons)
  have run := run.tail (.scopeStep (.seqStep .block))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep .cons)))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep (.seqStep writeStep))))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep .seqDone)))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep .cons)))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep (.seqStep outputStep))))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep .seqDone)))
  have run := run.tail (.scopeStep (.seqStep (.scopeStep .nil)))
  have run := run.tail (.scopeStep (.seqStep .scopeDone))
  have run := run.tail (.scopeStep .seqDone)
  have run := run.tail (.scopeStep .cons)
  have run := run.tail (.scopeStep (.seqStep postStep))
  have run := run.tail (.scopeStep .seqDone)
  have run := run.tail (.scopeStep .nil)
  exact run.tail .scopeDone

example : EvalExpr writeAfter (.old .int (.variable (.global "g"))) (.int 10) calls.functions := rfl

-- A failure propagates through the callee scope and the caller's pending sequence.
private def calleeFailure : AST.Expr := .literal (.bool false)

private theorem calleeFails : Step
    ⟨.scopeWith finishWrite (.statement (.assert calleeFailure (some "callee failure"))), writeEntry⟩
    [.assert ⟨writeEntry, calleeFailure, some "callee failure"⟩]
    ⟨.assertion_failure calleeFailure (some "callee failure"), writeEntry⟩ calls :=
  Step.scopeStep (next := .assertion_failure calleeFailure (some "callee failure"))
    (.assert (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩))

example : Step
    ⟨.seq (.scopeWith finishWrite (.statement (.assert calleeFailure (some "callee failure"))))
      [laterAssignment], writeEntry⟩
    [.assert ⟨writeEntry, calleeFailure, some "callee failure"⟩]
    ⟨.assertion_failure calleeFailure (some "callee failure"), writeEntry⟩ calls :=
  .seqStep calleeFails

example : Step ⟨.statement (.call "missing" [] []), callCaller⟩ []
    ⟨.error (.invalidCall "missing"), callCaller⟩ calls :=
  .call rfl

-- Argument errors occur in the caller before entering the callee scope.
example : Step ⟨.statement (.call "write"
    [.unary .natToInt .nat (.binary .div .nat (.literal (.nat 1)) (.literal (.nat 0)))]
    [.local "result"]), callCaller⟩ [] ⟨.error .divisionByZero, callCaller⟩ calls :=
  .call rfl

-- Havoc can choose any integer while preserving the other store entries.
example (value : Int) : Step ⟨.statement (.havoc (.local "x")), withHistory⟩ []
    ⟨.terminal, { withHistory with locals := [("x", .int value)] }⟩ :=
  .havoc (previous := .int 4) rfl value

-- An exit skips both pending lists, drops the block's local, and resumes outside.
example :
    let start : Configuration := ⟨.seq (.statement (.block
      [.initialize ⟨"temp", .int⟩ (number 8),
       .block [.exit "outer", .assert (.literal (.bool false)) none] "inner",
       laterAssignment] "outer")) [.assign (.local "x") (number 13)], entry⟩
    Steps start [] ⟨.terminal, entry.update (.local "x") (.int 13)⟩ := by
  intro start
  have init : Step ⟨.statement (.initialize ⟨"temp", .int⟩ (number 8)), entry⟩ []
      ⟨.terminal, entry.declare "temp" (.int 8)⟩ :=
    .initialize (.inl ⟨.int 8, rfl, rfl⟩)
  have assign : Step ⟨.statement (.assign (.local "x") (number 13)), entry⟩ []
      ⟨.terminal, entry.update (.local "x") (.int 13)⟩ :=
    .assign ⟨rfl, .inl ⟨.int 13, rfl, rfl⟩⟩
  have run := Steps.refl (config := start) (context := {})
  have run := run.tail (.seqStep .block)
  have run := run.tail (.seqStep (.scopeStep .cons))
  have run := run.tail (.seqStep (.scopeStep (.seqStep init)))
  have run := run.tail (.seqStep (.scopeStep .seqDone))
  have run := run.tail (.seqStep (.scopeStep .cons))
  have run := run.tail (.seqStep (.scopeStep (.seqStep .block)))
  have run := run.tail (.seqStep (.scopeStep (.seqStep (.scopeStep .cons))))
  have run := run.tail (.seqStep (.scopeStep (.seqStep (.scopeStep (.seqStep .exit)))))
  have run := run.tail (.seqStep (.scopeStep (.seqStep (.scopeStep .seqDone))))
  have run := run.tail (.seqStep (.scopeStep (.seqStep .scopeDone)))
  have run := run.tail (.seqStep (.scopeStep .seqDone))
  have run := run.tail (.seqStep .scopeDone)
  have run := run.tail .seqDone
  have run := run.tail .cons
  have run := run.tail (.seqStep assign)
  exact (run.tail .seqDone).tail .nil

-- Procedure entry also handles transfers to the implicit procedure label.
example : Steps (entryConfig [.exit "proc", laterAssignment] entry (some "proc")) [] ⟨.terminal, entry⟩ :=
  .tail (.tail (.tail (.tail .refl (.scopeStep .cons)) (.scopeStep (.seqStep .exit)))
    (.scopeStep .seqDone)) .scopeDone

private def oneGlobal : AST.Program := ⟨[.global ⟨"g", .int⟩ default], default⟩

-- A declaration extends the scope for the following assignment.
example : BlockTyped oneGlobal []
    [.declare ⟨"x", .int⟩, .assign (.local "x") (.literal (.int 1))] := by
  simp [BlockTyped, StatementTyped, localsAfter, ExprTyped, literalSort, Writable, freshName, writeAllowed, oneGlobal, Program.globals]

example : StatementTyped oneGlobal [] (.branch none [] []) := by
  simp [StatementTyped, BlockTyped]

example : ¬ StatementTyped oneGlobal [] (.loop none [] { decreases := some (.literal (.bool true)) }) := by
  simp [StatementTyped, ExprTyped, literalSort]

example : StatementTyped oneGlobal [⟨"x", .int⟩] (.havoc (.local "x")) := by
  simp [StatementTyped, Writable, writeAllowed]

example : ¬ StatementTyped oneGlobal callee.inputs (.havoc (.local "in")) (some callee) := by
  simp [StatementTyped, Writable, writeAllowed, callee]

example : StatementTyped oneGlobal [] (.block [.exit "done"] "done") := by
  simp [StatementTyped, BlockTyped]

example : ¬ StatementTyped oneGlobal [] (.block [.exit "other"] "done") := by
  simp [StatementTyped, BlockTyped]

example : ¬ StatementTyped oneGlobal [] (.block [.block [] "done"] "done") := by
  simp [StatementTyped, BlockTyped]

example : CommandTyped oneGlobal [] (.procedure {
    name := "finish", inputs := [], outputs := [⟨"x", .int⟩]
    body := some [.havoc (.local "x"), .exit "finish"] }) := by
  refine ⟨rfl, rfl, by simp [oneGlobal, Program.globals], by simp, by simp, ?_⟩
  refine ⟨_, rfl, ?_⟩
  simp [BlockTyped, StatementTyped, Writable, writeAllowed]

private def baseConstant : AST.Command := .constant "base" (.builtin .int) (some (number 1)) false {}
private def aliasConstant : AST.Command := .constant "alias" (.builtin .int) (some (.symbol "base")) false {}

example : CommandTyped { commands := [baseConstant, aliasConstant] } [baseConstant] aliasConstant := by
  simp [CommandTyped, ExprTyped, baseConstant, aliasConstant]
example : ¬ CommandTyped { commands := [aliasConstant, baseConstant] } [] aliasConstant := by
  simp [CommandTyped, ExprTyped, aliasConstant]

-- The procedure's modifies clause and inputs determine which targets can be written.
example : ¬ Writable oneGlobal [] (.global "g") .int := by simp [Writable, writeAllowed]
example : Writable oneGlobal [] (.global "g") .int (some callee) := by
  simp [Writable, writeAllowed, oneGlobal, Program.globals, callee, Procedure.modifiedGlobals]
example : ¬ Writable oneGlobal callee.inputs (.local "in") .int (some callee) := by
  simp [Writable, writeAllowed, callee]

end Strata.Boole.SOS.ValueTest
