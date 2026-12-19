/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all StrataBoole.Boole.FrontendDraft.NameResolution

import StrataDDM.Integration.Lean.HashCommands
import StrataBoole.Boole.Hoare.Reflect
meta import StrataBoole.Grammar
meta import StrataBoole.Boole.Hoare.Reflect
import all StrataBoole.Boole.Values
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.AST.ASTAdapter
import all StrataBoole.Boole.AST.BooleAST
import all StrataBoole.Boole.SOS.Initialization
import all StrataBoole.Boole.SOS.Contracts
import all StrataBoole.Boole.SOS.Execution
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
example : expressionMeaning
    (.binary .add (.literal (.nat 4) { type? := some .int }) (.literal (.nat 5))) {} =
    .error .wrongType := rfl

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
  simp [State.WF, State.bindings, Binding.ofEntry, ValueType.toTypeExpr, entry, Value.int]
example : ¬ entry.WF [⟨"x", .bool⟩] := by
  simp [State.WF, State.bindings, Binding.ofEntry, ValueType.toTypeExpr, entry, Value.int]
example : (State.mk [] [("x", .nat 4)] []).WF [⟨"x", .nat⟩] := by
  simp [State.WF, State.bindings, Binding.ofEntry, ValueType.toTypeExpr, Value.nat]

-- EvalExpr is the graph of the shared mathematical evaluator.
example : EvalExpr { locals := [("x", .nat 4)] } (.variable (.local "x")) (.nat 4) := rfl
example : EvalExpr after (.variable (.local "x")) (.int 5) := rfl
example : EvalExpr after (.variable (.local "temporary")) (.bool true) := rfl
example (value : Value) : EvalExpr { locals := [("x", value)] } (.variable (.local "x")) value := rfl

private def number (n : Nat) : AST.Expr := .literal (.int n) { type? := some .int }
private def sourceNumber (n : Nat) : Boole.Expr := .natToInt default ⟨default, n⟩
private def addition : AST.Expr := .binary .add (number 4) (number 5) { type? := some .int }

example : ExprTyped {} addition .int := by
  simp [ExprTyped, Expr.type?, Expr.info, Option.elim, addition, number, BinaryTyped, Numeric, literalSort]
example : EvalExpr {} addition (.int 9) := rfl

-- Function arguments use the surrounding expression's variable scope.
example : ExprTyped
    { locals := [⟨"x", .int⟩]
      commands := [.function { name := "f", parameters := [⟨"arg", .int, false⟩], result := .bool }] }
    (.apply (.symbol "f" { type? := some (.arrow .int .bool) }) (.variable (.local "x") { type? := some .int }) { type? := some .bool }) .bool := by
  simp [ExprTyped, Option.elim, Expr.type?, Expr.info]

-- The global is visible normally, but a precondition cannot read its snapshot.
example : ExprTyped { globals := [⟨"g", .int⟩], unavailableUnderOld := ["g"] }
    (.variable (.global "g") { type? := some .int }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info]
example : ¬ ExprTyped { globals := [⟨"g", .int⟩], unavailableUnderOld := ["g"] }
    (.old (.variable (.global "g") { type? := some .int }) { type? := some .int }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info, globalsUnderOld]

-- Both real addition spellings build the same recursive expression.
example (left right : Boole.Expr) :
    readExpr {} (.add_expr default (.real default) left right) =
      readExpr {} (.binaryArithBasicReal default (.real_add default) left right) := rfl

-- The lexical context resolves every index before evaluation.
example :
    readExpr { locals := [⟨"inner", .int⟩, ⟨"outer", .int⟩] }
      (.add_expr default (.int default) (.bvar default 1) (.bvar default 0)) =
    .ok (.binary .add
      (.variable (.local "outer") { type? := some .int })
      (.variable (.local "inner") { type? := some .int })
      { type? := some .int }) := by cbv

example : (readExpr { locals := [⟨"x", .int⟩] } (.bvar default 7)).isOk = false := by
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
  .binary .div (.variable (.local "a") { type? := some .real })
    (.variable (.local "b") { type? := some .real }) { type? := some .real }

-- Real division is well typed even when its execution encounters a zero divisor.
example : ExprTyped { locals := [⟨"a", .real⟩, ⟨"b", .real⟩] } badDivision .real := by
  simp [ExprTyped, Expr.type?, Expr.info, Option.elim, badDivision, BinaryTyped, Numeric]

example : readExpr {} (.fracLit default ⟨default, 3⟩ ⟨default, 2⟩) =
    .ok (.literal (.real (mkRat 3 2)) { type? := some .real }) := by cbv

example : readExpr {} (.fracLit default ⟨default, 3⟩ ⟨default, 0⟩) =
    .error ⟨default, "fracLit: denominator must be non-zero"⟩ := by cbv

private def badAssign : Statement :=
  .assign (.local "a") badDivision

private theorem divisionError : EvalExprError zeroState badDivision .divisionByZero := by
  simp [EvalExprError, expressionMeaningWith, expressionMeaningIn, badDivision, Expression.read, zeroState,
    Expression.binary, Expression.annotated, Expr.type?, Expr.info, Expression.evalBinary, Expression.binaryValue, Expression.safeDivideReal,
    State.lookup, Store.lookup, Value.real, bind, Except.bind, interpretType, pure, Except.pure]
  rfl

private theorem badAssignStep :
    Step ⟨.statements [badAssign] none, zeroState⟩ [] ⟨.failure (some .divisionByZero), zeroState⟩ :=
  Step.assign ⟨rfl, .inr ⟨_, divisionError, rfl⟩⟩

example : Step ⟨.statements [badAssign, .declare ⟨"unused", .int⟩] none, zeroState⟩ []
    ⟨.failure (some .divisionByZero), zeroState⟩ :=
  .assign ⟨rfl, .inr ⟨_, divisionError, rfl⟩⟩
example : ¬ RuntimeSafe ⟨.statements [badAssign] none, zeroState⟩ := by
  intro safe
  exact safe [] .divisionByZero zeroState (.tail .refl badAssignStep) trivial

-- Conditional evaluation never evaluates an unselected erroneous arm.
example : EvalExpr zeroState
    (.conditional (.literal (.bool true)) (number 7) badDivision) (.int 7) := rfl

private def passed : Condition := ⟨entry, .literal (.bool true), none⟩
example : Step ⟨.statements [.assert passed.expression passed.label] none, entry⟩
    [.assert passed] ⟨.statements [] none, entry⟩ :=
  Step.assert (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)

private def failed : Condition := ⟨after, .literal (.bool false), some "check"⟩

private def failStmt : Statement :=
  .assert failed.expression failed.label

private def laterAssignment : Statement :=
  .assign (.local "x") (number 99)

private def nondetIf : Statement :=
  .branch none [laterAssignment] []

example :
    readStatement { locals := [⟨"x", .int⟩] } (.if_statement default ⟨default, none⟩ (.condNondet default)
      (.block default ⟨default, #[.assign default ⟨default, none⟩ (.int default)
        (.lhsIdent default ⟨default, "x"⟩) (sourceNumber 99)]⟩) (.else0 default)) =
    .ok (.branch none [.assign (.local "x") (.literal (.int 99) { type? := some .int })] []) := by
  cbv

-- A nondeterministic guard admits both branches, including an absent else.
example : Step ⟨.statements [nondetIf] none, after⟩ [] ⟨.statements [laterAssignment] (some (.block none after.names [] none)), after⟩ :=
  .branch (.inl ⟨trivial, rfl⟩)

example : Step ⟨.statements [nondetIf] none, after⟩ [] ⟨.statements [] (some (.block none after.names [] none)), after⟩ :=
  .branch (.inr (.inl ⟨trivial, rfl⟩))

-- Scope exit drops the temporary local and preserves the assignment to the outer one.
example : Steps ⟨.statements [laterAssignment] (some (.block none entry.names [] none)), after⟩ []
    ⟨.statements [] none, { locals := [("x", .int 99)] }⟩ := by
  have assigned : Step ⟨.statements [laterAssignment] (some (.block none entry.names [] none)), after⟩ []
      ⟨.statements [] (some (.block none entry.names [] none)), after.update (.local "x") (.int 99)⟩ :=
    .assign ⟨rfl, .inl ⟨.int 99, rfl, rfl⟩⟩
  exact .tail (.tail .refl assigned) (.leaveFrame rfl)

private theorem failStep (pending : List Statement) (stack : Option Control) :
    Step ⟨.statements (failStmt :: pending) stack, after⟩ [.assert failed] ⟨.failure none, after⟩ :=
  .assert (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩)

example : ¬ Step ⟨.failure none, after⟩ events next := by
  intro step
  cases step
  case leaveFrame =>
    rename_i impossible
    exact impossible

example : Step
    ⟨.statements [failStmt] (some (.block none after.names [] (some (.block none entry.names [laterAssignment] none)))), after⟩
    [.assert failed] ⟨.failure none, after⟩ :=
  failStep _ _

private def failureLoop : Statement :=
  .loop (some (.literal (.bool true))) [failStmt, laterAssignment]

example : Steps ⟨.statements [failureLoop] none, after⟩ [.assert failed] ⟨.failure none, after⟩ := by
  have enter : Step ⟨.statements [failureLoop] none, after⟩ []
      ⟨.statements [failStmt, laterAssignment] (some (.block none after.names [failureLoop] none)), after⟩ :=
    .loop (.inl ⟨rfl, rfl⟩)
  exact .tail (.tail .refl enter) (failStep _ _)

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
  simp [expressionMeaningWith, expressionMeaningIn, Expression.annotated, Expr.type?, Expr.info, Literal.toValue, Expression.constant, Value.bool] at evaluation

private def badCheck : AST.Expr :=
  .binary .eq badDivision (.variable (.local "b"))

example : Step ⟨.statements [.assert badCheck none] none, zeroState⟩
    [] ⟨.failure (some .divisionByZero), zeroState⟩ := by
  refine Step.assert (.inr ⟨.divisionByZero, ?_, rfl, rfl⟩)
  have err := divisionError
  unfold EvalExprError at err ⊢
  change Expression.binary .eq (expressionMeaningWith (fun _ => none) badDivision [])
    (Expression.read (.local "b")) zeroState = _
  unfold Expression.binary Expression.evalBinary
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
        .ensures (.binary .eq (.variable (.global "g") _)
          (.binary .add (.old (.variable (.global "g") _) _) (.variable (.local "r") _) _) _) _ _ _],
        some (.variable (.local "x") _),
        some [.declare ⟨"a", .int⟩ _, .declare ⟨"b", .int⟩ _,
          .initialize ⟨"y", .int⟩ (.variable (.local "x") _) _,
          .loop _ [.initialize ⟨"z", .int⟩ (.variable (.local "y") _) _,
            .assign (.local "y") (.binary .sub (.variable (.local "z") _) _ _) _]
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
      .typeAlias "Number" [] [] .int _,
      .datatypes [⟨"Box", ["T"], [⟨"MkBox", [⟨"value", .parameter "T", false⟩]⟩]⟩] _,
      .constant "first" .int none false _,
      .constant "second" .int (some (.literal (.int 2) _)) true _,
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
        "plusOne", some (.expression (.binary .add (.variable (.local "x") _) (.literal (.int 1) _) _)),
        "unspecified", none, "chosen", some (.choice ⟨"z", .int, false⟩
          (.binary .eq (.variable (.local "z") _) (.variable (.local "x") _) _)),
        "countdown", some (.variable (.local "x") _),
        some (.expression (.apply (.symbol "countdown" _) (.variable (.local "x") _) _)),
        some "positive", .binary .gt
          (.apply (.symbol "plusOne" _) (.variable (.local "x") _) _) (.variable (.local "x") _) _,
        some "trivial", .literal (.bool true) _ => true
    | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

example : topLevelPreserved (readProgram parsedTopLevel.ast parsedTopLevel.names) = true := by
  native_decide

private def addFunction : AST.Function :=
  { name := "add"
    parameters := [⟨"x", .int, false⟩, ⟨"y", .int, false⟩]
    result := .int
    body := some (.expression (.binary .add (.variable (.local "x")) (.variable (.local "y")))) }

private def addCall : AST.Expr :=
  .apply (.apply (.symbol "add") (.variable (.local "result"))) (.literal (.int 2))

private def callCaller : State :=
  { locals := [("result", .int 3)], globals := [("g", .int 11)], snapshots := [("g", .int 10)] }

private def callBody : List Statement :=
  [.assign (.global "g") (.variable (.local "in")),
   .assign (.local "out") (.variable (.local "in"))]

private def callPost : AST.Expr :=
  .binary .eq (.old (.variable (.global "g"))) (.literal (.int 11))

private def callee : AST.Procedure :=
  { name := "write"
    inputs := [⟨"in", .int⟩]
    outputs := [⟨"out", .int⟩]
    body := some callBody
    specs := [.modifies ["g"] default, .ensures callPost (some "entry snapshot") false default] }

-- Contract clauses keep their order within entry and return checks.
example :
    let p := { callee with specs := [
      .ensures callPost (some "post") false default,
      .requires passed.expression (some "free pre") true default,
      .ensures passed.expression (some "free post") true default,
      .requires passed.expression (some "checked pre") false default] }
    checkedBody p callBody false =
      [.assert passed.expression (some "checked pre"), .block callBody "write",
       .assert callPost (some "post")] ∧
    checkedBody p callBody true =
      [.assume passed.expression (some "free pre"), .assume passed.expression (some "checked pre"),
       .block callBody "write", .assert callPost (some "post")] :=
  ⟨rfl, rfl⟩

private noncomputable def calls : ExecutionContext :=
  .ofProgram { commands := [.function addFunction, .procedure callee] }

example : EvalExpr callCaller addCall (.int 5) calls.functions := rfl

private def writeCall : Statement := .call "write" [addCall] [.local "result"]

private def writeFrame (caller : State) (destination : Variable) (rest : List Statement := []) : Control :=
  .returnTo "write" caller.locals caller.snapshots [("out", destination)] rest none

private def writeEntry : State :=
  { globals := [("g", .int 11)], locals := [("in", .int 5), ("out", .int 3)],
    snapshots := [("g", .int 11)] }

private def writePost : Statement := .assert callPost (some "entry snapshot")

private theorem enterWrite :
    Step ⟨.statements [writeCall] none, callCaller⟩ []
      ⟨.statements [.block callBody "write", writePost] (some (writeFrame callCaller (.local "result"))),
        writeEntry⟩ calls :=
  .call rfl

private def writeGlobal : State := writeEntry.update (.global "g") (.int 5)
private def writeFinal : State := writeGlobal.update (.local "out") (.int 5)

private theorem writeStep (rest : List Statement) (stack : Option Control) :
    Step ⟨.statements (.assign (.global "g") (.variable (.local "in")) :: rest) stack, writeEntry⟩ []
      ⟨.statements rest stack, writeGlobal⟩ calls :=
  .assign ⟨rfl, .inl ⟨.int 5, rfl, rfl⟩⟩

private theorem outputStep (stack : Option Control) :
    Step ⟨.statements [.assign (.local "out") (.variable (.local "in"))] stack, writeGlobal⟩ []
      ⟨.statements [] stack, writeFinal⟩ calls :=
  .assign ⟨rfl, .inl ⟨.int 5, rfl, rfl⟩⟩

private def writeAfter : State := (callCaller.update (.global "g") (.int 5)).update (.local "result") (.int 5)

-- A call can return an output to a global while keeping the callee's global writes.
example :
    let caller := { callCaller with globals := callCaller.globals ++ [("h", .int 0)] }
    let frame := writeFrame caller (.global "h") [laterAssignment]
    Step ⟨.statements [.call "write" [addCall] [.global "h"], laterAssignment] none, caller⟩ []
        ⟨.statements [.block callBody "write", writePost] (some frame),
          { writeEntry with globals := caller.globals, locals := [("in", .int 5), ("out", .int 0)] }⟩ calls ∧
      Step ⟨.statements [] (some frame), { writeFinal with globals := writeFinal.globals ++ [("h", .int 0)] }⟩ []
        ⟨.statements [laterAssignment] none, { callCaller with globals := [("g", .int 5), ("h", .int 5)] }⟩ calls :=
  ⟨.call rfl, .leaveFrame rfl⟩

private theorem postStep (stack : Option Control) :
    Step ⟨.statements [writePost] stack, writeFinal⟩
      [.assert ⟨writeFinal, callPost, some "entry snapshot"⟩] ⟨.statements [] stack, writeFinal⟩ calls :=
  .assert (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)

-- The whole call runs its body and checks its postcondition in the callee state.
example : Steps ⟨.statements [writeCall] none, callCaller⟩
    [.assert ⟨writeFinal, callPost, some "entry snapshot"⟩] ⟨.statements [] none, writeAfter⟩ calls := by
  have run := Steps.tail .refl enterWrite
  have run := run.tail .block
  have run := run.tail (writeStep _ _)
  have run := run.tail (outputStep _)
  have run := run.tail (.leaveFrame rfl)
  have run := run.tail (postStep _)
  exact run.tail (.leaveFrame rfl)

example : EvalExpr writeAfter (.old (.variable (.global "g"))) (.int 10) calls.functions := rfl

-- A failed check drops the call frame and the caller's pending assignment.
private def calleeFailure : AST.Expr := .literal (.bool false)

example : Step
    ⟨.statements [.assert calleeFailure (some "callee failure")]
      (some (writeFrame callCaller (.local "result") [laterAssignment])), writeEntry⟩
    [.assert ⟨writeEntry, calleeFailure, some "callee failure"⟩]
    ⟨.failure none, writeEntry⟩ calls :=
  .assert (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩)

-- Exiting the procedure body still checks its postcondition before resuming the caller.
example :
    let body := [Statement.exit "stop"]
    let context := ExecutionContext.ofProgram { commands := [.procedure {
      name := "stop", inputs := [], outputs := [], body := some body,
      specs := [.ensures calleeFailure none false default] }] }
    Steps ⟨.statements [.call "stop" [] [], laterAssignment] none, entry⟩
      [.assert ⟨{}, calleeFailure, none⟩] ⟨.failure none, {}⟩ context := by
  intro body context
  have entered : Step ⟨.statements [.call "stop" [] [], laterAssignment] none, entry⟩ []
      ⟨.statements [.block body "stop", .assert calleeFailure none]
        (some (.returnTo "stop" entry.locals entry.snapshots [] [laterAssignment] none)), {}⟩ context :=
    .call rfl
  have run := Steps.tail .refl entered
  have run := run.tail .block
  have run := run.tail .exit
  have run := run.tail (.leaveFrame rfl)
  exact run.tail (.assert (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩))

-- An unmatched exit in a callee cannot reach a caller block with the same label.
example : Step
    ⟨.exit "outer" (some (.returnTo "write" callCaller.locals callCaller.snapshots [("out", .local "result")] []
      (some (.block (some "outer") callCaller.names [] none)))),
      writeEntry⟩ [] ⟨.failure (some (.invalidCall "write")), writeEntry⟩ calls :=
  .leaveFrame rfl

example : Step ⟨.statements [.call "missing" [] []] none, callCaller⟩ []
    ⟨.failure (some (.invalidCall "missing")), callCaller⟩ calls :=
  .call rfl

-- Argument errors occur in the caller before entering the callee scope.
example : Step ⟨.statements [.call "write"
    [.unary .natToInt (.binary .div (.literal (.nat 1)) (.literal (.nat 0)))]
    [.local "result"]] none, callCaller⟩ [] ⟨.failure (some .divisionByZero), callCaller⟩ calls :=
  .call rfl

private def rootRequires : AST.Expr :=
  .binary .eq (.variable (.global "g")) (.symbol "initialAlias")

private def rootProcedure : AST.Procedure :=
  { name := "root", inputs := [], outputs := [⟨"result", .int⟩], body := some [writeCall]
    specs := [.requires rootRequires (some "root requires") false default,
      .modifies ["g"] default,
      .ensures (.binary .eq (.variable (.local "result")) (number 5)) none false default] }

private def startupProgram : AST.Program :=
  { commands := [.procedure rootProcedure, .global ⟨"g", .int⟩ default,
      .constant "initial" .int (some (number 11)) false {},
      .constant "initialAlias" .int (some (.symbol "initial")) false {},
      .function addFunction, .procedure callee] }

private noncomputable def startupContext := startupProgram.commands.foldl ExecutionContext.addCommand {}
private def rootState := callCaller.captureEntrySnapshots ["g"]

-- An entry rule cannot skip even the first pending declaration.
example (final : State) (next : Control) (context : ExecutionContext) :
    ¬ ProgramStep "root" callCaller (initialConfig startupProgram) [] ⟨.execution next, final, context⟩ := by
  intro step
  cases step

-- Startup loads the whole program before the root can call a later declaration.
example : ∃ next,
    ProgramSteps "root" callCaller (initialConfig startupProgram)
      [.assume ⟨rootState, rootRequires, some "root requires"⟩] ⟨.execution next, writeEntry, startupContext⟩ := by
  have run := ProgramSteps.refl (entryName := "root") (initial := callCaller) (config := initialConfig startupProgram)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.global (value := .int 11) rfl rfl)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.enter rfl (body := [writeCall]) rfl ⟨by decide, rfl⟩ rfl)
  have run := run.tail (.run (.assume (.inl ⟨true, rfl, rfl, rfl⟩)))
  have run := run.tail (.run .block)
  exact ⟨_, run.tail (.run (.call rfl))⟩

private def declarationLibrary : List AST.Command :=
  [.typeDeclaration "Element" [] {},
   .datatypes [⟨"Box", [], [⟨"MkBox", []⟩]⟩] {},
   .axiom { condition := calleeFailure },
   .recursiveFunctions [{
     name := "recursive"
     result := .int
     body := some (.expression (.symbol "recursive")) }] {},
   .procedure { name := "external", inputs := [], outputs := [], body := none }]

-- Unused declarations may accompany the executable fragment.
example : ProgramWellFormed { commands := declarationLibrary } := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro before command after shape
  change declarationLibrary = before ++ command :: after at shape
  have member : command ∈ declarationLibrary := by rw [shape]; simp
  simp only [declarationLibrary, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> simp [CommandTyped, RequiresOnly]

private def excludedEntry : AST.Procedure :=
  { name := "excluded", inputs := [], outputs := [], body := some [],
    specs := [.requires calleeFailure none false default] }

private def programWithLibrary : AST.Program :=
  { commands := declarationLibrary ++ [.procedure excludedEntry] }

-- Loading passes the library and records a false entry assumption in the trace.
example : ∃ final, ProgramSteps "excluded" {} (initialConfig programWithLibrary)
    [.assume ⟨{}, calleeFailure, none⟩] final := by
  have run := ProgramSteps.refl (entryName := "excluded") (initial := {}) (config := initialConfig programWithLibrary)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.declaration trivial)
  have run := run.tail (.enter (procedure := excludedEntry) rfl (body := []) rfl ⟨by decide, rfl⟩ rfl)
  exact ⟨_, run.tail (.run (.assume (.inl ⟨false, rfl, rfl, rfl⟩)))⟩

-- Havoc can choose any integer while preserving the other store entries.
example (value : Int) : Step ⟨.statements [.havoc (.local "x")] none, withHistory⟩ []
    ⟨.statements [] none, { withHistory with locals := [("x", .int value)] }⟩ :=
  .havoc (previous := .int 4) rfl value

-- An exit skips pending work across both scopes, drops the block's local, and resumes outside.
example :
    let start : Configuration := ⟨.statements [.block
      [.initialize ⟨"temp", .int⟩ (number 8),
       .block [.exit "outer", .assert (.literal (.bool false)) none] "inner",
       laterAssignment] "outer",
      .assign (.local "x") (.binary .add (.variable (.local "x")) (number 9))] none, entry⟩
    Steps start [] ⟨.statements [] none, entry.update (.local "x") (.int 13)⟩ := by
  intro start
  have run := Steps.refl (config := start) (context := {})
  have run := run.tail .block
  have run := run.tail (.initialize (.inl ⟨.int 8, rfl, rfl⟩))
  have run := run.tail .block
  have run := run.tail .exit
  have run := run.tail (.leaveFrame rfl)
  have run := run.tail (.leaveFrame rfl)
  exact run.tail (.assign ⟨rfl, .inl ⟨.int 13, rfl, rfl⟩⟩)

-- Procedure entry handles transfers to the implicit procedure label.
example : Steps (entryConfig [.exit "proc", laterAssignment] entry (some "proc")) [] ⟨.statements [] none, entry⟩ :=
  .tail (.tail .refl .exit) (.leaveFrame rfl)

private def oneGlobal : AST.Program := ⟨[.global ⟨"g", .int⟩ default], default⟩

-- A declaration extends the scope for the following assignment.
example : BlockTyped oneGlobal []
    [.declare ⟨"x", .int⟩, .assign (.local "x") (.literal (.int 1) { type? := some .int })] := by
  simp [BlockTyped, StatementTyped, localsAfter, ExprTyped, Expr.type?, Expr.info, literalSort, Writable, freshName, writeAllowed, oneGlobal, Program.globals]

example : StatementTyped oneGlobal [] (.branch none [] []) := by
  simp [StatementTyped, BlockTyped]

example : ¬ StatementTyped oneGlobal [] (.loop none [] { decreases := some (.literal (.bool true) { type? := some .bool }) }) := by
  simp [StatementTyped, ExprTyped, Expr.type?, Expr.info, literalSort]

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

private def baseConstant : AST.Command := .constant "base" .int (some (number 1)) false {}
private def aliasConstant : AST.Command := .constant "alias" .int (some (.symbol "base" { type? := some .int })) false {}

example : CommandTyped { commands := [baseConstant, aliasConstant] } [baseConstant] aliasConstant := by
  simp [CommandTyped, ExprTyped, Expr.type?, Expr.info, baseConstant, aliasConstant]
example : ¬ CommandTyped { commands := [aliasConstant, baseConstant] } [] aliasConstant := by
  simp [CommandTyped, ExprTyped, Expr.type?, Expr.info, aliasConstant]

-- The procedure's modifies clause and inputs determine which targets can be written.
example : ¬ Writable oneGlobal [] (.global "g") .int := by simp [Writable, writeAllowed]
example : Writable oneGlobal [] (.global "g") .int (some callee) := by
  simp [Writable, writeAllowed, oneGlobal, Program.globals, callee, Procedure.modifiedGlobals]
example : ¬ Writable oneGlobal callee.inputs (.local "in") .int (some callee) := by
  simp [Writable, writeAllowed, callee]

end Strata.Boole.SOS.ValueTest
