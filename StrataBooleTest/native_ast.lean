/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataBoole.Verify
import StrataBoole.Boole.AST.ASTAdapter
import StrataBoole.Boole.SOS.Execution
import StrataBoole.Boole.FrontendDraft.OperatorTypes
import StrataDDM.Integration.Lean.HashCommands

namespace Strata.Boole.AST.Tests
open Strata.Boole.Semantics Strata.Boole.Typing

private def adapt (p : StrataDDM.Program) : Option Program := do
  readProgram (← (getProgram p).toOption) p.globalContext |>.toOption

private def bindings :=
#strata
program Boole;
type Address;
var home : Address;
function id<T>(x : T) : T { x }
procedure copy<T>(x : T) returns (r : T) {
  var y : T := x;
  r := y;
};
procedure readHome(x : Address) returns (r : Address) {
  var y : Address := home;
  r := y;
};
#end

#guard match adapt bindings with
  | some ⟨[.typeDeclaration "Address" [] _, .global ⟨"home", .named "Address" []⟩ _,
      .function f, .procedure p, .procedure q], _⟩ =>
    match f.parameters, f.result, p.inputs, p.outputs, p.body, q.inputs, q.outputs, q.body with
    | [⟨_, .parameter "T", _⟩], .parameter "T", [⟨_, .parameter "T"⟩], [⟨_, .parameter "T"⟩],
        some [.initialize ⟨_, .parameter "T"⟩ _ _, _], [⟨_, .named "Address" []⟩],
        [⟨_, .named "Address" []⟩], some [.initialize ⟨_, .named "Address" []⟩ _ _, _] => true
    | _, _, _, _, _, _, _, _ => false
  | _ => false

private def collections :=
#strata
program Boole;
procedure update(m : Map int bool, i : int) returns (r : bool) {
  var n : Map int bool := m[i := true];
  var s : Sequence int := Sequence.of_int[3, 5];
  var t : Sequence int := Sequence.update(s, 0, i);
  var u : Sequence int := Sequence.update!(s, 1, i);
  r := n[i];
  assert Sequence.select(t, 0) == Sequence.select!(u, 1);
};
#end

#guard match (adapt collections).bind (·.findProcedure? "update") with
  | some p =>
    match p.inputs, p.body with
    | [⟨"m", .map .int .bool⟩, _], some [
        .initialize _ (.ternary .mapSet (.variable (.local "m") _)
          (.variable (.local "i") _) (.literal (.bool true) _) _) _,
        .initialize _ (.seqLiteral .int [.literal (.int 3) _, .literal (.int 5) _] _) _,
        .initialize _ (.ternary (.seqUpdate .checked) _ _ _ _) _,
        .initialize _ (.ternary (.seqUpdate .unchecked) _ _ _ _) _,
        .assign _ (.binary .mapGet _ _ _) _,
        .assert (.binary .eq (.binary (.seqSelect .checked) _ _ _)
          (.binary (.seqSelect .unchecked) _ _ _) _) _ _] => true
    | _, _ => false
  | none => false

example : interpretType (.map .int (.sequence .bool)) = some (.map .int (.sequence .bool)) := rfl
example : interpretType (.sequence (.named "Address" [])) = none := rfl
example : interpretType (.arrow (.parameter "T") .int) = none := rfl

attribute [local simp] Option.elim

private def table : Expr := .variable (.local "m") { type? := some (.map .int .bool) }
@[local simp] private def idx : Expr := .literal (.int 1) { type? := some .int }
@[local simp] private def flag : Expr := .literal (.bool true) { type? := some .bool }

-- A parsed tree can contain an unknown name and an untyped operator.
-- Resolution replaces stale metadata and annotates the children independently.
private def comparison : Expr :=
  .binary .lt (.binary .add (.ident "x") idx { type? := some .bool }) idx

#guard comparison.type?.isNone
#guard match resolveExpr { locals := [⟨"x", .int⟩], globals := [⟨"x", .bool⟩] } comparison with
  | .ok (.binary .lt (.binary .add (.variable (.local "x") ref) n sum) rhs test) =>
    ref.type? == some .int && n.type? == some .int &&
      sum.type? == some .int && rhs.type? == some .int && test.type? == some .bool
  | _ => false

#guard !(resolveExpr {} comparison).isOk
#guard !(resolveExpr {} (.binary .extEq idx idx)).isOk
#guard (resolveExpr {} (.binary .extEq (.unary (.mapConst .int) flag)
    (.unary (.mapConst .int) flag))).isOk
#guard binaryResult .div (.bitvec 8) (.bitvec 8) == some (.bitvec 8)

-- Equal operands alone do not justify an arithmetic operation or its result annotation.
example : ¬ BinaryTyped .add .int .real .int := by simp [BinaryTyped]
example : ¬ BinaryTyped .add .bool .bool .bool := by simp [BinaryTyped, Numeric]
example : ¬ BinaryTyped .lt .int .int .int := by simp [BinaryTyped]
example : ¬ BinaryTyped .bitAnd (.bitvec 8) (.bitvec 16) (.bitvec 8) := by simp [BinaryTyped]
#guard !(resolveExpr {} (.binary .add flag flag { type? := some .int })).isOk
#guard !(resolveExpr {} (.binary .add idx flag)).isOk
#guard !(resolveExpr {} (.binary .add (.literal (.bitvec 8 1)) (.literal (.bitvec 16 1)))).isOk

#guard match resolveExpr { globals := [⟨"x", .int⟩] } (.old (.ident "x")) with
  | .ok (.old (.variable (.global "x") ref) i) =>
    ref.type? == some .int && i.type? == some .int
  | _ => false

#guard match resolveExpr { locals := [⟨"x", .int⟩] }
    (.let_in ⟨"x", .bool⟩ (.binary .eq (.ident "x") idx) (.ident "x")) with
  | .ok (.let_in _ (.binary .eq (.variable (.local "x") a) _ _) (.variable (.local "x") b) i) =>
    a.type? == some .int &&
      b.type? == some .bool && i.type? == some .bool
  | _ => false

-- The declaration is visible to later statements in its block only.
private def useFlag : Statement := .assert (.ident "p") none
private def flagBlock : Statement := .block [.initialize ⟨"p", .bool⟩ flag, useFlag] "inner"

#guard (resolveBlock {} [flagBlock]).isOk
#guard !(resolveBlock {} [flagBlock, useFlag]).isOk
#guard !(resolveBlock {} [.initialize ⟨"p", .bool⟩ (.ident "p")]).isOk

#guard match resolveExpr {} (.binary .mapGet (.unary (.mapConst .int) flag) idx) with
  | .ok (.binary .mapGet m _ i) => m.type? == some (.map .int .bool) && i.type? == some .bool
  | _ => false

example : ¬ ExprTyped {} (.literal (.int 1) { type? := some .bool }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info]

example : ExprTyped { locals := [⟨"m", .map .int .bool⟩] }
    (.ternary .mapSet table idx flag { type? := some (.map .int .bool) }) (.map .int .bool) := by
  simp [ExprTyped, Expr.type?, Expr.info, table, idx, flag, TernaryTyped, literalSort]

example : ¬ ExprTyped { locals := [⟨"m", .map .int .bool⟩] }
    (.binary .mapGet table flag { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, table, flag, BinaryTyped, literalSort]

example : ExprTyped {} (.seqLiteral .int [] { type? := some (.sequence .int) }) (.sequence .int) := by
  simp [ExprTyped, Expr.type?, Expr.info, ExprsTyped]

example : ¬ ExprTyped {} (.seqLiteral .int [idx, flag] { type? := some (.sequence .int) }) (.sequence .int) := by
  simp [ExprTyped, Expr.type?, Expr.info, ExprsTyped, idx, flag, literalSort]

-- Empty spellings share a literal node. A generic type parameter stays in scope.
#guard match readExpr { typeParams := ["T"] } (.seq_empty default (.bvar default 0)),
    readExpr {} (.seq_empty_bv8 default), readExpr {} (.seq_of_bv8 default ⟨default, #[]⟩) with
  | .ok (.seqLiteral (.parameter "T") [] _), .ok (.seqLiteral (.bitvec 8) [] _),
      .ok (.seqLiteral (.bitvec 8) [] _) => true
  | _, _, _ => false

private def pairsAndOptions :=
#strata
program Boole;
procedure inspect() {
  var p : pair int bool := (1, true);
  assert isPair(p);
  var x : int := fst(p);
  var y : bool := snd(p);
  var a : option (pair int bool) := some(p);
  var b : option int := none<int>;
  assert isSome(a);
  assert isNone(b);
  var q : pair int bool := get(a);
  var z : int := getOrElse(b, x);
};
#end

-- DDM reverses arguments of applied types. Inferred results must agree
-- with the source binding even when the two components have different types.
#guard match (adapt pairsAndOptions).bind (·.findProcedure? "inspect") |>.bind (·.body) with
  | some [
      .initialize ⟨_, .pair .int .bool⟩ (.binary .pair
        (.literal (.int 1) _) (.literal (.bool true) _) _) _,
      .assert (.unary .isPair _ _) _ _,
      .initialize _ (.unary .fst _ _) _,
      .initialize _ (.unary .snd _ _) _,
      .initialize ⟨_, .option (.pair .int .bool)⟩ (.unary .optionSome _ _) _,
      .initialize ⟨_, .option .int⟩ (.optionNone .int _) _,
      .assert (.unary .isSome _ _) _ _,
      .assert (.unary .not (.unary .isSome (.variable (.local "b") _) inner) outer) _ _,
      .initialize _ (.unary .optionGet _ _) _,
      .initialize _ (.binary .getOrElse (.variable (.local "b") _)
        (.variable (.local "x") _) _) _] => decide (inner.range = outer.range)
  | _ => false

example : ExprTyped {}
    (.unary .snd (.binary .pair idx flag { type? := some (.pair .int .bool) }) { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, UnaryTyped, BinaryTyped, idx, flag, literalSort]

example : ¬ ExprTyped {} (.binary .pair flag idx { type? := some (.pair .int .bool) }) (.pair .int .bool) := by
  simp [ExprTyped, Expr.type?, Expr.info, BinaryTyped, idx, flag, literalSort]

example : ExprTyped {} (.unary .not (.unary .isSome (.optionNone .int { type? := some (.option .int) }) { type? := some .bool }) { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, UnaryTyped]

example : ExprTyped {} (.unary .optionGet (.unary .optionSome idx { type? := some (.option .int) }) { type? := some .int }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info, UnaryTyped, idx, literalSort]

example : ¬ ExprTyped {} (.binary .getOrElse (.optionNone .int { type? := some (.option .int) }) flag { type? := some .int }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info, BinaryTyped, flag, literalSort]

example : interpretType (.option (.pair .int .bool)) = some (.option (.pair .int .bool)) := rfl

private def binders :=
#strata
program Boole;
procedure scoped(x : int) {
  assert forall i : int, j : int :: { i, j } { x } i < j;
  assert exists y : int :: y == x;
  assert ∀ i : int :: i == x;
  assert ∃ i : int :: { i } i == x;
  assert forall i : int :: i == x;
  assert exists i : int :: { i } i == x;
  assert ∀ i : int :: { i } i == x;
  assert ∃ i : int :: i == x;
  assert let y : int := x in y == x;
  assert (fun z : int => z + x)(1) == x;
  assert forall i : int :: exists j : int :: i < j;
};
#end

private def binderBody := ((adapt binders).bind (·.findProcedure? "scoped")).bind (·.body)

-- The enclosing parameter and both newly bound variables remain visible
-- in trigger groups and in the body.
#guard match binderBody with
  | some (.assert (Expr.quant.forall _ [[a, b], [x]] body q) _ _ :: _) =>
    a.type? == some .int && b.type? == some .int && x.type? == some .int &&
    body.type? == some .bool && q.type? == some .bool
  | _ => false

#guard match binderBody with
  | some [
      .assert (Expr.quant.forall [⟨"i", .int⟩, ⟨"j", .int⟩]
        [[.variable (.local "i") _, .variable (.local "j") _], [.variable (.local "x") _]]
        (.binary .lt (.variable (.local "i") _) (.variable (.local "j") _) _) _) _ _,
      .assert (Expr.quant.exists _ [] _ _) _ _,
      .assert (Expr.quant.forall _ [] _ _) _ _,
      .assert (Expr.quant.exists _ [[_]] _ _) _ _,
      .assert (Expr.quant.forall _ [] _ _) _ _,
      .assert (Expr.quant.exists _ [[_]] _ _) _ _,
      .assert (Expr.quant.forall _ [[_]] _ _) _ _,
      .assert (Expr.quant.exists _ [] _ _) _ _,
      .assert (.let_in ⟨"y", .int⟩ (.variable (.local "x") _)
        (.binary .eq (.variable (.local "y") _) (.variable (.local "x") _) _) _) _ _,
      .assert (.binary .eq (.apply (.lambda [⟨"z", .int⟩]
        (.binary .add (.variable (.local "z") _) (.variable (.local "x") _) _) _)
        (.literal (.int 1) _) _) _ _) _ _,
      .assert (Expr.quant.forall _ [] (Expr.quant.exists _ []
        (.binary .lt (.variable (.local "i") _) (.variable (.local "j") _) _) _) _) _ _] => true
  | _ => false

@[local simp] private def boolRef : Expr := .variable (.local "x") { type? := some .bool }
private def xRef : Expr := .variable (.local "x") { type? := some .int }

-- The outer integer is visible in the initializer. The inner Boolean shadows
-- it only in the body, where using it as an integer must fail.
example : ExprTyped { locals := [⟨"x", .int⟩] }
    (.let_in ⟨"x", .bool⟩ (.binary .eq xRef idx { type? := some .bool }) boolRef { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, bindLocals, xRef, idx, BinaryTyped, literalSort]

example : ¬ ExprTyped { locals := [⟨"x", .int⟩] }
    (.let_in ⟨"x", .bool⟩ flag (.binary .eq boolRef idx { type? := some .bool }) { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, bindLocals, flag, idx, BinaryTyped, literalSort]

example : ¬ ExprTyped {} (.let_in ⟨"x", .bool⟩ boolRef flag { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info]

example : ¬ ExprTyped {} (.let_in ⟨"x", .int⟩ idx idx { type? := some .int }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info]

example : ExprTyped {}
    (Expr.quant.forall [⟨"x", .bool⟩] [[boolRef, idx]] boolRef { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, bindLocals, TriggerTyped, TriggersTyped, idx, literalSort]

example : ¬ ExprTyped {}
    (Expr.quant.exists [⟨"y", .bool⟩] [[boolRef]] flag { type? := some .bool }) .bool := by
  simp [ExprTyped, Expr.type?, Expr.info, bindLocals, TriggerTyped, TriggersTyped]

private def firstArg : Expr := .lambda [⟨"x", .int⟩, ⟨"b", .bool⟩] xRef { type? := some (.arrow .int (.arrow .bool .int)) }

example : ExprTyped {} firstArg (.arrow .int (.arrow .bool .int)) := by
  simp [ExprTyped, Expr.type?, Expr.info, firstArg, bindLocals, xRef]

example : ExprTyped {} (.apply (.apply firstArg idx { type? := some (.arrow .bool .int) }) flag { type? := some .int }) .int := by
  simp [ExprTyped, Expr.type?, Expr.info, firstArg, bindLocals, xRef, literalSort]

example : ¬ ExprTyped {} (.apply firstArg flag { type? := some (.arrow .bool .int) }) (.arrow .bool .int) := by
  simp [ExprTyped, Expr.type?, Expr.info, firstArg, bindLocals, xRef, flag, literalSort]

private def matching :=
#strata
program Boole;
datatype Box (a : Type) { MkBox(content : a) };
procedure inspectMatches(o : option (pair int bool), b : Box int, x : int) {
  var n : int := match o { some((x : int, _)) => x, none => x };
  assert o matches none;
  assert (o matches some((_, p : bool)) && p);
  assert (o matches some((i : int, _)) ==> i == x);
  assert (b matches MkBox(y : int) && y == x);
};
#end

#guard match ((adapt matching).bind (·.findProcedure? "inspectMatches")).bind (·.body) with
  | some [
      .initialize _ (.pattern_match (.variable (.local "o") _)
        [(.some (.pair (.bind ⟨"x", .int⟩) .wildcard), .variable (.local "x") _),
         (.none, .variable (.local "x") _)] _) _,
      .assert (.pattern_match _ [(.none, .literal (.bool true) _),
        (.wildcard, .literal (.bool false) _)] _) _ _,
      .assert (.pattern_match _ [(.some (.pair .wildcard (.bind ⟨"p", .bool⟩)), .variable (.local "p") _),
        (.wildcard, .literal (.bool false) _)] _) _ _,
      .assert (.pattern_match _ [(.some (.pair (.bind ⟨"i", .int⟩) .wildcard),
        .binary .eq (.variable (.local "i") _) (.variable (.local "x") _) _),
        (.wildcard, .literal (.bool true) _)] _) _ _,
      .assert (.pattern_match _ [(.ctor "MkBox" [.bind ⟨"y", .int⟩],
        .binary .eq (.variable (.local "y") _) (.variable (.local "x") _) _),
        (.wildcard, .literal (.bool false) _)] _) _ _] => true
  | _ => false

private def nested : Expr :=
  .unary .optionSome (.binary .pair idx flag { type? := some (.pair .int .bool) }) { type? := some (.option (.pair .int .bool)) }

private def extractX (e : Expr) : Expr :=
  .pattern_match e [(.some (.pair (.bind ⟨"x", .int⟩) .wildcard), xRef), (.none, .literal (.int 0) { type? := some .int })] { type? := some .int }

-- A binding from the first arm is invisible in the second.
#guard !(resolveExpr {} (.pattern_match nested
    [(.some (.pair (.bind ⟨"x", .int⟩) .wildcard), .ident "x"), (.none, .ident "x")])).isOk

example : ExprTyped {} (extractX nested) .int := by
  refine ⟨rfl, by simp, ?_, ?_, ?_⟩
  · simp [ExprTyped, Expr.type?, Expr.info, nested, UnaryTyped, BinaryTyped, idx, flag, literalSort]
  · simp [Exhaustive, irrefutable]
  · simp [ArmsTyped, PatternTyped, Pattern.bindings, ExprTyped, Expr.type?, Expr.info, xRef, literalSort, bindLocals]

example : ¬ Exhaustive [] (.option .int) [.some .wildcard] := by
  simp [Exhaustive, irrefutable]

example : ¬ PatternTyped [] (.pair .wildcard .none) (.pair .int .bool) := by
  simp [PatternTyped]

example : expressionMeaning (extractX nested) { locals := [("x", .int 42)] } = .ok (.int 1) := rfl
example : expressionMeaning (extractX (.optionNone (.pair .int .bool))) {} = .ok (.int 0) := rfl

-- Different types for each component make a swapped binder order observable.
example : SOS.EvalExpr {}
    (.pattern_match nested
      [(.some (.pair (.bind ⟨"a", .int⟩) (.bind ⟨"b", .bool⟩)),
        .conditional (.variable (.local "b")) (.variable (.local "a")) (.literal (.int 2))),
       (.none, .literal (.int 0))]) (.int 1) := rfl

example : ¬ ArmsTyped {}
    [(.pair (.bind ⟨"x", .int⟩) (.bind ⟨"x", .int⟩), idx)] (.pair .int .int) .int := by
  simp [ArmsTyped, Pattern.bindings]

example : ¬ ArmsTyped {}
    [(.some (.bind ⟨"x", .int⟩), xRef), (.none, xRef)] (.option .int) .int := by
  simp [ArmsTyped, Pattern.bindings, xRef, ExprTyped, Expr.type?, Expr.info, bindLocals]

-- A failed nested match must not leak bindings into the next arm.
example : expressionMeaning (.pattern_match (.binary .pair idx (.optionNone .int))
    [(.pair (.bind ⟨"x", .int⟩) (.some .wildcard), idx), (.wildcard, xRef)])
    { locals := [("x", .int 42)] } = .ok (.int 42) := rfl

-- First success wins. Neither an unselected arm nor the next arm runs on error.
example : expressionMeaning (.pattern_match idx [(.wildcard, flag), (.wildcard, xRef)]) {} =
    .ok (.bool true) := rfl
example : expressionMeaning (.pattern_match idx [(.wildcard, xRef), (.wildcard, idx)]) {} =
    .error (.undefinedVariable (.local "x")) := rfl
example : expressionMeaning (.pattern_match (.optionNone .int) [(.some .wildcard, idx)]) {} =
    .error .nonExhaustiveMatch := rfl
example : expressionMeaning (.pattern_match xRef [(.wildcard, idx)]) {} =
    .error (.undefinedVariable (.local "x")) := rfl
example : expressionMeaning (.pattern_match idx [(.bind ⟨"x", .bool⟩, flag), (.wildcard, flag)]) {} =
    .error .wrongType := rfl
example : expressionMeaning (.unary .optionGet (.optionNone .int)) {} = .error .emptyOption := rfl
example : expressionMeaning (.binary .getOrElse (.optionNone .int) idx) {} = .ok (.int 1) := rfl

private def box : Datatype := ⟨"Box", ["T"], [⟨"MkBox", [⟨"content", .parameter "T", false⟩]⟩]⟩

private def genericUse :=
#strata
program Boole;
function id<T>(x : T) : T { x }
procedure demo() { var i : int := id(1); };
#end

#guard match ((adapt genericUse).bind (·.findProcedure? "demo")).bind (·.body) with
  | some [.initialize _ (.apply (.symbol "id" f) _ i) _] =>
    f.type? == some (.arrow .int .int) && i.type? == some .int
  | _ => false

private def genericScope : ExprScope := { commands := [
  .datatypes [box] {},
  .function {
    name := "same", typeParams := ["T"],
    parameters := [⟨"a", .parameter "T", false⟩, ⟨"b", .parameter "T", false⟩], result := .bool },
  .function {
    name := "unwrap", typeParams := ["T"],
    parameters := [⟨"b", .named "Box" [.parameter "T"], false⟩], result := .parameter "T" }] }

#guard match resolveExpr genericScope (.apply (.ident "unwrap") (.apply (.ident "MkBox") idx)) with
  | .ok (.apply (.symbol "unwrap" f) (.apply (.symbol "MkBox" c) _ arg) result) =>
    f.type? == some (.arrow (.named "Box" [.int]) .int) &&
    c.type? == some (.arrow .int (.named "Box" [.int])) &&
    arg.type? == some (.named "Box" [.int]) && result.type? == some .int
  | _ => false

#guard !(resolveExpr genericScope (.apply (.apply (.ident "same") idx) flag)).isOk
#guard !(resolveExpr { locals := [⟨"f", .arrow (.parameter "T") .bool⟩] }
    (.apply (.ident "f") idx)).isOk

example : PatternTyped [.datatypes [box] {}] (.ctor "MkBox" [.bind ⟨"x", .int⟩])
    (.named "Box" [.int]) := by
  refine ⟨box, ⟨[box], {}, by simp, by simp⟩, rfl, rfl, box.constructors.head (by simp [box]), ?_, ?_, ?_⟩
  all_goals simp [box, PatternsTyped, PatternTyped, fieldTypes, instantiate]

example : ¬ PatternsTyped [] [] [.int] := by simp [PatternsTyped]
example : ¬ PatternsTyped [] [.bind ⟨"x", .bool⟩] (fieldTypes box [.int] ⟨"MkBox",
    [⟨"content", .parameter "T", false⟩]⟩) := by
  simp [box, PatternsTyped, PatternTyped, fieldTypes, instantiate]

-- A model of Box int can use the integer payload itself as its carrier.
private def inspectBox : Expression.ConstructorView
  | .int n => .ok ("MkBox", [.int n])
  | _ => .error .wrongType

example : expressionMeaningIn inspectBox (fun _ => none)
    (.pattern_match (.variable (.local "box"))
      [(.ctor "MkBox" [.bind ⟨"x", .int⟩], xRef)]) []
    { locals := [("box", .int 23)] } = .ok (.int 23) := rfl

example : Expression.matchPattern (.ctor "Other" []) (.int 1) inspectBox = .ok none := rfl
example : Expression.matchPattern (.ctor "MkBox" []) (.int 1) inspectBox = .error .wrongType := rfl

example : SOS.Step ⟨.statements [.declare ⟨"x", .int⟩] none, {}⟩ []
    ⟨.statements [] none, { locals := [("x", .int 5)] }⟩ :=
  .declare (sort := .int) rfl 5

example : SOS.Step ⟨.statements [.declare ⟨"x", .named "Address" []⟩] none, {}⟩ []
    ⟨.failure (some (.unsupportedType (.named "Address" []))), {}⟩ :=
  .declareUnsupported rfl

end Strata.Boole.AST.Tests
