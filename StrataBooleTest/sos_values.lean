/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all StrataBoole.Boole.Semantics.Values
import all StrataBoole.Boole.SOS.Semantics
meta import all StrataBoole.Boole.Semantics.Values
meta import all StrataBoole.Boole.SOS.Language
meta import all StrataBoole.Boole.SOS.Semantics

namespace Strata.Boole.SOS.ValueTest
open Strata.Boole.Semantics

-- Observe just this fragment, without requiring executable equality of all
-- shared mathematical values (which may contain reals or functions).
private def observe : Value → Option (Int ⊕ Bool)
  | .int n => some (.inl n)
  | .bool b => some (.inr b)
  | _ => none

private def result (value : Option Value) := value.bind observe

#guard result (UnaryOp.intNeg.apply (.int 4)) == some (.inl (-4))
#guard result (UnaryOp.boolNot.apply (.bool true)) == some (.inr false)
#guard (UnaryOp.intNeg.apply (.bool true)).isNone
#guard (UnaryOp.intNeg.apply (.nat 4)).isNone
#guard ([BinaryOp.intAdd, .intSub, .intMul, .intLt, .intLe, .intGt, .intGe].map
  (fun op => result (op.apply (.int 4) (.int 5)))) ==
  [some (.inl 9), some (.inl (-1)), some (.inl 20), some (.inr true),
   some (.inr true), some (.inr false), some (.inr false)]
#guard ([BinaryOp.boolAnd, .boolOr, .boolImplies, .boolEquiv].map
  (fun op => result (op.apply (.bool true) (.bool false)))) ==
  [some (.inr false), some (.inr true), some (.inr false), some (.inr false)]
#guard (BinaryOp.intAdd.apply (.int 4) (.bool true)).isNone

private def entry : State := ⟨[("x", .int 4)]⟩
private def after : State := (entry.declare "temporary" (.bool true)).update "x" (.int 5)
private def nested : State := (after.declare "inner" (.int 8)).update "x" (.int 6)
#guard result (after.lookup "x") == some (.inl 5)
#guard result (after.lookup "temporary") == some (.inr true)
#guard (after.leaveScope entry.names).bindings == [⟨"x", .int⟩]
#guard result ((after.leaveScope entry.names).lookup "x") == some (.inl 5)
#guard (after.leaveScope entry.names).lookup "temporary" |>.isNone
#guard result (((nested.leaveScope after.names).leaveScope entry.names).lookup "x") == some (.inl 6)
#guard (nested.leaveScope []).names == []
#guard after.bindings == [⟨"x", .int⟩, ⟨"temporary", .bool⟩]

-- Type information can be projected from values, but well-formedness compares
-- it to independent declarations and rejects unsupported domains.
example : entry.WF [⟨"x", .int⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, entry, TypeInFragment, Value.int]
example : ¬ entry.WF [⟨"x", .bool⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, entry, TypeInFragment, Value.int]
example : ¬ (State.mk [("x", .nat 4)]).WF [⟨"x", .nat⟩] := by
  simp [State.WF, State.bindings, VarDecl.ofEntry, TypeInFragment, Value.nat]

end Strata.Boole.SOS.ValueTest
