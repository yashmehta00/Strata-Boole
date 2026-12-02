/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Hoare.State
import all StrataBoole.Boole.Semantics.Values

/-! Scalar expression operations used by Boole's predicate-transformer compiler.
This is value evaluation only: no denotational command interpreter or Core bridge.
-/

public section
namespace Strata.Boole.Hoare
open Strata.Boole.Semantics

noncomputable section


inductive UnaryOp where
  | neg | not | intToNat | natToInt
  deriving DecidableEq, Repr

inductive BinaryOp where
  | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge
  | and | or | implies | iff
  deriving DecidableEq, Repr

/-- Scalar equality. The real case is classical, not an executable decision
procedure. Compound carriers are unsupported. -/
def scalarEqual? (a b : Value) : Option Bool :=
  match a, b with
  | .int a, .int b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .nat a, .nat b => some (a == b)
  | .string a, .string b => some (a == b)
  | .real a, .real b => some (decide (a = b))
  | .bitvec n a, .bitvec m b =>
      if h : n = m then some (decide (h ▸ a = b)) else some false
  | _, _ => none

/-- Expressions are read-only computations with explicit errors on invalid states. -/
abbrev Expression := State → Except RuntimeError Value

namespace Expression

/-- Rational syntax embeds exactly into the full real carrier. Keep it opaque
while compiling syntax, so `cbv` never expands the Cauchy-sequence construction. -/
@[cbv_opaque, expose] def realConstant (value : Rat) : Expression := fun _ =>
  .ok (.real (value : _root_.Real))

def read (reference : Variable) : Expression := fun state =>
  let value := state.lookup reference
  match value with
  | some value => .ok value
  | none => .error (.undefinedVariable reference)

/-- Read a value at a requested type, with a checked transport of its carrier. -/
def atType (value : Value) (sort : ValueType) : Except RuntimeError (sort.Carrier) :=
  if h : value.sort = sort then .ok (h ▸ value.data) else .error .wrongType

@[cbv_opaque] def unary (op : UnaryOp) (expression : Expression) : Expression := fun state => do
  match op, ← expression state with
  | .neg, .int value => pure (.int (-value))
  | .intToNat, .int value => pure (.nat value.toNat)
  | .natToInt, .nat value => pure (.int (Int.ofNat value))
  | .neg, .bitvec width value => pure (.bitvec width (-value))
  | .neg, .real value => pure (.real (-value))
  | .not, .bool value => pure (.bool (!value))
  | _, _ => throw .wrongType

def binaryWith (equal : Value → Value → Except RuntimeError Bool) (op : BinaryOp) (left right : Expression) : Expression := fun state => do
  let left ← left state
  let right ← right state
  match op, left, right with
  | .add, .int a, .int b => pure (.int (a + b))
  | .sub, .int a, .int b => pure (.int (a - b))
  | .mul, .int a, .int b => pure (.int (a * b))
  | .lt, .int a, .int b => pure (.bool (decide (a < b)))
  | .le, .int a, .int b => pure (.bool (decide (a ≤ b)))
  | .gt, .int a, .int b => pure (.bool (decide (a > b)))
  | .ge, .int a, .int b => pure (.bool (decide (a ≥ b)))
  | .add, .nat a, .nat b => pure (.nat (a + b))
  | .sub, .nat a, .nat b => pure (.nat (a - b))
  | .mul, .nat a, .nat b => pure (.nat (a * b))
  | .div, .nat a, .nat b => pure (.nat (a / b))
  | .mod, .nat a, .nat b => pure (.nat (a % b))
  | .lt, .nat a, .nat b => pure (.bool (decide (a < b)))
  | .le, .nat a, .nat b => pure (.bool (decide (a ≤ b)))
  | .gt, .nat a, .nat b => pure (.bool (decide (a > b)))
  | .ge, .nat a, .nat b => pure (.bool (decide (a ≥ b)))
  | .add, .real a, .real b => pure (.real (a + b))
  | .sub, .real a, .real b => pure (.real (a - b))
  | .mul, .real a, .real b => pure (.real (a * b))
  -- This is a sufficient Hoare obligation, not an SOS runtime fault claim.
  -- Core leaves division by zero unspecified, so certificates require b ≠ 0.
  | .div, .real a, .real b =>
      if b = 0 then throw .divisionByZero else pure (.real (a / b))
  | .lt, .real a, .real b => pure (.bool (decide (a < b)))
  | .le, .real a, .real b => pure (.bool (decide (a ≤ b)))
  | .gt, .real a, .real b => pure (.bool (decide (a > b)))
  | .ge, .real a, .real b => pure (.bool (decide (a ≥ b)))
  | .add, .bitvec width a, b =>
      let b : BitVec width ← atType b (.bitvec width)
      return .bitvec width (a + b)
  | .sub, .bitvec width a, b =>
      let b : BitVec width ← atType b (.bitvec width)
      return .bitvec width (a - b)
  | .mul, .bitvec width a, b =>
      let b : BitVec width ← atType b (.bitvec width)
      return .bitvec width (a * b)
  | .lt, .bitvec width a, b =>
      let b ← atType b (.bitvec width)
      return .bool (decide (a.toNat < b.toNat))
  | .le, .bitvec width a, b =>
      let b ← atType b (.bitvec width)
      return .bool (decide (a.toNat ≤ b.toNat))
  | .gt, .bitvec width a, b =>
      let b ← atType b (.bitvec width)
      return .bool (decide (a.toNat > b.toNat))
  | .ge, .bitvec width a, b =>
      let b ← atType b (.bitvec width)
      return .bool (decide (a.toNat ≥ b.toNat))
  | .eq, a, b => if a.sort = b.sort then return .bool (← equal a b) else throw .wrongType
  | .ne, a, b => if a.sort = b.sort then return .bool (!(← equal a b)) else throw .wrongType
  | .and, .bool a, .bool b => pure (.bool (a && b))
  | .or, .bool a, .bool b => pure (.bool (a || b))
  | .implies, .bool a, .bool b => pure (.bool (!a || b))
  | .iff, .bool a, .bool b => pure (.bool (a == b))
  | _, _, _ => throw .wrongType

def conditional (guard yes no : Expression) : Expression := fun state => do
  match ← guard state with
  | .bool true => yes state
  | .bool false => no state
  | _ => throw .wrongType

/-- Only modified globals are read from entry snapshots; locals and other
globals keep their current meaning, including inside a nested `old`. -/
def old (expression : Expression) : Expression := fun state =>
  expression { state with globals := state.snapshots ++ state.globals }

end Expression

end

end Strata.Boole.Hoare
