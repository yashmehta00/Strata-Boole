/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Values

/-! Shared Boole stores and runtime state. Entry snapshots are immutable history
for `old`; ordinary updates change only current local/global bindings. -/

public section
namespace Strata.Boole.Semantics

/-- A finite source store. Source scoping and procedure entry ensure unique names. -/
abbrev Store := List (String × Value)

namespace Store
def lookup (store : Store) (name : String) : Option Value :=
  store.findSome? fun (key, value) => if key == name then some value else none

/-- Update an existing slot, preserving the domain and order of the store. -/
def update (store : Store) (name : String) (value : Value) : Store :=
  store.map fun (key, previous) => (key, if key == name then value else previous)

/-- Retain the current values of slots that existed at block entry. -/
def restrict (current entry : Store) : Store :=
  current.filter fun (name, _) => (entry.lookup name).isSome
end Store

/-- Runtime state, separate from the lexical `Scope` used during compilation.
`snapshots` contains only globals in the current procedure's modifies clause. -/
structure State where
  globals : Store := []
  locals : Store := []
  snapshots : Store := []
  deriving Repr

/-- Capture the values visible at entry to the current procedure. -/
@[expose] def State.captureEntrySnapshots (state : State) (modified : List String) : State :=
  { state with snapshots := state.globals.filter (fun (name, _) => modified.contains name) }

/-- Read one source slot without changing the state. -/
def State.lookup (state : State) : Variable → Option Value
  | .global name => state.globals.lookup name
  | .local name => state.locals.lookup name

/-- Update one existing source slot. Entry snapshots are immutable. -/
def State.update (state : State) (reference : Variable) (value : Value) : State :=
  match reference with
  | .global name => { state with globals := state.globals.update name value }
  | .local name => { state with locals := state.locals.update name value }

inductive RuntimeError where
  | undefinedVariable (reference : Variable)
  | duplicateLocal (name : String)
  | wrongType
  | divisionByZero
  | emptyOption
  | nonExhaustiveMatch
  | unsupportedExpression
  | unsupportedType (type : AST.TypeExpr)
  | invalidCall (procedure : String)
  | functionPrecondition (function : String)
  deriving Repr


/-- Append a local with its current value. -/
def State.declare (state : State) (name : String) (value : Value) : State :=
  { state with locals := state.locals ++ [(name, value)] }

def State.names (state : State) : List String := state.locals.map Prod.fst

/-- Scope exit preserves current outer values, globals, and entry history. -/
def State.leaveScope (state : State) (entryNames : List String) : State :=
  { state with locals := state.locals.filter fun (name, _) => entryNames.contains name }

def State.bindings (state : State) : List AST.Binding := state.locals.map AST.Binding.ofEntry

/-- Local declarations agree with the store, in lexical order. -/
def State.WF (bindings : List AST.Binding) (state : State) : Prop :=
  (bindings.map AST.Binding.name).Nodup ∧ state.bindings = bindings

end Strata.Boole.Semantics
