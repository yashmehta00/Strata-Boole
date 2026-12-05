/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.State
public import StrataBoole.Boole.Hoare.Source

/-! Procedure entry and interfaces for Hoare certificates. Runtime state and
store operations are shared with SOS in `Boole/State.lean`. -/

public section
namespace Strata.Boole.Hoare
open Strata.Boole.Semantics

/-- Procedure invocation with global values in declaration order and arguments
in parameter order. Output-only variables receive arbitrary typed entry values. -/
structure Invocation where
  procedure : String
  globals : List Value
  arguments : List Value
  deriving Repr

def valuesMatch (bindings : List VarDecl) (values : List Value) : Bool :=
  bindings.length == values.length &&
    (bindings.zip values).all (fun (binding, value) => binding.sort == value.sort)

def bindValues (bindings : List VarDecl) (values : List Value) : Store :=
  (bindings.zip values).map fun (binding, value) => (binding.name, value)

/-- Look up a procedure by its source name. -/
def ProgramData.findProcedure (program : ProgramData E S) (name : String) :
    Option (ProcedureData E S) :=
  program.procedures.find? (fun procedure => procedure.name == name)

def initialState (globals : List VarDecl) (procedure : ProcedureData E S)
    (input : Invocation) (outputs : List Value) : State :=
  let globalStore := bindValues globals input.globals
  { globals := globalStore
    locals := bindValues procedure.inputs input.arguments ++ bindValues procedure.outputs outputs
    snapshots := globalStore.filter (fun (name, _) => procedure.contract.modifies.contains name) }

def readValues (bindings : List VarDecl) (store : Store) : Option (List Value) :=
  bindings.mapM fun binding => store.lookup binding.name

end Strata.Boole.Hoare
