/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Hoare.Rules
public import StrataBoole.Boole.Hoare.State
public import StrataBoole.Boole.Hoare.Source
import StrataBoole.Boole.FrontendDraft.OperatorTypes
import all StrataBoole.Boole.Expressions
import all StrataBoole.Boole.AST.BooleAST
import all StrataBoole.Boole.State
import all StrataBoole.Boole.Hoare.State
import all StrataBoole.Boole.Hoare.Source
import all StrataBoole.Boole.Values

/-! Compile Boole statements to predicate transformers. Track writes alongside
the transformer to determine which variables a loop can change. -/

public section
namespace Strata.Boole.Hoare
open Strata.Boole.Semantics
open Strata.Boole.AST (UnaryOp BinaryOp)

open StrataDDM

noncomputable section


private def scalar : ValueType → Bool
  | .bool | .int | .nat | .real | .string | .bitvec _ => true
  | _ => false

private structure TypedExpr where
  sort : ValueType
  eval : Expression

private def TypedExpr.expect (e : TypedExpr) (sort : ValueType) (range : SourceRange) :
    CompileM Expression :=
  if e.sort == sort then pure e.eval
  else reject range s!"Expected {repr sort}, got {repr e.sort}"

private def literal (value : Value) : TypedExpr := ⟨value.sort, Expression.constant value⟩

theorem binaryValue_int (op : BinaryOp) (a b : Int) :
    Expression.binaryValue op ⟨.int, a⟩ ⟨.int, b⟩ = match op with
    | .add => .ok (.int (a + b)) | .sub => .ok (.int (a - b)) | .mul => .ok (.int (a * b))
    | .lt => .ok (.bool (decide (a < b))) | .le => .ok (.bool (decide (a ≤ b)))
    | .gt => .ok (.bool (decide (b < a))) | .ge => .ok (.bool (decide (b ≤ a)))
    | .eq => .ok (.bool (a == b)) | .ne => .ok (.bool (!(a == b)))
    | .pair => .ok (.pair ⟨.int, a⟩ ⟨.int, b⟩)
    | _ => .error .wrongType := by
  cases op <;> rfl

theorem binaryValue_bool (op : BinaryOp) (a b : Bool) :
    Expression.binaryValue op ⟨.bool, a⟩ ⟨.bool, b⟩ = match op with
    | .and => .ok (.bool (a && b)) | .or => .ok (.bool (a || b))
    | .implies => .ok (.bool (!a || b)) | .iff | .eq => .ok (.bool (a == b))
    | .ne => .ok (.bool (!(a == b)))
    | .pair => .ok (.pair ⟨.bool, a⟩ ⟨.bool, b⟩)
    | _ => .error .wrongType := by
  cases op <;> rfl

private theorem binaryValue_nat (op : BinaryOp) (a b : Nat) :
    Expression.binaryValue op ⟨.nat, a⟩ ⟨.nat, b⟩ = match op with
    | .add => .ok (.nat (a + b)) | .sub => .ok (.nat (a - b)) | .mul => .ok (.nat (a * b))
    | .div => if b = 0 then .error .divisionByZero else .ok (.nat (a / b)) | .mod => .ok (.nat (a % b))
    | .lt => .ok (.bool (decide (a < b))) | .le => .ok (.bool (decide (a ≤ b)))
    | .gt => .ok (.bool (decide (b < a))) | .ge => .ok (.bool (decide (b ≤ a)))
    | .eq => .ok (.bool (a == b)) | .ne => .ok (.bool (!(a == b)))
    | .pair => .ok (.pair ⟨.nat, a⟩ ⟨.nat, b⟩)
    | _ => .error .wrongType := by
  cases op <;> rfl

private theorem binaryValue_bitvec (op : BinaryOp) (width : Nat) (a b : BitVec width) :
    Expression.binaryValue op ⟨.bitvec width, a⟩ ⟨.bitvec width, b⟩ = match op with
    | .add => .ok (.bitvec width (a + b))
    | .sub => .ok (.bitvec width (a - b))
    | .mul => .ok (.bitvec width (a * b))
    | .lt => .ok (.bool (decide (a.toNat < b.toNat)))
    | .le => .ok (.bool (decide (a.toNat ≤ b.toNat)))
    | .gt => .ok (.bool (decide (b.toNat < a.toNat)))
    | .ge => .ok (.bool (decide (b.toNat ≤ a.toNat)))
    | .eq => .ok (.bool (decide (a = b)))
    | .ne => .ok (.bool (!(decide (a = b))))
    | .pair => .ok (.pair ⟨.bitvec width, a⟩ ⟨.bitvec width, b⟩)
    | _ => .error .wrongType := by
  cases op <;> simp [Expression.binaryValue, Expression.atType, Expression.equalityValue,
    bind, pure, Except.bind, Except.pure, Value.bitvec] <;> rfl

private theorem binaryValue_real (op : BinaryOp) (a b : _root_.Real) :
    Expression.binaryValue op ⟨.real, a⟩ ⟨.real, b⟩ = match op with
    | .add => .ok (.real (a + b)) | .sub => .ok (.real (a - b)) | .mul => .ok (.real (a * b))
    | .div => if b = 0 then .error .divisionByZero else .ok (.real (a / b))
    | .lt => .ok (.bool (decide (a < b))) | .le => .ok (.bool (decide (a ≤ b)))
    | .gt => .ok (.bool (decide (b < a))) | .ge => .ok (.bool (decide (b ≤ a)))
    | .eq => .ok (.bool (decide (a = b))) | .ne => .ok (.bool (!(decide (a = b))))
    | .pair => .ok (.pair ⟨.real, a⟩ ⟨.real, b⟩)
    | _ => .error .wrongType := by
  cases op <;> try rfl
  by_cases h : b = 0 <;> simp [Expression.binaryValue, Expression.safeDivideReal, h] <;> rfl

private theorem binaryValue_string (op : BinaryOp) (a b : String) :
    Expression.binaryValue op ⟨.string, a⟩ ⟨.string, b⟩ = match op with
    | .eq => .ok (.bool (a == b)) | .ne => .ok (.bool (!(a == b)))
    | .pair => .ok (.pair ⟨.string, a⟩ ⟨.string, b⟩)
    | _ => .error .wrongType := by
  cases op <;> rfl

/-- Convert a source type only at the boundary of the supported Hoare fragment. -/
private def scalarSort (range : SourceRange) (type : AST.TypeExpr) : CompileM ValueType := do
  let some sort := interpretType type | reject range s!"Unsupported Hoare type: {repr type}"
  unless scalar sort do reject range s!"Unsupported Hoare type: {repr type}"
  return sort

private def addLocal (range : SourceRange) (source : AST.Binding) : CompileM VarDecl := do
  let binding : VarDecl := ⟨source.name, ← scalarSort range source.type⟩
  fresh range binding
  modify fun scope => { scope with locals := scope.locals ++ [binding] }
  return binding

private def expr (e : AST.Expr) (unavailableUnderOld : List String := []) : CompileM TypedExpr := do
  let range := e.range
  -- VerifiedAST also accepts hand-built programs. Check their annotations
  -- against the compiled children before constructing a certificate.
  let result : TypedExpr ← match e with
    | .literal value _ => pure (literal value.toValue)
    | .variable reference _ => do
      let binding ← lookupBinding range reference
      pure ⟨binding.sort, Expression.read reference⟩
    | .ident name _ => reject range s!"Unresolved identifier '{name}'"
    | AST.Expr.quant.forall .. | AST.Expr.quant.exists ..
    | .lambda .. | .let_in .. | .pattern_match .. =>
      reject range "Expression binders are unsupported by Hoare verification"
    | .symbol .. | .apply .. =>
      reject range "Function and constant expressions are unsupported by Hoare verification"
    | .unary op operand _ => do
      let arg ← expr operand unavailableUnderOld
      match op with
      | .not | .neg | .intToNat | .natToInt => pure ()
      | _ => reject range s!"Unsupported unary operator {repr op}"
      let some t := Typing.unaryResult op arg.sort.toTypeExpr |
        reject range s!"Invalid unary operator {repr op} on {repr arg.sort}"
      pure ⟨← scalarSort range t, Expression.unary op arg.eval⟩
    | .binary op left right _ => do
      let a ← expr left unavailableUnderOld
      let b ← expr right unavailableUnderOld
      match op with
      | .add | .sub | .mul | .lt | .le | .gt | .ge | .eq | .ne
      | .and | .or | .implies | .iff => pure ()
      | .div | .mod =>
        match a.sort with
        | .nat | .real => pure ()
        | _ => reject range "Unsupported division or modulus"
      | _ => reject range s!"Unsupported binary operator {repr op}"
      let some t := Typing.binaryResult op a.sort.toTypeExpr b.sort.toTypeExpr |
        reject range s!"Invalid binary operator {repr op} on {repr a.sort} and {repr b.sort}"
      pure ⟨← scalarSort range t, Expression.binary op a.eval b.eval⟩
    | .ternary .. | .seqLiteral .. =>
      reject range "Collection expressions are unsupported by Hoare verification"
    | .optionNone .. =>
      reject range "Option expressions are unsupported by Hoare verification"
    | .conditional guard yes no _ => do
      let cond ← (← expr guard unavailableUnderOld).expect .bool range
      let a ← expr yes unavailableUnderOld
      let b ← (← expr no unavailableUnderOld).expect a.sort range
      pure ⟨a.sort, Expression.conditional cond a.eval b⟩
    | .old operand _ => do
      let a ← withScope do
        modify fun scope => { scope with globals := Typing.globalsUnderOld VarDecl.name scope.globals unavailableUnderOld }
        expr operand []
      pure ⟨a.sort, Expression.old a.eval⟩
  if let some t := e.type? then
    let _ ← result.expect (← scalarSort range t) range
  return result
termination_by structural e

private def boolean (e : AST.Expr) (unavailableUnderOld : List String := []) : CompileM Expression := do
  (← expr e unavailableUnderOld).expect .bool e.range

private def guardExpr : Option AST.Expr → CompileM (Option Expression)
  | some e => some <$> boolean e
  | none => pure none

private def measureExpr : Option AST.Expr → CompileM (Option Expression)
  | none => pure none
  | some e => some <$> (do (← expr e).expect .int e.range)

/-- Read source clause conditions in their declared order. -/
@[cbv_opaque] def clausesHold (clauses : List (Clause Expression)) (s : State) : Prop :=
  match clauses with
  | [] => True
  | c :: rest => Obligation c.label (Holds c.condition s) ∧ clausesHold rest s

private def invariants (clauses : List AST.Invariant) : CompileM (List (Clause Expression)) :=
  clauses.mapM fun clause => do
    return ⟨sourceLabel clause.range clause.label, false, ← boolean clause.condition⟩

private abbrev Writes := List (Variable × ValueType)

private structure Compiled where
  command : Transformer
  writes : Writes := []

private def Compiled.seq (first second : Compiled) : Compiled :=
  ⟨first.command.seq second.command, (first.writes ++ second.writes).eraseDups⟩

private def writable (readOnly : List String) (range : SourceRange) (target : Variable) :
    CompileM (Variable × ValueType) := do
  let binding ← lookupBinding range target
  unless Typing.writeAllowed readOnly (← get).modifies target do
    match target with
    | .local name => reject range s!"Input '{name}' is read-only"
    | .global name => reject range s!"Global '{name}' is not in this procedure's modifies clause"
  return (target, binding.sort)

mutual
  private def stmt (s : AST.Statement) (readOnly : List String) : CompileM Compiled := do
    match s with
    | .initialize binding e source =>
      let rhs ← expr e
      let binding ← addLocal source.range binding
      return ⟨.step (Transformer.initState binding (← rhs.expect binding.sort source.range)), []⟩
    | .declare binding source =>
      let binding ← addLocal source.range binding
      return ⟨.arbitrary (fun (value : binding.sort.Carrier) =>
        .step (Transformer.initState binding (fun _ => .ok ⟨binding.sort, value⟩))), []⟩
    | .assign target e source =>
      let target ← writable readOnly source.range target
      let rhs ← (← expr e).expect target.2 source.range
      return ⟨.step (Transformer.assignState target.1 rhs), [target]⟩
    | .havoc target source =>
      let target ← writable readOnly source.range target
      let command := Transformer.arbitrary fun (value : target.2.Carrier) =>
        .step (Transformer.assignState target.1 (fun _ => .ok ⟨target.2, value⟩))
      return ⟨command, [target]⟩
    | .assert e label source =>
      unless source.attributes.isEmpty do
        reject source.range "Assertion metadata is unsupported by Hoare verification"
      return ⟨.assertion (sourceLabel source.range label) (← boolean e), []⟩
    | .assume e _ _ =>
      return ⟨.assumption (← boolean e), []⟩
    | .branch guard yes no _ =>
      let guard ← guardExpr guard
      let yes ← block yes readOnly
      let no ← if no.isEmpty then pure { command := .skip } else block no readOnly
      return ⟨.branch guard yes.command no.command, (yes.writes ++ no.writes).eraseDups⟩
    | .loop guard body spec _ =>
      let guard ← guardExpr guard
      let measure ← measureExpr spec.decreases
      let invariant := clausesHold (← invariants spec.invariants)
      let body ← block body readOnly
      return ⟨.loop body.writes guard invariant measure body.command, body.writes⟩
    | .block body name source =>
      let compiled ← withScope do
        if (← get).labels.contains name then
          reject source.range s!"Block label '{name}' shadows an enclosing label"
        modify fun scope => { scope with labels := name :: scope.labels }
        block body readOnly
      return { compiled with command := .block name compiled.command }
    | .exit name source =>
      unless (← get).labels.contains name do reject source.range s!"Unbound exit label '{name}'"
      return ⟨.exit name, []⟩
    | .call _ _ _ source => reject source.range "Procedure calls are unsupported by Hoare verification"
    | .choose _ _ _ source => reject source.range "Constrained choice is unsupported by Hoare verification"
    | .cover _ _ source => reject source.range "Cover statements are unsupported by Hoare verification"
  termination_by 2 * sizeOf s

  private def stmts (ss : List AST.Statement) (readOnly : List String) :
      CompileM Compiled := do
    match ss with
    | [] => return { command := .skip }
    | [s] => stmt s readOnly
    | s :: next :: rest =>
      let first ← stmt s readOnly
      return first.seq (← stmts (next :: rest) readOnly)
  termination_by 2 * sizeOf ss

  private def block (statements : List AST.Statement) (readOnly : List String) : CompileM Compiled :=
    withScope do
      let outer := (← get).locals
      let body ← stmts statements readOnly
      let writes := body.writes.filter fun (slot, _) => match slot with
        | .global _ => true
        | .local name => (findBinding name outer).isSome
      return ⟨.scope body.command, writes⟩
  termination_by 2 * sizeOf statements + 1
end

private def contract (specification : List AST.SpecClause) (inputs : List VarDecl) :
    CompileM (Contract Expression) := do
  let mut modifies := []
  for element in specification do
    if let .modifies names range := element then
      for name in names do
        if (findBinding name (← get).globals).isNone then
          reject range s!"Unknown modified global '{name}'"
        unless modifies.contains name do
          modifies := modifies ++ [name]
  modify fun scope => { scope with modifies }
  let mut result : Contract Expression := { modifies }
  for element in specification do
    match element with
    | .requires e label free range =>
      let condition ← withScope do
        modify fun scope => { scope with locals := inputs }
        boolean e modifies
      result := { result with requires := result.requires ++
        [⟨sourceLabel range label, free, condition⟩] }
    | .ensures e label free range =>
      let condition ← boolean e
      result := { result with ensures := result.ensures ++
        [⟨sourceLabel range label, free, condition⟩] }
    | .modifies .. => pure ()
  return result

abbrev Procedure := ProcedureData Expression Transformer
abbrev CompiledProgram := ProgramData Expression Transformer

private def procedure (source : AST.Procedure) : CompileM Procedure :=
  withScope do
    let range := source.source.range
    if source.decreases.isSome then reject range "Procedure decreases is unsupported by Hoare verification"
    if source.opaqueBody then reject range "Opaque procedures are unsupported by Hoare verification"
    unless source.source.attributes.isEmpty do
      reject range "Procedure metadata is unsupported by Hoare verification"
    unless source.typeParams.isEmpty do
      reject range "Polymorphic procedures are unsupported by Hoare verification"
    let inputs ← source.inputs.mapM (addLocal range)
    let outputs ← source.outputs.mapM (addLocal range)
    let specs ← contract source.specs inputs
    let some body := source.body | reject range "Hoare verification requires a procedure body"
    modify fun scope => { scope with labels := [source.name] }
    let compiled ← block body (inputs.map VarDecl.name)
    return ⟨source.name, inputs, outputs, specs, .block source.name compiled.command⟩

private def declaration (compiled : List Procedure) : AST.Command → CompileM (List Procedure)
  | .global binding range => do
    unless compiled.isEmpty do reject range "Declare globals before procedures"
    let binding : VarDecl := ⟨binding.name, ← scalarSort range binding.type⟩
    fresh range binding
    modify fun scope => { scope with globals := scope.globals ++ [binding] }
    return compiled
  | .procedure source => do
    if compiled.any (·.name == source.name) then reject source.source.range "Duplicate procedure name"
    return compiled ++ [← procedure source]
  | .constant _ _ _ _ source | .recursiveFunctions _ source | .typeDeclaration _ _ source
  | .typeAlias _ _ _ _ source | .datatypes _ source | .distinct _ _ source =>
    reject source.range "Unsupported top-level command in Hoare verification"
  | .function fn => reject fn.source.range "Function declarations are unsupported by Hoare verification"
  | .axiom fact | .lemma fact =>
    reject fact.source.range "Axioms and lemmas are unsupported by Hoare verification"
  | .block _ range => reject range "Top-level blocks are unsupported by Hoare verification"

/-- Construct procedure transformers directly from the Boole AST. -/
def compileAST (program : AST.Program) : Except CompileError CompiledProgram :=
  let action : CompileM CompiledProgram := do
    let procedures ← program.commands.foldlM declaration []
    return ⟨(← get).globals, procedures⟩
  action.run' {}

end

end Strata.Boole.Hoare
