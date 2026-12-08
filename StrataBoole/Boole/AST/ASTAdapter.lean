/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Batteries.Data.List.Basic
public import StrataBoole.Boole
public import StrataBoole.Boole.AST.BooleAST
public import StrataDDM.Util.DecimalRat
import all StrataDDM.Util.DecimalRat
import all StrataBoole.Boole.Values

/-! Convert the generated grammar to Boole's source AST. -/

public section
namespace Strata.Boole.AST
open Strata.Boole.Semantics
open StrataDDM

/-- Decode native source types. Named/abstract type interpretation remains future work. -/
@[expose] def sourceSort : Boole.Type → Option ValueType
  | .bool _ => some .bool | .int _ => some .int | .nat _ => some .nat
  | .real _ => some .real | .string _ => some .string | .regex _ => some .regex
  | .bv _ width => match width with
    | .W1 _ => some (.bitvec 1) | .W8 _ => some (.bitvec 8)
    | .W16 _ => some (.bitvec 16) | .W32 _ => some (.bitvec 32)
    | .W64 _ => some (.bitvec 64) | .W128 _ => some (.bitvec 128)
    | _ => none
  | .arrow _ a b => ValueType.arrow <$> sourceSort a <*> sourceSort b
  | .Map _ value key => ValueType.map <$> sourceSort key <*> sourceSort value
  | .Sequence _ element => ValueType.sequence <$> sourceSort element
  | .Set _ element => ValueType.set <$> sourceSort element
  | _ => none
termination_by structural ty => ty

@[cbv_eval] private theorem decimal_toRat (d : StrataDDM.Decimal) :
    d.toRat = if d.exponent < 0 then mkRat d.mantissa (10 ^ d.exponent.natAbs)
      else Rat.ofInt (d.mantissa * 10 ^ d.exponent.natAbs) := rfl

/-- A syntax conversion failure, reported before an execution starts. -/
structure AdapterError where
  range : SourceRange
  message : String
  deriving Repr

/-- Lexical names only. The innermost local occupies index zero. -/
structure ReadScope where
  names : GlobalContext := {}
  locals : List String := []
  globals : List String := []
  recursiveFunctions : List String := []

private def readSort (range : SourceRange) (ty : Boole.Type) : Except AdapterError ValueType :=
  match sourceSort ty with
  | some sort => .ok sort
  | none => .error ⟨range, "Unsupported source type"⟩

private def binary (range : SourceRange) (op : BinaryOp) (sort : Except AdapterError ValueType)
    (left right : Except AdapterError Expr) : Except AdapterError Expr := do
  return .binary op (← sort) (← left) (← right) range

/-- Convert the whole expression and resolve lexical names before execution. -/
def readExpr (scope : ReadScope) : Boole.Expr → Except AdapterError Expr
  | .natToInt range n => .ok (.literal (.int n.val) range)
  | .btrue range => .ok (.literal (.bool true) range)
  | .bfalse range => .ok (.literal (.bool false) range)
  | .strLit range s => .ok (.literal (.string s.val) range)
  | .realLit range d => .ok (.literal (.real d.val.toRat) range)
  | .fracLit range numerator denominator =>
    if denominator.val = 0 then .error ⟨range, "fracLit: denominator must be non-zero"⟩
    else .ok (.literal (.real (mkRat (Int.ofNat numerator.val) denominator.val)) range)
  | .bv1Lit range n => .ok (.literal (.bitvec 1 (BitVec.ofNat 1 n.val)) range)
  | .bv8Lit range n => .ok (.literal (.bitvec 8 (BitVec.ofNat 8 n.val)) range)
  | .bv16Lit range n => .ok (.literal (.bitvec 16 (BitVec.ofNat 16 n.val)) range)
  | .bv32Lit range n => .ok (.literal (.bitvec 32 (BitVec.ofNat 32 n.val)) range)
  | .bv64Lit range n => .ok (.literal (.bitvec 64 (BitVec.ofNat 64 n.val)) range)
  | .bv128Lit range n => .ok (.literal (.bitvec 128 (BitVec.ofNat 128 n.val)) range)
  | .bvar range index => do
    if let some name := scope.locals[index]? then
      return .variable (.local name) range
    let some name := scope.recursiveFunctions[index - scope.locals.length]?
      | throw ⟨range, s!"Unknown local index {index}"⟩
    return .symbol name range
  | .fvar range index => do
    let some (name, kind) := scope.names.vars[index]?
      | throw ⟨range, s!"Unknown global index {index}"⟩
    if scope.globals.contains name then return .variable (.global name) range
    match kind with
    | .expr _ => return .symbol name range
    | _ => throw ⟨range, s!"Unsupported free reference '{name}'"⟩
  | .app range f a | .apply_expr range _ _ f a => do
    return .apply (← readExpr scope f) (← readExpr scope a) range
  | .not range a => do return .unary .not .bool (← readExpr scope a) range
  | .neg_expr range ty a => do return .unary .neg (← readSort range ty) (← readExpr scope a) range
  | .add_expr range ty a b => binary range .add (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .sub_expr range ty a b => binary range .sub (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .mul_expr range ty a b => binary range .mul (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .div_expr range ty a b => binary range .div (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .mod_expr range ty a b => binary range .mod (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .lt range ty a b => binary range .lt (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .le range ty a b => binary range .le (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .gt range ty a b => binary range .gt (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .ge range ty a b => binary range .ge (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .equal range ty a b => binary range .eq (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .not_equal range ty a b => binary range .ne (readSort range ty) (readExpr scope a) (readExpr scope b)
  | .and range a b => binary range .and (.ok .bool) (readExpr scope a) (readExpr scope b)
  | .or range a b => binary range .or (.ok .bool) (readExpr scope a) (readExpr scope b)
  | .implies range a b => binary range .implies (.ok .bool) (readExpr scope a) (readExpr scope b)
  | .equiv range a b => binary range .iff (.ok .bool) (readExpr scope a) (readExpr scope b)
  | .if range ty guard yes no => do
    return .conditional (← readSort range ty) (← readExpr scope guard)
      (← readExpr scope yes) (← readExpr scope no) range
  | .nat_toInt range a => do return .unary .natToInt .nat (← readExpr scope a) range
  | .nat_fromInt range a => do return .unary .intToNat .int (← readExpr scope a) range
  | .nat_add range a b => binary range .add (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_sub range a b => binary range .sub (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_mul range a b => binary range .mul (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_div range a b => binary range .div (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_mod range a b => binary range .mod (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_lt range a b => binary range .lt (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_le range a b => binary range .le (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_gt range a b => binary range .gt (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .nat_ge range a b => binary range .ge (.ok .nat) (readExpr scope a) (readExpr scope b)
  | .unaryArithReal range (.real_neg _) a => do return .unary .neg .real (← readExpr scope a) range
  | .binaryArithBasicReal range f a b =>
    let op := match f with | .real_add _ => BinaryOp.add | .real_sub _ => .sub | .real_mul _ => .mul
    binary range op (.ok .real) (readExpr scope a) (readExpr scope b)
  | .binaryArithDivModReal range (.real_div _) a b =>
    binary range .div (.ok .real) (readExpr scope a) (readExpr scope b)
  | .binaryCmpBaseReal range f a b =>
    let op := match f with
      | .real_lt _ => BinaryOp.lt | .real_le _ => .le | .real_gt _ => .gt | .real_ge _ => .ge
    binary range op (.ok .real) (readExpr scope a) (readExpr scope b)
  | .old range ty a => do return .old (← readSort range ty) (← readExpr scope a) range
  | expr => .error ⟨expr.toAst.ann, "Unsupported source expression"⟩
termination_by structural expr => expr

private def readTarget (scope : ReadScope) (range : SourceRange) (name : String) :
    Except AdapterError Variable :=
  if scope.locals.contains name then .ok (.local name)
  else if scope.globals.contains name then .ok (.global name)
  else .error ⟨range, s!"Unknown assignment target '{name}'"⟩

private def readLabel (label : Option (BooleDDM.Label SourceRange)) : Option String :=
  label.map fun | .label _ name => name.val

private def readGuard (scope : ReadScope) :
    BooleDDM.ExprOrNondet SourceRange → Except AdapterError (Option Expr)
  | .condDet _ expr => some <$> readExpr scope expr
  | .condNondet _ => pure none

private def readMeasure (scope : ReadScope) :
    Option (BooleDDM.Measure SourceRange) → Except AdapterError (Option Expr)
  | none => pure none
  | some (.measure_mk _ expr) => some <$> readExpr scope expr

private def readInvariants (scope : ReadScope) :
    BooleDDM.Invariants SourceRange → Except AdapterError (List Invariant)
  | .nilInvariants _ => pure []
  | .consInvariants range label expr rest => do
    return ⟨readLabel label.val, ← readExpr scope expr, range⟩ :: (← readInvariants scope rest)

private def readAttributeKey :
    BooleDDM.MetadataAnnKey SourceRange → Option String × String
  | .mdAnnKeyBare _ name => (none, name.val)
  | .mdAnnKeyPrefixed _ qualifier name => (some qualifier.val, name.val)

private def readAttribute (scope : ReadScope) :
    BooleDDM.MetadataAnnEntry SourceRange → Except AdapterError Attribute
  | .mdAnnFlag range key =>
    let (qualifier, name) := readAttributeKey key
    pure ⟨qualifier, name, none, range⟩
  | .mdAnnKV range key value => do
    let (qualifier, name) := readAttributeKey key
    let value ← match value with
      | .mdAnnValStr _ s => pure (.text s.val)
      | .mdAnnValExpr _ e => AttributeValue.expression <$> readExpr scope e
    return ⟨qualifier, name, some value, range⟩

private def readSource (scope : ReadScope) (range : SourceRange)
    (annotations : Option (BooleDDM.MetadataAnn SourceRange) := none) :
    Except AdapterError SourceInfo := do
  let attributes ← match annotations with
    | none => pure []
    | some (.mdAnn _ entries) => entries.val.toList.mapM (readAttribute scope)
  return ⟨range, attributes⟩

private def readBinding (binding : BooleDDM.Bind SourceRange) : Except AdapterError VarDecl :=
  match binding with
  | .bind_mk range name types type => do
    if types.val.isSome then throw ⟨range, "Polymorphic variable bindings are unsupported"⟩
    return ⟨name.val, ← readSort range type⟩

private def readMonoBinding : BooleDDM.MonoBind SourceRange → Except AdapterError VarDecl
  | .mono_bind_mk range name type => do return ⟨name.val, ← readSort range type⟩

private def readLocalBinding (scope : ReadScope) (range : SourceRange) (binding : VarDecl) :
    Except AdapterError VarDecl :=
  if scope.locals.contains binding.name then
    .error ⟨range, s!"Duplicate local name '{binding.name}'"⟩
  else .ok binding

private def readDeclList (range : SourceRange) (scope : ReadScope) :
    BooleDDM.DeclList SourceRange → Except AdapterError (List VarDecl × ReadScope)
  | .declAtom _ source => do
    let binding ← readLocalBinding scope range (← readBinding source)
    return ([binding], { scope with locals := binding.name :: scope.locals })
  | .declPush _ rest source => do
    let (bindings, scope) ← readDeclList range scope rest
    let binding ← readLocalBinding scope range (← readBinding source)
    return (bindings ++ [binding], { scope with locals := binding.name :: scope.locals })

private def readCallArg (scope : ReadScope) :
    BooleDDM.CallArg SourceRange → Except AdapterError Expr
  | .callArgExpr _ expr => readExpr scope expr
  | .callArgOut range _ | .callArgInout range _ =>
    .error ⟨range, "Use Boole returns and modifies for call outputs"⟩

mutual

def readStatement (scope : ReadScope) (stmt : BooleDDM.Statement SourceRange) :
    Except AdapterError Statement := do
  match stmt with
  | .varStatement range ann (.declAtom _ binding) =>
    return .declare (← readLocalBinding scope range (← readBinding binding))
      (← readSource scope range ann.val)
  | .initStatement range ann type name rhs =>
    let binding ← readLocalBinding scope range ⟨name.val, ← readSort range type⟩
    return .initialize binding (← readExpr scope rhs) (← readSource scope range ann.val)
  | .assign range ann _ (.lhsIdent _ name) rhs =>
    return .assign (← readTarget scope range name.val) (← readExpr scope rhs)
      (← readSource scope range ann.val)
  | .assert range ann label expr =>
    return .assert (← readExpr scope expr) (readLabel label.val) (← readSource scope range ann.val)
  | .assume range ann label expr =>
    return .assume (← readExpr scope expr) (readLabel label.val) (← readSource scope range ann.val)
  | .cover range ann label expr =>
    return .cover (← readExpr scope expr) (readLabel label.val) (← readSource scope range ann.val)
  | .if_statement range ann guard yes (.else1 _ no) =>
    return .branch (← readGuard scope guard) (← readBlock scope yes) (← readBlock scope no)
      (← readSource scope range ann.val)
  | .if_statement range ann guard yes (.else0 _) =>
    return .branch (← readGuard scope guard) (← readBlock scope yes) []
      (← readSource scope range ann.val)
  | .while_statement range ann guard measure invariants body =>
    let spec := ⟨← readInvariants scope invariants, ← readMeasure scope measure.val⟩
    return .loop (← readGuard scope guard) (← readBlock scope body) spec (← readSource scope range ann.val)
  | .block_statement range ann label body =>
    return .block (← readBlock scope body) label.val (← readSource scope range ann.val)
  | .boole_call_statement range outputs callee inputs =>
    return .call callee.val (← inputs.val.toList.mapM (readExpr scope))
      (← outputs.val.toList.mapM (fun name => readTarget scope name.ann name.val))
      (← readSource scope range)
  | .call_statement range ann callee inputs =>
    return .call callee.val (← inputs.val.toList.mapM (readCallArg scope)) []
      (← readSource scope range ann.val)
  | .havoc_statement range ann name =>
    return .havoc (← readTarget scope range name.val) (← readSource scope range ann.val)
  | .choose_assign range lhs witness predicate =>
    let witness ← readMonoBinding witness
    let predicate ← readExpr { scope with locals := witness.name :: scope.locals } predicate
    return .choose (← readTarget scope range lhs.val) witness predicate (← readSource scope range)
  | .exit_statement range ann label =>
    return .exit label.val (← readSource scope range ann.val)
  | _ => throw ⟨stmt.toAst.ann, "Unsupported source statement"⟩
termination_by sizeOf stmt
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Declarations extend the remainder of a block, in source order. -/
def readStatements (scope : ReadScope) (stmts : List (BooleDDM.Statement SourceRange)) :
    Except AdapterError (List Statement) := do
  match stmts with
  | [] => return []
  | .varStatement range ann (decls@(.declPush ..)) :: rest =>
    let (bindings, nextScope) ← readDeclList range scope decls
    let source ← readSource scope range ann.val
    return bindings.map (fun binding => .declare binding source) ++ (← readStatements nextScope rest)
  | stmt :: rest =>
    let statement ← readStatement scope stmt
    let nextScope := match statement with
      | .declare binding _ | .initialize binding _ _ =>
        { scope with locals := binding.name :: scope.locals }
      | _ => scope
    return statement :: (← readStatements nextScope rest)
termination_by sizeOf stmts

def readBlock (scope : ReadScope) (block : BooleDDM.Block SourceRange) :
    Except AdapterError (List Statement) :=
  match block with
  | .block _ statements => readStatements scope statements.val.toList
termination_by sizeOf block
decreasing_by
  simp_wf
  cases statements with
  | mk _ statements =>
    cases statements
    simp_all
    omega

end

private def readParameter : BooleDDM.Binding SourceRange → Except AdapterError VarDecl
  | .mkBinding range name (.expr ty) => do return ⟨name.val, ← readSort range ty⟩
  | binding => .error ⟨binding.toAst.ann, "Unsupported Boole input parameter"⟩

private def readParameters : BooleDDM.Bindings SourceRange → Except AdapterError (List VarDecl)
  | .mkBindings _ bindings => bindings.val.toList.mapM readParameter

private def readOutputDeclarations : BooleDDM.MonoDeclList SourceRange → Except AdapterError (List VarDecl)
  | .monoDeclAtom _ binding => do return [← readMonoBinding binding]
  | .monoDeclPush _ rest binding => do
    return (← readOutputDeclarations rest) ++ [← readMonoBinding binding]

private def readTypeParams : BooleDDM.TypeArgs SourceRange → List String
  | .type_args _ args => args.val.toList.map fun | .type_var _ name => name.val

private def readSpecClause (scope : ReadScope) :
    BooleDDM.SpecElt SourceRange → Except AdapterError SpecClause
  | .requires_spec range label free expr => do
    return .requires (← readExpr scope expr) (readLabel label.val) free.val.isSome range
  | .ensures_spec range label free expr => do
    return .ensures (← readExpr scope expr) (readLabel label.val) free.val.isSome range
  | .modifies_spec range globals =>
    pure (.modifies (globals.val.toList.map (·.val)) range)

private def readSpecification (scope : ReadScope) :
    Option (BooleDDM.Spec SourceRange) → Except AdapterError (List SpecClause)
  | none => pure []
  | some (.spec_mk _ clauses) => clauses.val.toList.mapM (readSpecClause scope)

private def readProcedure (scope : ReadScope) (source : SourceInfo) (name : String)
    (types : Option (BooleDDM.TypeArgs SourceRange)) (params : BooleDDM.Bindings SourceRange)
    (returns : Option (BooleDDM.MonoDeclList SourceRange))
    (measure : Option (BooleDDM.Measure SourceRange)) (specs : Option (BooleDDM.Spec SourceRange))
    (body : Option (BooleDDM.Block SourceRange)) (opaqueBody : Bool) :
    Except AdapterError Procedure := do
  let inputs ← readParameters params
  let outputs ← returns.elim (pure []) readOutputDeclarations
  let locals := ((inputs ++ outputs).map VarDecl.name).reverse
  if locals.eraseDups != locals then
    throw ⟨source.range, "Duplicate input or output name"⟩
  let scope := { scope with locals }
  return {
    name, inputs, outputs, source, opaqueBody
    body := ← body.mapM (readBlock scope)
    specs := ← readSpecification scope specs
    decreases := ← readMeasure scope measure
    typeParams := (types.map readTypeParams).getD [] }

private def readType (scope : ReadScope) (parameters : List String) (type : Boole.Type) :
    Except AdapterError TypeExpr := do
  match type with
  | .bvar range index =>
    let some name := parameters.reverse[index]? | throw ⟨range, "Unknown type parameter"⟩
    return .parameter name
  | .tvar _ name => return .parameter name
  | .fvar range index args =>
    let some (name, _) := scope.names.vars[index]? | throw ⟨range, "Unknown type constructor"⟩
    let arguments ← args.toList.attach.mapM fun ⟨arg, present⟩ =>
      have _smaller := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp present)
      readType scope parameters arg
    return .named name arguments.reverse
  | .arrow _ domain codomain =>
    return .arrow (← readType scope parameters domain) (← readType scope parameters codomain)
  | .Map _ value key =>
    return .named "Map" [← readType scope parameters key, ← readType scope parameters value]
  | .Sequence _ element => return .named "Sequence" [← readType scope parameters element]
  | .Set _ element => return .named "Set" [← readType scope parameters element]
  | .pair _ second first =>
    return .named "pair" [← readType scope parameters first, ← readType scope parameters second]
  | .option _ element => return .named "option" [← readType scope parameters element]
  | other => return .builtin (← readSort other.toAst.ann other)
termination_by sizeOf type
decreasing_by
  all_goals simp_wf
  all_goals omega

private def parameterName : BooleDDM.Binding SourceRange → String
  | .mkBinding _ name _ | .outBinding _ name _ | .inoutBinding _ name _ | .casesBinding _ name _ => name.val

private def parameterList : BooleDDM.Bindings SourceRange → List (BooleDDM.Binding SourceRange)
  | .mkBindings _ list => list.val.toList

private def readTypedParameter (scope : ReadScope) (types : List String) :
    BooleDDM.Binding SourceRange → Except AdapterError Parameter
  | .mkBinding _ name (.expr type) => do return ⟨name.val, ← readType scope types type, false⟩
  | .casesBinding _ name (.expr type) => do return ⟨name.val, ← readType scope types type, true⟩
  | parameter => .error ⟨parameter.toAst.ann, "Unsupported parameter mode or kind"⟩

private def readParameterDecls (scope : ReadScope) (types : List String) :
    BooleDDM.DeclList SourceRange → Except AdapterError (List Parameter)
  | .declAtom _ (.bind_mk range name typeParams type) => do
    if typeParams.val.isSome then throw ⟨range, "Unsupported polymorphic term binding"⟩
    return [⟨name.val, ← readType scope types type, false⟩]
  | .declPush _ rest (.bind_mk range name typeParams type) => do
    if typeParams.val.isSome then throw ⟨range, "Unsupported polymorphic term binding"⟩
    return (← readParameterDecls scope types rest) ++ [⟨name.val, ← readType scope types type, false⟩]

private def ReadScope.withParameters (scope : ReadScope) (parameters : List Parameter) : ReadScope :=
  { scope with locals := (parameters.map Parameter.name).reverse ++ scope.locals }

private def readFunctionSignature (scope : ReadScope) (source : SourceInfo) (name : String)
    (types : Option (BooleDDM.TypeArgs SourceRange)) (bindings : BooleDDM.Bindings SourceRange)
    (result : Boole.Type) : Except AdapterError Function := do
  let typeParams := (types.map readTypeParams).getD []
  return {
    name, source, typeParams
    parameters := ← (parameterList bindings).mapM (readTypedParameter scope typeParams)
    result := ← readType scope typeParams result }

private def readFunctionDefinition (scope : ReadScope) (signature : Function)
    (specs : List (BooleDDM.SpecElt SourceRange)) (measure : Option (BooleDDM.Measure SourceRange))
    (body : Boole.Expr) (inlineBody : Bool) : Except AdapterError Function := do
  let scope := scope.withParameters signature.parameters
  return { signature with
    inlineBody
    specs := ← specs.mapM (readSpecClause scope)
    decreases := ← readMeasure scope measure
    body := some (.expression (← readExpr scope body)) }

private def readRecursiveFunction (scope : ReadScope) :
    BooleDDM.RecFnDecl SourceRange → Except AdapterError Function
  | .recfn_decl range name types bindings result specs measure body => do
    let signature ← readFunctionSignature scope ⟨range, []⟩ name.val types.val bindings result
    readFunctionDefinition scope signature specs.val.toList measure.val body false

private def readTrigger (scope : ReadScope) :
    BooleDDM.TriggerGroup SourceRange → Except AdapterError (List Expr)
  | .trigger _ expressions => expressions.val.toList.mapM (readExpr scope)

private def readTriggers (scope : ReadScope) :
    BooleDDM.Triggers SourceRange → Except AdapterError (List (List Expr))
  | .triggersAtom _ group => do return [← readTrigger scope group]
  | .triggersPush _ rest group => do
    return (← readTriggers scope rest) ++ [← readTrigger scope group]

private def readDeclLabel : Option (BooleDDM.DeclLabel SourceRange) → Option String :=
  Option.map fun | .declLabel _ name => name.val

private def readProposition (scope : ReadScope) (source : SourceInfo) (label : Option String)
    (types : List String) (params : Option (BooleDDM.DeclList SourceRange))
    (triggers : Option (BooleDDM.Triggers SourceRange)) (condition : Boole.Expr) :
    Except AdapterError Proposition := do
  let parameters ← params.elim (pure []) (readParameterDecls scope types)
  let scope := scope.withParameters parameters
  return {
    source, label, typeParams := types, parameters
    triggers := ← triggers.elim (pure []) (readTriggers scope)
    condition := ← readExpr scope condition }

private def readDatatypeConstructor (scope : ReadScope) (types : List String) :
    BooleDDM.Constructor SourceRange → Except AdapterError DatatypeConstructor
  | .constructor_mk _ name fields => do
    let bindings := (fields.val.map (·.val.toList)).getD []
    return ⟨name.val, ← bindings.mapM (readTypedParameter scope types)⟩

private def readDatatypeConstructors (scope : ReadScope) (types : List String) :
    BooleDDM.ConstructorList SourceRange → Except AdapterError (List DatatypeConstructor)
  | .constructorListAtom _ ctor => do return [← readDatatypeConstructor scope types ctor]
  | .constructorListPush _ rest ctor => do
    return (← readDatatypeConstructors scope types rest) ++ [← readDatatypeConstructor scope types ctor]

private def readTypeParameterNames (parameters : Option (BooleDDM.Bindings SourceRange)) :
    List String :=
  ((parameters.map parameterList).getD []).map parameterName

private def readDatatype (scope : ReadScope) :
    BooleDDM.DatatypeDecl SourceRange → Except AdapterError Datatype
  | .datatype_decl _ name parameters ctors => do
    let typeParams := readTypeParameterNames parameters.val
    return ⟨name.val, typeParams, ← readDatatypeConstructors scope typeParams ctors⟩

private def readCommand (scope : ReadScope) (command : BooleDDM.Command SourceRange) :
    Except AdapterError Command := do
  match command with
  | .command_var range binding => return .global (← readBinding binding) range
  | .boole_procedure range name types inputs outputs decreases specs body =>
    return .procedure (← readProcedure scope (← readSource scope range) name.val types.val
      inputs outputs.val decreases.val specs.val body.val false)
  | .command_procedure range ann name types inputs specs opaqueMark body =>
    return .procedure (← readProcedure scope (← readSource scope range ann.val) name.val types.val
      inputs none none specs.val body.val opaqueMark.val.isSome)
  | .command_constdecl range ann name type =>
    return .constant name.val (← readType scope [] type) none false (← readSource scope range ann.val)
  | .command_constdef range ann name type value inlineMark =>
    return .constant name.val (← readType scope [] type) (some (← readExpr scope value))
      inlineMark.val.isSome (← readSource scope range ann.val)
  | .command_fndecl range ann name types bindings result =>
    return .function (← readFunctionSignature scope (← readSource scope range ann.val)
      name.val types.val bindings result)
  | .command_fndef range ann name types bindings result specs body inlineMark =>
    let signature ← readFunctionSignature scope (← readSource scope range ann.val)
      name.val types.val bindings result
    return .function (← readFunctionDefinition scope signature specs.val.toList none body inlineMark.val.isSome)
  | .command_choosefndef range name types bindings result witness predicate =>
    let signature ← readFunctionSignature scope (← readSource scope range) name.val types.val bindings result
    let .mono_bind_mk _ name type := witness
    let witness : Parameter := ⟨name.val, ← readType scope signature.typeParams type, false⟩
    let predicate ← readExpr (scope.withParameters (signature.parameters ++ [witness])) predicate
    return .function { signature with body := some (.choice witness predicate) }
  | .command_recfndefs range ann declarations =>
    let (functions, _) ← declarations.val.toList.foldlM (init := ([], scope))
      fun (functions, scope) declaration => do
        let function ← readRecursiveFunction scope declaration
        return (functions ++ [function],
          { scope with recursiveFunctions := function.name :: scope.recursiveFunctions })
    return .recursiveFunctions functions (← readSource scope range ann.val)
  | .command_typedecl range ann name parameters =>
    return .typeDeclaration name.val (readTypeParameterNames parameters.val)
      (← readSource scope range ann.val)
  | .command_typesynonym range ann name parameters types rhs =>
    let parameters := readTypeParameterNames parameters.val
    let typeParams := (types.val.map readTypeParams).getD []
    return .typeAlias name.val parameters typeParams (← readType scope parameters rhs)
      (← readSource scope range ann.val)
  | .command_datatypes range ann types =>
    return .datatypes (← types.val.toList.mapM (readDatatype scope)) (← readSource scope range ann.val)
  | .command_axiom range ann label condition =>
    return .axiom (← readProposition scope (← readSource scope range ann.val)
      (readLabel label.val) [] none none condition)
  | .command_axiom_params range ann label params triggers condition =>
    return .axiom (← readProposition scope (← readSource scope range ann.val)
      (readDeclLabel label.val) [] (some params) triggers.val condition)
  | .command_lemma range ann label condition =>
    return .lemma (← readProposition scope (← readSource scope range ann.val)
      (readLabel label.val) [] none none condition)
  | .command_lemma_params range ann label types params triggers condition =>
    return .lemma (← readProposition scope (← readSource scope range ann.val)
      (readDeclLabel label.val) ((types.val.map readTypeParams).getD []) (some params)
      triggers.val condition)
  | .command_lemma_targs range ann label types condition =>
    return .lemma (← readProposition scope (← readSource scope range ann.val)
      (readDeclLabel label.val) (readTypeParams types) none none condition)
  | .command_distinct range ann label expressions =>
    return .distinct (← expressions.val.toList.mapM (readExpr scope)) (readLabel label.val)
      (← readSource scope range ann.val)
  | .command_block range body => return .block (← readBlock scope body) range
  | .command_cfg_procedure range .. => throw ⟨range, "CFG procedures are unsupported in Boole"⟩

/-- Resolve all bodies against the global names of this program. -/
def readProgram (program : Boole.Program) (names : GlobalContext) : Except AdapterError Program := do
  let .prog range commands := program
  let commands := commands.val.toList
  let globals := commands.filterMap fun
    | .command_var _ (.bind_mk _ name _ _) => some name.val
    | _ => none
  return ⟨← commands.mapM (readCommand { names, globals }), range⟩

end Strata.Boole.AST
