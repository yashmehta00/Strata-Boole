/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataBoole.Boole.Typing

/-! Draft name resolution and expression type inference for the DDM adapter.
The adapter already decodes indexed references and assignment targets.
Here we check expression names in lexical scope and record their result types.
The remaining program checks are specified in Typing. -/

public section
namespace Strata.Boole.AST
open StrataDDM (SourceRange)
open Strata.Boole.Typing

structure ResolutionError where
  range : SourceRange
  message : String
  deriving Repr

/-- Nearest local first. Globals and symbols are looked up by declaration name. -/
structure ExprScope where
  locals : List Binding := []
  globals : List Binding := []
  commands : List Command := []

abbrev Check := Except ResolutionError

private def ExprScope.push (s : ExprScope) (bs : List Binding) : ExprScope :=
  { s with locals := bs.reverse ++ s.locals }

private def parameters (ps : List Parameter) : List Binding :=
  ps.map fun p => ⟨p.name, p.type⟩

private def arrow (ps : List Parameter) (result : TypeExpr) : TypeExpr :=
  (ps.map Parameter.type).foldr TypeExpr.arrow result

private def signature (cs : List Command) (name : String) : Option (List String × TypeExpr) :=
  cs.findSome? fun
    | .constant n t .. => if name == n then some ([], t) else none
    | .function f => if name == f.name then some (f.typeParams, arrow f.parameters f.result) else none
    | .recursiveFunctions fs _ => (fs.find? (·.name == name)).map fun f => (f.typeParams, arrow f.parameters f.result)
    | .datatypes ds _ => ds.findSome? fun d =>
        (d.constructors.find? (·.name == name)).map fun c =>
          (d.typeParams, arrow c.fields (.named d.name (d.typeParams.map TypeExpr.parameter)))
    | _ => none

private def ExprInfo.typed (i : ExprInfo) (t : TypeExpr) : ExprInfo :=
  { range := i.range, type? := some t }

private def resolveVariable (s : ExprScope) (ref : Variable) (i : ExprInfo) : Check Expr := do
  match ref with
  | .local name =>
    let some b := s.locals.find? (·.name == name)
      | throw ⟨i.range, s!"Unknown local '{name}'"⟩
    return .variable ref (i.typed b.type)
  | .global name =>
    let some b := s.globals.find? (·.name == name) | throw ⟨i.range, s!"Unknown global '{name}'"⟩
    return .variable ref (i.typed b.type)

private def resolveSymbol (s : ExprScope) (name : String) (i : ExprInfo) : Check Expr := do
  let some (_, t) := signature s.commands name | throw ⟨i.range, s!"Unknown identifier '{name}'"⟩
  return .symbol name (i.typed t)

private def resolveName (s : ExprScope) (name : String) (i : ExprInfo) : Check Expr :=
  if s.locals.any (·.name == name) then resolveVariable s (.local name) i
  else if s.globals.any (·.name == name) then resolveVariable s (.global name) i
  else resolveSymbol s name i

/-- A missing type here would indicate an incomplete traversal. -/
def Expr.requireType (e : Expr) : Check TypeExpr :=
  match e.type? with
  | some t => pure t
  | none => throw ⟨e.range, "Missing expression type"⟩

private def expect (e : Expr) (t : TypeExpr) : Check Expr := do
  let actual ← e.requireType
  unless actual == t do throw ⟨e.range, s!"Expected {repr t}, got {repr actual}"⟩
  return e

-- Collect candidate substitutions only for parameters of the callee.
-- Checking each argument against the instantiated domain below also catches
-- conflicting occurrences of a parameter, e.g. f<T>(x : T, y : T).
mutual
private def candidates (params : List String) : TypeExpr → TypeExpr → List (String × TypeExpr)
  | .parameter n, t => if params.contains n then [(n, t)] else []
  | .pair a b, .pair x y | .map a b, .map x y | .arrow a b, .arrow x y =>
    candidates params a x ++ candidates params b y
  | .option a, .option x | .sequence a, .sequence x | .set a, .set x => candidates params a x
  | .named _ as, .named _ xs => candidateList params as xs
  | _, _ => []
termination_by structural t _ => t

private def candidateList (params : List String) :
    List TypeExpr → List TypeExpr → List (String × TypeExpr)
  | a :: as, x :: xs => candidates params a x ++ candidateList params as xs
  | _, _ => []
termination_by structural ts _ => ts
end

private def inferInputs (params : List String) : TypeExpr → List TypeExpr → List (String × TypeExpr)
  | .arrow a b, x :: xs => candidates params a x ++ inferInputs params b xs
  | _, _ => []

private def applyChecked (f x : Expr) (i : ExprInfo) : Check Expr := do
  let .arrow a b ← f.requireType | throw ⟨i.range, "Expected a function"⟩
  return .apply f (← expect x a) (i.typed b)

/-- Rebuild just the callee spine from the declared signature. Starting from
the declaration avoids capturing a caller's type parameter with the same name. -/
private def specialize (s : ExprScope) (f : Expr) (inputs : List TypeExpr) : Check Expr := do
  match f with
  | .symbol name i =>
    let some (params, t) := signature s.commands name | throw ⟨i.range, "Unknown callee"⟩
    return .symbol name (i.typed (instantiate (inferInputs params t inputs) t))
  | .apply g x i => applyChecked (← specialize s g ((← x.requireType) :: inputs)) x i
  | _ => return f

private def checkBinders (bs : List Binding) (i : ExprInfo) : Check Unit := do
  if bs.isEmpty then throw ⟨i.range, "Empty binder group"⟩
  unless (bs.map Binding.name).Nodup do throw ⟨i.range, "Duplicate binder"⟩

private def getDatatype (s : ExprScope) (name : String) : Option Datatype :=
  s.commands.findSome? fun
    | .datatypes ds _ => ds.find? (·.name == name)
    | _ => none

mutual

private def checkPattern (s : ExprScope) (r : SourceRange) (p : Pattern) (t : TypeExpr) :
    Check Unit := do
  match p, t with
  | .wildcard, _ | .none, .option _ => pure ()
  | .bind b, _ =>
    unless b.type == t do throw ⟨r, s!"Incorrect type for pattern variable '{b.name}'"⟩
  | .some x, .option a => checkPattern s r x a
  | .pair x y, .pair a b => checkPattern s r x a; checkPattern s r y b
  | .ctor name ps, .named ty args =>
    let some dt := getDatatype s ty | throw ⟨r, s!"Unknown datatype '{ty}'"⟩
    let some c := dt.constructors.find? (·.name == name)
      | throw ⟨r, s!"Unknown constructor '{name}' for '{ty}'"⟩
    unless dt.typeParams.length == args.length do throw ⟨r, "Wrong number of type arguments"⟩
    checkFields s r ps (fieldTypes dt args c)
  | _, _ => throw ⟨r, s!"Pattern incompatible with {repr t}"⟩
termination_by structural p

private def checkFields (s : ExprScope) (r : SourceRange) (ps : List Pattern)
    (ts : List TypeExpr) : Check Unit := do
  match ps, ts with
  | [], [] => pure ()
  | p :: rest, t :: types => checkPattern s r p t; checkFields s r rest types
  | _, _ => throw ⟨r, "Wrong number of constructor fields"⟩
termination_by structural ps

end

private def covered (s : ExprScope) (t : TypeExpr) (ps : List Pattern) : Bool :=
  ps.any irrefutable || match t with
  | .option _ =>
    ps.any (fun | .none => true | _ => false) &&
    ps.any (fun | .some p => irrefutable p | _ => false)
  | .named ty _ => (getDatatype s ty).any fun dt =>
    dt.constructors.all fun c =>
      ps.any fun | .ctor name args => name == c.name && args.all irrefutable | _ => false
  | _ => false

mutual

/-- Resolve a parsed identifier or recheck an existing reference. Old result
types are discarded, including for already annotated children. -/
def resolveExpr (s : ExprScope) (e : Expr) : Check Expr := do
  match e with
  | .ident name i => resolveName s name i
  | .variable ref i => resolveVariable s ref i
  | .symbol name i => resolveSymbol s name i
  | .literal v i => return .literal v (i.typed (literalSort v))
  | .optionNone t i => return .optionNone t (i.typed (.option t))
  | .seqLiteral t xs i =>
    let xs ← resolveExprs s xs
    for x in xs do discard <| expect x t
    return .seqLiteral t xs (i.typed (.sequence t))
  | .unary op x i =>
    let x ← resolveExpr s x
    let a ← x.requireType
    let some t := unaryResult op a | throw ⟨i.range, s!"Invalid {repr op} on {repr a}"⟩
    return .unary op x (i.typed t)
  | .binary op x y i =>
    let x ← resolveExpr s x
    let y ← resolveExpr s y
    let a ← x.requireType
    let b ← y.requireType
    let some t := binaryResult op a b
      | throw ⟨i.range, s!"Invalid {repr op} on {repr a} and {repr b}"⟩
    return .binary op x y (i.typed t)
  | .ternary op x y z i =>
    let x ← resolveExpr s x
    let y ← resolveExpr s y
    let z ← resolveExpr s z
    let some t := ternaryResult op (← x.requireType) (← y.requireType) (← z.requireType)
      | throw ⟨i.range, s!"Invalid operands for {repr op}"⟩
    return .ternary op x y z (i.typed t)
  | .conditional g a b i =>
    let g ← expect (← resolveExpr s g) .bool
    let a ← resolveExpr s a
    let t ← a.requireType
    return .conditional g a (← expect (← resolveExpr s b) t) (i.typed t)
  | .old x i =>
    let x ← resolveExpr s x
    return .old x (i.typed (← x.requireType))
  | .let_in b x body i =>
    let x ← expect (← resolveExpr s x) b.type
    let body ← expect (← resolveExpr (s.push [b]) body) .bool
    return .let_in b x body (i.typed .bool)
  | .lambda bs body i =>
    checkBinders bs i
    let body ← resolveExpr (s.push bs) body
    return .lambda bs body (i.typed ((bs.map Binding.type).foldr TypeExpr.arrow (← body.requireType)))
  | Expr.quant.forall bs ts body i =>
    checkBinders bs i
    let inner := s.push bs
    return Expr.quant.forall bs (← resolveGroups inner ts)
      (← expect (← resolveExpr inner body) .bool) (i.typed .bool)
  | Expr.quant.exists bs ts body i =>
    checkBinders bs i
    let inner := s.push bs
    return Expr.quant.exists bs (← resolveGroups inner ts)
      (← expect (← resolveExpr inner body) .bool) (i.typed .bool)
  | .apply f x i =>
    let f ← resolveExpr s f
    let x ← resolveExpr s x
    let .arrow domain _ ← f.requireType | throw ⟨i.range, "Expected a function"⟩
    let actual ← x.requireType
    let f ← if domain == actual then pure f else specialize s f [actual]
    applyChecked f x i
  | .pattern_match x arms i =>
    let x ← resolveExpr s x
    let input ← x.requireType
    let arms ← resolveArms s input arms
    let (_, first) :: rest := arms | throw ⟨i.range, "Empty match"⟩
    unless covered s input (arms.map Prod.fst) do throw ⟨i.range, "Non-exhaustive match"⟩
    let result ← first.requireType
    for (_, body) in rest do discard <| expect body result
    return .pattern_match x arms (i.typed result)
termination_by structural e

private def resolveArms (s : ExprScope) (t : TypeExpr) (arms : List (Pattern × Expr)) :
    Check (List (Pattern × Expr)) := do
  match arms with
  | [] => return []
  | (p, body) :: rest =>
    checkPattern s body.range p t
    let bs := p.bindings
    unless (bs.map Binding.name).Nodup do throw ⟨body.range, "Duplicate pattern binding"⟩
    return (p, ← resolveExpr (s.push bs) body) :: (← resolveArms s t rest)
termination_by structural arms

def resolveExprs (s : ExprScope) (xs : List Expr) : Check (List Expr) :=
  match xs with
  | [] => pure []
  | x :: rest => do return (← resolveExpr s x) :: (← resolveExprs s rest)
termination_by structural xs

private def resolveGroups (s : ExprScope) (gs : List (List Expr)) : Check (List (List Expr)) :=
  match gs with
  | [] => pure []
  | g :: rest => do return (← resolveExprs s g) :: (← resolveGroups s rest)
termination_by structural gs

end

private def predicate (s : ExprScope) (e : Expr) : Check Expr := do
  expect (← resolveExpr s e) .bool

private def sourceInfo (s : ExprScope) (info : SourceInfo) : Check SourceInfo := do
  let attributes ← info.attributes.mapM fun a => do
    match a.value with
    | some (.expression e) => return { a with value := some (.expression (← resolveExpr s e)) }
    | _ => return a
  return { info with attributes }

private def specs (s : ExprScope) (clauses : List SpecClause) : Check (List SpecClause) :=
  clauses.mapM fun
    | .requires e l f r => do return .requires (← predicate s e) l f r
    | .ensures e l f r => do return .ensures (← predicate s e) l f r
    | .modifies ns r => pure (.modifies ns r)

mutual

def resolveStatement (s : ExprScope) (stmt : Statement) : Check Statement := do
  match stmt with
  | .declare b i => return .declare b (← sourceInfo s i)
  | .initialize b e i => return .initialize b (← expect (← resolveExpr s e) b.type) (← sourceInfo s i)
  | .assign ref e i =>
    let target ← resolveVariable s ref {range := i.range}
    return .assign ref (← expect (← resolveExpr s e) (← target.requireType)) (← sourceInfo s i)
  | .assert e l i => return .assert (← predicate s e) l (← sourceInfo s i)
  | .assume e l i => return .assume (← predicate s e) l (← sourceInfo s i)
  | .cover e l i => return .cover (← predicate s e) l (← sourceInfo s i)
  | .branch g yes no i =>
    return .branch (← g.mapM (predicate s)) (← resolveBlock s yes) (← resolveBlock s no) (← sourceInfo s i)
  | .loop g body spec i =>
    let invariants ← spec.invariants.mapM fun inv => do
      return { inv with condition := ← predicate s inv.condition }
    let spec := { invariants, decreases := ← spec.decreases.mapM (resolveExpr s) : LoopSpec }
    return .loop (← g.mapM (predicate s)) (← resolveBlock s body) spec (← sourceInfo s i)
  | .block body l i => return .block (← resolveBlock s body) l (← sourceInfo s i)
  | .call proc es outs i => return .call proc (← resolveExprs s es) outs (← sourceInfo s i)
  | .havoc ref i => return .havoc ref (← sourceInfo s i)
  | .choose ref b e i => return .choose ref b (← predicate (s.push [b]) e) (← sourceInfo s i)
  | .exit l i => return .exit l (← sourceInfo s i)
termination_by structural stmt

def resolveBlock (s : ExprScope) (stmts : List Statement) : Check (List Statement) := do
  match stmts with
  | [] => return []
  | stmt :: rest =>
    let stmt ← resolveStatement s stmt
    let next := match stmt with
      | .declare b _ | .initialize b _ _ => s.push [b]
      | _ => s
    return stmt :: (← resolveBlock next rest)
termination_by structural stmts

end

private def resolveFunction (s : ExprScope) (f : Function) : Check Function := do
  let inner := s.push (parameters f.parameters)
  let body ← f.body.mapM fun
    | .expression e => do
      return FunctionBody.expression (← expect (← resolveExpr inner e) f.result)
    | .choice p e => do
      return FunctionBody.choice p (← predicate (inner.push [⟨p.name, p.type⟩]) e)
  return { f with
    body
    specs := ← specs inner f.specs
    source := ← sourceInfo s f.source
    decreases := ← f.decreases.mapM (resolveExpr inner) }

private def resolveProp (s : ExprScope) (p : Proposition) : Check Proposition := do
  let inner := s.push (parameters p.parameters)
  return { p with
    source := ← sourceInfo s p.source
    condition := ← predicate inner p.condition
    triggers := ← resolveGroups inner p.triggers }

private def resolveCommand (s : ExprScope) : Command → Check Command
  | .procedure p => do
    let inner := s.push (p.inputs ++ p.outputs)
    return .procedure { p with
      source := ← sourceInfo s p.source
      specs := ← specs inner p.specs
      decreases := ← p.decreases.mapM (resolveExpr inner)
      body := ← p.body.mapM (resolveBlock inner) }
  | .function f => do return .function (← resolveFunction s f)
  | .recursiveFunctions fs i => do
    return .recursiveFunctions (← fs.mapM (resolveFunction s)) (← sourceInfo s i)
  | .constant n t e inlineValue i => do
    let value ← e.mapM fun x => do expect (← resolveExpr s x) t
    return .constant n t value inlineValue (← sourceInfo s i)
  | .axiom p => do return .axiom (← resolveProp s p)
  | .lemma p => do return .lemma (← resolveProp s p)
  | .distinct es label i => do return .distinct (← resolveExprs s es) label (← sourceInfo s i)
  | .block body r => do return .block (← resolveBlock s body) r
  | .datatypes ds i => do return .datatypes ds (← sourceInfo s i)
  | .typeDeclaration n ps i => do return .typeDeclaration n ps (← sourceInfo s i)
  | .typeAlias n ps ts t i => do return .typeAlias n ps ts t (← sourceInfo s i)
  | .global b r => pure (.global b r)

/-- A program keeps the same shape after name resolution. No external annotation
table is needed to consume its expressions. -/
def Program.resolveNames (p : Program) : Check Program := do
  let s : ExprScope := { globals := p.globals, commands := p.commands }
  return { p with commands := ← p.commands.mapM (resolveCommand s) }

end Strata.Boole.AST
