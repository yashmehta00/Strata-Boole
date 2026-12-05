# Boole small-step operational semantics

## Things to add

- Motivations 
- What this will allow us to prove (adequacy)
- Boole AST (currently an adapter, eventually we will own) - explain this is for greatly enhanced readability and ultimately ownership. We just change the format of the Boole.Expr and Boole.Statement 
- Expression evaluation shared by SOS and denotational as we eval expressions atomically so it's the same across semantics. Also be used by Hoare. Mention that Strata does this too, reusing the denoteExpr for operational semantics.
- Same with our notion of Value and State 
- For Value and State and maybe also ExprEval give a .tex-like formulation of what's going on. Clean textbook type thing to show clearly what the semantics are. 
- Then move to the actual Step relation of one configuration to the next (with the event trace). Follow Cornell and other notes' style. Clearly explain what the Step configuration includes. Potentially introduce this earlier on before moving to the primitives of Expression eval and Values / store themselves, and then going into teh actual function (explaining each step type) afterward
- Write the limitations: Currently we do not handle memory (this would change our store configuratino to include both a variablenames -> loc (in memory) and loc -> value), but this will be important for handling languages with pointer manipulation and such.
  - Immediate things to add soon: supporting globals modification , procedure calls/returns i.e. stepping inside procedures, and other control flow incl. `havoc`, constrained choice, for-loops, ...
  -

This directory defines source execution and unproved statements relating it to
checked Core. The development is incomplete: missing rules have not been given a
meaning merely by deleting syntax-coverage predicates. There is no second grammar
or family of coverage flags alongside the real Boole AST.

## Files and values

- `../Values.lean`: shared native `ValueType`, `ValueType.Carrier`, `Value`, and
`VarDecl` definitions in `Strata.Boole.Semantics`.
- `../State.lean`: one shared store/state and named local/global references.
- `../Expressions.lean`: mathematical operations and the expression denotation.
- `Language.lean`: expression typing and the operational evaluation relation.
- `Semantics.lean`: statement configurations, transitions, and observations.
- `SourceInterface.lean`: views of real source procedure declarations.
- `Adequacy.lean`: the actual frontend pipeline and future correspondence goals.

Built-in meanings are fixed. Integers and Booleans use Lean's types, and reals
use Mathlib's `Real`. The source semantics takes no Core model or factory.
Opaque types or unspecified functions may eventually need a source interpretation;
that should be designed for those features rather than inherited from Core.

A `Value` contains a type code and a payload in its carrier. A `VarDecl` contains
only a name and declared type. Hoare and SOS share these definitions but retain
separate execution and proof rules. Sharing carriers does not establish Hoare
soundness or lowering correctness.

## States and scope

`Store` is an ordered association list of name/value pairs. A single shared
`State` contains current `locals`, current `globals`, and immutable entry
`snapshots` used by `old`. Hoare and SOS import the same definitions, not aliases
for independently defined states. Ordinary local/global updates preserve the
other stores and entry history. This data foundation does not add statement
rules for procedure calls or global lowering to SOS.

`State.lookup` and `State.update` take named references: `.local name` or
`.global name`. `State.declare` appends a local. The shared expression frontend
resolves the current AST's binding indices to names before calling `State.lookup`.
The index convention does not appear in the operational evaluation relation.
`VarDecl.ofEntry` and `State.bindings` forget local payloads. `State.WF` compares
that projection with independent local declarations and requires distinct names.
It imposes no restriction on which native value domains may occur. A complete
global-state typing specification is still future work.

Scope boundaries live in `Control.scope`. Each scope records the names present
on entry. Exiting it removes new locals while retaining current
values of outer bindings. For example, entering with `x = 4`, assigning `x = 5`,
and declaring `temporary = true` leaves `x = 5`. Shadowing is currently rejected
by declaration freshness premises; supporting it needs an explicit binding design.

## Expression judgments

`ExprTyped bindings expression type` is the source typing judgment under
construction. Its inference rules use the shared `readExpr` decoder and cover
the current typing subset, including real literals and real arithmetic.

`Expressions.lean` defines `Expression := State → Except RuntimeError Value` and
pure denotations for constants, reads, unary/binary operations, conditionals, and
`old`. `readExpr` converts the outer node of the generated AST to a `Expr`
view, grouping different spellings of an operation into the same case. Its
child expressions are the original AST subtrees. `expressionMeaning expression names` recurses on those children and applies the shared expression operations.
`names` supplies the DDM context for global references. Local indices are
resolved against the state's binding order before reading by name. A future
tagless command interpreter can use these same read-only expression functions.
The native mathematical operations may be noncomputable, particularly for reals.
Statement rules propagate expression errors as SOS fault steps.

The operational interface is just the graph of this shared meaning:

```lean
def EvalExpr (state : State) (expression : Boole.Expr) (value : Value) : Prop :=
  expressionMeaning expression {} state = .ok value
```

The current statement SOS uses an empty free-name context; threading a program's
global context through its execution rules belongs to the pending global/call
work. The shared evaluator already accepts an explicit context. Failed evaluation
cannot establish `EvalExpr`. Statement transitions continue to use the relation;
they do not implement expression evaluation a second time. Evaluation is atomic
relative to statement steps and does not modify state.

Hoare's static frontend still checks types, name resolution, and contract access
restrictions and constructs the same shared expression functions. There is no
separate Hoare expression evaluator. Procedure-entry helpers remain in
`Hoare/State`; mathematical state and expression operations live in the shared
modules. Sharing them does not prove Hoare soundness against SOS.

## Steps and observations

`Step before events after` relates two configurations and the events emitted in
one transition. A `Configuration` pairs the current `State` with `Control`.
Control represents a statement, a list of statements, an outcome, or pending
work in a sequence or scope. An inner step passes its updated state back to the
enclosing sequence or scope.

`readStatement` exposes the source statement forms used by the step rules.
It recursively decodes source blocks before execution, with a missing `else`
becoming an empty branch and `*` becoming a guard with no expression. Each statement rule groups its possible outcomes after the
conditions they share.

Assignment requires an existing target, an evaluated RHS, and preservation of the
value's type. Initialization requires a fresh name and agreement with the decoded
declared type. An uninitialized declaration admits any value of that type.
A deterministic guard evaluates a Boolean expression. For `*`, either Boolean is
allowed. A true loop guard schedules a scoped body and then the original loop;
a false guard completes the loop. Loops use no fuel and need no divergence value.
Invariants and decreases annotations are not executed by these rules.

Assertions and assumptions first evaluate their Boolean expression. Successful
evaluation emits a `Condition` containing the expression, current state snapshot,
and optional label. A true assertion completes normally. A false assertion
records the expression and label in `Control.assertion_failure`. The configuration
keeps the state at failure. The step that fails drops enclosing sequences and
scopes along with their pending work. Both Boolean values of an assumption allow raw
execution to continue. A false assumption rules out subsequent checks on that
path when interpreting the trace. Expression errors lead to `Control.error`
with an empty event list. `Condition.Holds` means the captured expression
mathematically evaluates to true. Trace validity is ordered:

```text
valid(assert P :: rest) = P holds AND valid(rest)
valid(assume P :: rest) = P holds IMPLIES valid(rest)
```

Thus a later false assumption cannot erase an earlier assertion failure.
`Steps` includes zero steps and every finite prefix, accumulating emitted events.
`AssertionSafe` checks those observations. `RuntimeSafe` excludes error outcomes
on executions whose recorded assumptions hold; `Safe` requires both properties.
`Progress` permits normal completion, assertion failure, runtime errors, or another step. These are
properties to prove, not established theorems.

## Partial division and runtime errors

Evaluated real/natural division by zero returns `.error .divisionByZero`, never a
quotient. Mathlib reals remain the value carrier; their internally total division
is used only after a nonzero check. `Expression.Defined` describes successful
expression evaluation. `Expression.safeDivideReal` exposes a total Lean-level
`Option Real` API: `none` at zero and `some quotient` otherwise. It is not a new
Boole grammar production; an object-language result-returning API can be layered
on it when that language interface is added.

`EvalExprError` is the error graph of `expressionMeaning`. Expression errors in an
initializer, assignment, guard, assertion, or assumption produce an explicit
`Control.error`; sequences and scopes propagate the error without executing
pending statements. A failed assignment leaves the state unchanged. An error
inside an assertion or assumption is not recorded as a false Boolean condition.
Earlier false assumptions exclude later raw error traces through `RuntimeSafe`.

Hoare uses this same partial evaluator: a reachable error makes the verification
condition false. A real-division reduction exposes the obligation `b ≠ 0`.
Conditional expressions evaluate only the selected arm, so a fallback branch
can accept zero inputs without evaluating division. Regression proofs cover
unguarded errors, error propagation, and a verified guarded division procedure.

## Procedure interfaces and Core correspondence

A `Procedure` view holds its name, input/output declarations, and original body.
Header readers decode those fields. `ProcedureDeclaration` relates the view to an
actual AST declaration without checking its body or specifications for coverage.
`ProcedureInProgram` records membership. These views are not a replacement AST.

`CheckedLowering` records successful parsing, lowering, and the actual checker
pipeline. `CoreRuntime` and the partial type/value embeddings occur only in the
bridge. An embedding must succeed to relate values: two failures do not count as
agreement, and an unmapped bound value cannot become an absent Core binding.
State and event relations preserve values, snapshots, labels, and observations.

`ExpressionAgreement` relates a defined source expression and its actual lowering.
The source-definedness premise is necessary for partial operations: a Core value
at zero is not an implementation of the source's error. Transferring absence of
runtime errors from Core verification will require corresponding definedness
checks in lowering. Those checks and their proof remain pending.
`StepCorrespondence` allows one source step to match any finite number of Core
steps. `PrefixCorrespondence` handles all finite source executions, including
unfinished ones; `CompletionCorrespondence` also requires Core completion.
`PrefixCorrespondence.assertionFailure` derives a matching Core prefix ending
with the false assertion event. If the source assumptions hold, the matching
Core trace violates assertion validity. The Core prefix can end in any
configuration.
`AdequacyStatement` packages these obligations and source progress after the real
frontend pipeline. It is an unproved future target. Missing rules, typing results,
and native/Core embeddings must be supplied before it can establish full coverage.
The failure consequence assumes prefix correspondence for the entry configuration.

## Remaining dependencies and pending rules

Source rules use Boole's generated AST. Its grammar currently imports Core's
syntax, including declaration/scope annotations; the source SOS does not use
Core's evaluator, store, model, or transition relation. `bvar`, source ranges, and
AST generation are generic DDM infrastructure. Removing grammar coupling requires
a separate shared-grammar extraction or independent Boole grammar.

`Adequacy.lean` intentionally mentions Core and imports the actual lowerer/checker.
It is the correspondence boundary and is not imported by source execution rules.
Core's statement SOS uses `Expression.eval`, a mathematical function implemented
via `LExpr.denoteEval`. This differs from Strata's executable fuel-based
`LExpr.eval`; neither is called by Boole's source `EvalExpr` relation.

Calls, globals, exits, explicit havoc, constrained choice, for-loops, user
functions, quantifiers, and further literal/operator/type cases are pending.
There is no source model yet for opaque types or unspecified functions. Core
embedding for Mathlib reals is also pending. Contracts are not executed by the
source step rules; Hoare soundness against SOS remains separate proof work.
