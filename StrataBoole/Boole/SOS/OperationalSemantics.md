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
  - Immediate things to add soon: procedure well-formedness and remaining control flow including constrained choice and for-loops
  -

This directory defines source execution and unproved statements relating it to
checked Core. The development is incomplete: missing rules have not been given a
meaning merely by deleting syntax-coverage predicates. There is no second grammar
or family of coverage flags alongside the real Boole AST.

## Files and values

- `../Values.lean`: shared native `ValueType`, `ValueType.Carrier`, `Value`,
  `VarDecl`, and named variable references.
- `../State.lean`: one shared store and runtime state.
- `../Expressions.lean`: mathematical operations and the expression denotation.
- `../Typing.lean`: declarative typing for expressions, blocks, and procedures.
- `Language.lean`: the execution context and operational evaluation relation.
- `TypeSafety.lean`: typing for configurations and the progress and preservation statements.
- `Semantics.lean`: statement configurations, transitions, and observations.
- `Contracts.lean`: partial correctness of procedure bodies under their source contracts.
- `../AST/BooleAST.lean`: the expression, statement, and program syntax.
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
`snapshots` used by `old`. Hoare and SOS share `State.captureEntrySnapshots`,
which records the current values of the globals in a procedure's `modifies`
clause. Ordinary local and global updates preserve entry history.

`State.lookup` and `State.update` take named references: `.local name` or
`.global name`. `State.declare` appends a local. The source frontend
resolves variables against lexical scope before execution.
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

`ExprTyped locals globals expression type` is the shared expression typing judgment.
`BlockTyped` threads the names introduced by declarations through a block.
`ProcedureWellFormed` combines the body, contract, and signature rules.

`Expressions.lean` defines `Expression := State → Except RuntimeError Value`.
`expressionMeaning` walks an `Expr` and applies the shared expression operations.
Expressions contain named references by the time they reach this evaluator.
A future tagless command interpreter can reuse the same expression meanings.

The operational interface is the graph of this shared meaning:

```lean
def EvalExpr (state : State) (expression : Expr) (value : Value)
    (functions : FunctionEnv := fun _ => none) : Prop :=
  expressionMeaningWith functions expression [] state = .ok value
```

Evaluation is atomic relative to statement steps and leaves the state intact.
Statement rules propagate evaluation errors as SOS fault steps. Mathematical
operations may be noncomputable, particularly for reals.

Hoare's compiler validates source syntax and builds the shared expression
functions. It uses `Typing.lean` for primitive operator sorts, fresh names,
write permissions, and the global scope under `old`. Procedure entry uses
the shared mathematical state.

## Steps and observations

`Step before events after` relates two configurations and the events emitted in
one transition. A `Configuration` pairs the current `State` with `Control`.
Control represents a statement, a list of statements, an outcome, or pending
work in a sequence or scope. An inner step passes its updated state back to the
enclosing sequence or scope.

`Step` works directly on Boole statements. An absent `else` is an empty branch
and `*` is a guard without an expression. Each statement rule groups its
possible outcomes after the conditions they share.

Assignment evaluates the right-hand side and writes its value to an existing
store slot. Initialization evaluates its expression and appends the resulting
binding. An uninitialized declaration ranges over the declared type's carrier.
The typing rules govern freshness, assignment sorts, and call destinations.
`havoc` writes any value of its target's current type.
A deterministic guard evaluates a Boolean expression. For `*`, either Boolean is
allowed. A true loop guard schedules a scoped body and then the original loop;
a false guard completes the loop. Loops use no fuel and need no divergence value.
Invariants and decreases annotations are not executed by these rules.

A labeled exit skips the rest of each sequence it leaves. Each scope it crosses
drops its locals, and the matching named block consumes the exit so execution
can resume after that block. The procedure body has an implicit block named for
the procedure.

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
`Progress` permits normal completion, assertion failure, runtime errors, or
another step. `TypeSafety.lean` states progress and preservation for typed
configurations as propositions for future proofs.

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

A native `Procedure` carries its input and output declarations, optional body,
and specifications. The adequacy statement relates a procedure selected from
the converted Boole program to the checked Core procedure. The procedure's
Boole body is already a list of native statements when execution starts.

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

## Procedure calls and function applications

`ExecutionContext.ofProgram` provides procedure lookup and interpretations of
concrete, monomorphic pure functions and defined constants. Function
applications evaluate the arguments in the current state, bind the resulting
values in a fresh local store, and evaluate the function expression there.
A function body sees earlier definitions. Application is first-order and
requires all arguments.

A procedure call relies on source well-formedness for matching parameter
and argument counts and a concrete, monomorphic body. Arguments are
evaluated in the caller's state. Outputs start with the current values of
their destinations. The callee gets its own locals and entry snapshots.

The call rule schedules the preconditions, body, and postconditions within
a scope. The existing scope and sequencing rules run those statements and
propagate a failure with the callee state. Assignments update the current
global store directly. On normal completion the scope keeps that store,
restores the caller's locals and entry snapshots, and copies the explicit
outputs to their destinations.

## Remaining dependencies and pending rules

Source rules use the target Boole AST. The current parser still produces a
generated AST from a grammar that imports Core syntax. The conversion runs
at the frontend boundary, before any source configuration is constructed.

`Adequacy.lean` intentionally mentions Core and imports the actual lowerer/checker.
It is the correspondence boundary and is not imported by source execution rules.
Core's statement SOS uses `Expression.eval`, a mathematical function implemented
via `LExpr.denoteEval`. This differs from Strata's executable fuel-based
`LExpr.eval`; neither is called by Boole's source `EvalExpr` relation.

Opaque and polymorphic calls, recursive and unspecified function
evaluation, constrained choice, for-loops, quantifiers, and
further literal, operator, and type cases are pending. The shared typing rules
require write permissions. The progress and preservation proofs remain open.
There is no source model yet for opaque types or unspecified functions. Core
embedding for Mathlib reals is also pending. `MeetsContract` interprets procedure
specifications over SOS executions. It assumes `requires` at typed entries,
captures entry values of modified globals for `old`, and requires safety and
non-free `ensures` on feasible normal returns. Globals outside `modifies` retain
their entry values on normal return. Hoare soundness against this judgment remains
separate proof work.
