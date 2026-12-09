# Boole small-step operational semantics

Boole’s operational semantics describes the source behavior that contracts specify and lowering to Strata Core should preserve. A step records what remains to execute, how the state changes, and what a check observed.

## Configurations and Steps

A `Configuration` is a pair $\langle c,\sigma\rangle$. The `Control` $c$ describes the remaining computation, and the `State` $\sigma$ holds the values it runs with. The basic judgment is

$$
\Gamma \vdash \langle c,\sigma\rangle \overset{t}{\longrightarrow} \langle c',\sigma'\rangle.
$$

This is `Step`. It relates the pair before a step to the pair after it, with the emitted events $t$ on the arrow. An assignment emits the empty list. An assertion or assumption that evaluates to a Boolean emits a snapshot of the check. [Execution.lean](Execution.lean)

The parameter $\Gamma$ is Boole's `ExecutionContext`. Its `procedure` field looks up a procedure declaration by name. Its `functions` field looks up a pure function or defined constant by name and gives its meaning as a function from argument values to a value or an error. Calls use the first lookup to find a body. Expressions use the second to evaluate a symbol or application. Loading builds the context and `Step` holds it fixed. [Language.lean](Language.lean)

The usual form of $c$ is $\mathrm{statements}(P,K)$, with a list of pending statements $P$ and an optional stack of frames $K$. A block frame remembers which locals were in scope and what to do after the block. A `returnTo` frame saves the caller's locals, snapshots, output destinations, and remaining work. A pending `exit` keeps the stack so it can find its target. Normal completion is `statements [] none`. A `failure` stops the run. An explicit runtime error is carried by the failure, and a false assertion is recorded in the trace. [Control](Execution.lean)

`Steps` joins zero or more steps into a finite run. The zero-step run keeps the pair unchanged and emits the empty trace. Consecutive steps concatenate their event lists in execution order. A finite prefix may leave work pending. A loop can keep stepping indefinitely, and `havoc` can lead to several different successor configurations. The step judgments use the same configuration-and-rule notation as the IMP lecture notes. [Steps](Execution.lean) · [Cornell CS 4110, Lecture 5](https://www.cs.cornell.edu/courses/cs4110/2024sp/lectures/lecture05.pdf)

## The Boole AST

`Control` holds statements from Boole's target AST. An assignment has a named destination and an expression. Variable references identify local or global slots, and operator nodes contain Boole expressions. [BooleAST.lean](../AST/BooleAST.lean)

The generated parser tree currently represents some names by index and uses separate encodings for operations that share a meaning. The adapter resolves those names and normalizes the nodes before execution, while preserving declarations, contracts, and source information. It reports conversion failures explicitly. A future Boole-owned parser can produce the target AST directly, preserving the interface used by the SOS and Hoare. [AST guide](../AST/README.md) · [ASTAdapter.lean](../AST/ASTAdapter.lean)

## State and expression evaluation

A `Value` pairs a Boole type code with a value of the corresponding Lean carrier. For example, `Value.int 5` contains the Boole type code `.int` and the Lean `Int` value 5. Reals use Mathlib’s `Real`. A `VarDecl` records a slot’s name and type, while a `Store` holds its current value. [Values.lean](../Values.lean)

Boole's `State` has three stores, written $\sigma = (G,L,O)$. The first two are `globals` and `locals`. The third, `snapshots`, records the entry values of the globals in the active procedure's `modifies` clauses. An ordinary read or write uses the slot's local or global store. Within `old(e)`, a snapshotted global is read from $O$ first. Other variables retain their ordinary lookup behavior. [State.lean](../State.lean) · [Expression meanings](../Expressions.lean)

For a fixed $\Gamma$, `expressionMeaningWith` gives each expression a read-only meaning. Write $E_\Gamma(e,\sigma)$ for its result.

$$
\begin{aligned}
E_\Gamma(e,\sigma) &= \mathrm{ok}(v)
  && \text{when } e \text{ evaluates to } v, \\
E_\Gamma(e,\sigma) &= \mathrm{error}(r)
  && \text{when evaluation reports } r.
\end{aligned}
$$

`EvalExpr` and `EvalExprError` are these two judgments. A statement uses the result for its entire expression in one step. For example, an assignment of `x + 1` evaluates the addition and writes the result in the same step. Real and natural division by zero produce a runtime error. [Language.lean](Language.lean) · [Expressions.lean](../Expressions.lean)

This read-only boundary lets Hoare use the same states, values, and primitive expression meanings. A future command denotation over the target AST can use them too. The existing `Interpretation/` development uses an earlier interface. Strata Core takes the same approach to expressions. Its statement semantics uses `Expression.eval`, which delegates to `Lambda.LExpr.denoteEval`. [Hoare compiler](../Hoare/Compile.lean) · [Pinned Core expression semantics](https://github.com/strata-org/Strata/blob/f64935eb433c9c099a9aee1091777b9b3fac755f/Strata/Languages/Core/Expressions.lean#L84)

## Statement rules

Write $s :: P$ for the next statement $s$ followed by the remaining statements $P$. Each rule's premises appear above the line and the step they allow appears below it. The rules omit $\Gamma$ on the arrows because the context stays fixed, and elide source locations and check labels.

### Assignment and havoc

The assignment rule requires an existing destination. It evaluates the expression in the original state, writes the resulting value, and advances the pending list. Write $\sigma[x\mapsto v]$ for `State.update` at the named slot $x$.

$$
\frac{
  \mathrm{lookup}_{\sigma}(x)=\mathrm{some}(v_0)
  \qquad E_\Gamma(e,\sigma)=\mathrm{ok}(v)
}{
  \langle\mathrm{statements}((x := e)::P,K),\sigma\rangle
  \overset{[]}{\longrightarrow}
  \langle\mathrm{statements}(P,K),\sigma[x\mapsto v]\rangle
}
$$

The error case has the same slot premise. If the evaluator returns an error, control becomes `failure` with that error and the state stays unchanged. An initialized declaration uses the same evaluate-then-write order to add a local. An uninitialized declaration admits any value of its declared type. [Assignment and declaration rules](Execution.lean)

`havoc` changes the source of the value. The old slot fixes its type, and each value of that type gives a successor.

$$
\frac{\mathrm{lookup}_{\sigma}(x)=\mathrm{some}(v_0)
      \qquad \mathrm{sort}(v)=\mathrm{sort}(v_0)}
{
  \langle\mathrm{statements}(\mathrm{havoc}(x)::P,K),\sigma\rangle
  \overset{[]}{\longrightarrow}
  \langle\mathrm{statements}(P,K),\sigma[x\mapsto v]\rangle
}
$$

### Branches, loops, and block frames

A branch evaluates its guard and makes the chosen arm the pending list. An absent guard, written `*` in the source language, admits either arm. A loop uses the same guard judgment. If it is false, execution proceeds to the following statement. If it is true, the body gets a block frame with the **same loop** waiting after it, so the guard is tested afresh in the next state.

Let $w$ be a loop with guard $g$ and body $B$. Let $F$ be the new unlabeled block frame. It saves the current local names and suspends $w :: P$ above the outer stack $K$.

$$
\frac{\mathrm{EvalGuard}_{\Gamma}(\sigma,g,\mathrm{ok}(\mathrm{true}))}
{
  \langle\mathrm{statements}(w::P,K),\sigma\rangle
  \overset{[]}{\longrightarrow}
  \langle\mathrm{statements}(B,F),\sigma\rangle
}
$$

A guard error stops execution before entering the body. Loop invariants and decreases clauses remain in the AST for verification. [Branch and loop rules](Execution.lean)

At block exit, `leaveFrame` drops the locals introduced inside the block and keeps the current values of slots that existed on entry. A pending labeled exit performs that cleanup as it crosses each frame. At the matching label it resumes the statements after that block. At a `returnTo` frame, an unmatched exit fails because its target is outside the callee. [Block and frame rules](Execution.lean)

### Assertions, assumptions, and traces

A check event contains a `Condition` with the current state, expression, and optional label. In the rules below, $q$ is that snapshot. A true assertion emits an event and continues. A false assertion emits the same kind of event and stops, as shown here.

$$
\frac{E_\Gamma(e,\sigma)=\mathrm{ok}(\mathrm{false})}
{
  \langle\mathrm{statements}(\mathrm{assert}(e)::P,K),\sigma\rangle
  \xrightarrow{[\mathrm{assert}(q)]}
  \langle\mathrm{failure}(\mathrm{none}),\sigma\rangle
}
$$

An assumption emits an event and continues for either Boolean result. If evaluating an assertion or assumption produces an error, the step stops before emitting the check event. [Assertion and assumption rules](Execution.lean)

Suppose `x` starts at 4 and the pending code is `x := x + 1; assert x == 6; x := 0;`. The first step sets `x` to 5 and emits nothing. The second emits the assertion with `x = 5` in its snapshot and stops. The last assignment is never reached. `Steps.assertionFailureTrace` proves that an execution reaching an assertion failure ends its trace with that false check and its state. [Assertion failure theorem](Execution.lean)

Trace validity interprets assumptions in order. An assumption gates the checks **after** it. With an additional `assume x == 6` immediately before the assertion in the example, the raw execution still reaches the failure, but the trace makes it infeasible.

$$
\begin{aligned}
\mathrm{valid}([]) &= \mathrm{True}, \\
\mathrm{valid}(\mathrm{assert}(q)::t) &=
  \mathrm{holds}(q)\land\mathrm{valid}(t), \\
\mathrm{valid}(\mathrm{assume}(q)::t) &=
  \mathrm{holds}(q)\Rightarrow\mathrm{valid}(t).
\end{aligned}
$$

`AssertionSafe` checks validity on every finite prefix. `RuntimeSafe` rules out error outcomes on prefixes whose assumptions all hold. `Safe` combines the two. These properties describe what happens along a run, including runs that never finish. [Trace safety](Execution.lean)

## Initialization and procedure calls

During loading, a `ProgramConfiguration` carries the `ExecutionContext` alongside the control and state. `initialConfig` starts with the program's commands in `loading` control and empty stores and lookups. The entry name and a supplied state are parameters of `ProgramStep`. The supplied state provides values for globals and for the selected procedure's input and output slots, which the loading and entry rules check against their declarations. [Initialization.lean](Initialization.lean)

$$
\begin{aligned}
&\langle\mathrm{loading}(\mathrm{commands}),\sigma_0,\Gamma_0\rangle \\
&\quad\overset{\mathrm{load}}{\Longrightarrow}
   \langle\mathrm{loading}([]),\sigma_G,\Gamma_P\rangle \\
&\quad\overset{\mathrm{enter}}{\longrightarrow}
   \langle\mathrm{execution}(c_p),\sigma_p,\Gamma_P\rangle.
\end{aligned}
$$

Each loading step installs a global or registers a declaration. Function and constant definitions capture the function meanings visible at their declaration. Axioms and datatypes can be present without supplying runtime meanings. After the command list is exhausted, the selected procedure's entry step sets up its locals and snapshots and puts its checked body in `Control.statements` with an empty stack. Thus $\langle c_p,\sigma_p\rangle$ is the first statement configuration. From then on, `ProgramStep.run` delegates to `Step` using $\Gamma_P$. [ProgramStep](Initialization.lean)

The finished lookups make a later-declared procedure available to a call. `ProgramSteps.loadedLookups` proves that startup produces the same procedure and function lookups as `ExecutionContext.ofProgram`. [Loaded lookups theorem](Initialization.lean)

Both entry and nested calls run the checks and body in the order set by `checkedBody`.

| How execution enters a procedure | Before the named body block | After the body block |
| --- | --- | --- |
| Selected verification entry | Assume all `requires` | Assert non-free `ensures` |
| Nested call | Assert non-free `requires` | Assert non-free `ensures` |

A call reads its arguments and output destinations in the caller's state. It starts the callee with fresh locals, the current globals, and a fresh snapshot for `old`. The named body block catches an exit to the procedure's label and continues with the postconditions. After those checks, the `returnTo` frame restores the caller's locals and snapshot, copies the explicit outputs to their destinations, and resumes with the live globals. For example, if the caller entered with `g = 10` and calls after writing 11 to `g`, a callee that modifies `g` sees 11 in `old(g)`. The caller sees 10 in `old(g)` after return. [Checked body, call, and return rules](Execution.lean)

## Typing and contracts

The declarative judgments in `Typing.lean` give the static premises for reasoning about the executable fragment. They describe the type of an expression, the slots and labels in scope, and which writes a procedure may perform. A future typechecker should establish these judgments for accepted programs. `TypeSafety.lean` states the proof obligations that connect them to execution. Progress asks whether a typed configuration can step or has finished. Preservation asks whether stepping maintains agreement between the program's types, the stores, and the stack. [Typing.lean](../Typing.lean) · [TypeSafety.lean](TypeSafety.lean)

`MeetsContract` starts a procedure body from typed states satisfying its preconditions. It requires safety on all runs. Every feasible normal return must establish the checked postconditions and preserve globals outside `modifies`. This is the execution property a sound Hoare derivation can establish. [Contracts.lean](Contracts.lean)

## Adequacy with lowered Core

The adequacy goal compares **each Boole run with a matching run of the lowered, checked Core procedure**. The executions can use different numbers of steps. Their observations and relevant states must agree. For example, a global slot in Boole becomes an extra parameter in Core, with modified globals passed as `inout`. [Adequacy.lean](Adequacy.lean) · [Lowering](../../Verify.lean)

`PrefixCorrespondence` compares finite prefixes. `CompletionCorrespondence` also requires Core to finish normally when Boole does. Given prefix correspondence, the assertion-failure theorem finds the corresponding false assertion in a Core prefix, even though Core's raw assertion step can continue. The full result is still open. Its state relation needs to cover globals and snapshots, and calls need to account for Boole exposing intermediate callee steps while Core's transparent call rule runs the body to completion. Partial operations also require an account of definedness across lowering. [Adequacy goals](Adequacy.lean) · [Pinned Core statement semantics](https://github.com/strata-org/Strata/blob/f64935eb433c9c099a9aee1091777b9b3fac755f/Strata/Languages/Core/StatementSemantics.lean#L164)

## Current scope

- **Execution.** Constrained choice, source for-loops, and coverage statements still need rules. Recursive and unspecified functions can be declared. Their evaluation remains open.
- **Memory.** Variables currently name slots directly. Pointer operations and aliasing would require an environment from names to locations and a store from locations to values, so several references can address the same mutable cell.
- **Proofs.** The declarative rules and proof statements are in place for the current fragment. Typechecker soundness, runtime progress and preservation, Hoare soundness against the SOS, and lowering adequacy remain to be proved.
