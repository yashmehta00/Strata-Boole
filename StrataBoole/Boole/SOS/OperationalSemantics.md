# Reading the Boole SOS

This folder defines execution for an int/bool fragment and states its intended
correspondence with checked Core. **The correspondence is not proved.** The
statements are propositions, with no new axioms or admitted proofs.

Read `Language.lean`, then `Semantics.lean`. `SourceInterface.lean` selects bodies
from real Boole programs. `Adequacy.lean` alone introduces Core semantic types.

```sh
lake build StrataBoole.Boole.SOS.Adequacy
```

## Fixed mathematical meaning, not a source model

The first fragment has no abstract types or uninterpreted functions. It needs
no choice of mathematical interpretation:

```text
int values       = Lean Int
bool values      = Lean Bool
integer addition = Lean integer addition
Boolean negation = Lean Boolean negation
```

There is no source `Runtime`, factory, type-constructor interpretation, or
residual-type-variable valuation. For example:

```text
EvalExpr state expression value
Step before observations after
```

`EvalExpr` does not consult Core or lower the expression to execute it. `Step`
still permits nondeterministic transitions: an uninitialized integer can receive
any integer, and a `*` guard permits either Boolean. This is nondeterminism within
fixed language meaning, not a choice of what integer addition means.

### Mathematical-library policy

Use Lean core's types when they supply the intended mathematical domain, and
Mathlib's established definitions and proof library for domains Lean core does
not supply. In particular, **Boole real values will use Mathlib `Real` (`ℝ`)**,
not rationals as a substitute and not a second construction of the reals.
The existing Hoare real carrier already follows that choice.

Reals remain outside this SOS fragment. Adding them requires extending the source
types/values and operations, and proving their relation to Core's real carrier.
It does not require making real arithmetic configurable by a model.

Body-defined functions should obtain their meaning from source definitions.
An abstract interpretation is appropriate only when Boole explicitly supports
opaque types or uninterpreted functions. Such an interpretation should supply
carriers/typed functions for those declared abstract symbols, with an explicit
condition that their specifications hold. It should not choose builtin meanings.
There is no empty placeholder interpretation in this implementation.

Unresolved type variables are not admitted by the current fragment. Genuine
polymorphism will need an explicit instantiation design; Core's residual-variable
valuation has not become Boole policy.

## Types, values, and changing state

`Strata.Boole.Semantics.Values` is the shared foundation for SOS and Hoare.
`ValueType` names source domains, while `ValueType.Carrier` assigns their native
Lean meanings: `int` maps to `Int`, `bool` to `Bool`, and `real` to Mathlib's
`Real`. A `Value` contains `sort : ValueType` and `data : sort.Carrier`.
The convenient value patterns are:

```text
Value.int 4
Value.bool true
```

The tag lets a single store contain variables of both types. It does not create
another mathematical integer/Boolean domain. No value carries a Core model tag.
The shared universe retains Hoare's other domains, but `TypeInFragment`, source
type readers, expression rules, and well-formed SOS states restrict this SOS to
integers and Booleans. Sharing carriers does not add execution rules for reals.

A `VarDecl` records a declaration, such as `(x, int)`. `State` records current
bindings, such as `(x, Value.int 4)`. `State.WF` checks distinct names and that
names, order, and value types match the declarations, and remain in the fragment. A declaration and a current value
are different information, even though both have a type associated with them.

State uses an ordered list because Boole's AST references locals by binding
position (`bvar 0` is the most recently bound local). Core's lowerer converts
those references to names, so its function-based store needs no binding order.

Assignment updates an existing name and preserves its type. Declaration appends
a fresh binding. On scope exit, updated entry variables survive and new block
locals disappear. A scope frame saves only the entry names; it does not save old
values or roll back assignments. For example, entering with `x = 4`, assigning
`x = 5`, and declaring `temporary = true` leaves `x = 5` after scope exit.


### Why these pieces are separate

There is only one runtime store: `State.locals`. A separate `Store` record would
add no information in this fragment. `VarDecl` belongs to the static context used
by expression typing and procedure interfaces. `ValueType` describes a domain;
`Value` carries an inhabitant of that domain. `Value.sort` is its type field.
`VarDecl.ofEntry` projects a runtime entry to its name and current type;
`State.bindings` applies that projection across the local store. `State.WF`
compares the projection with an independently supplied static context. It does not store a
second copy of the values or run as an extra execution step.

An ordered association list lets one representation serve both variable forms
in the existing AST: expressions read binding positions, while assignments name
their targets. A function from names to values alone would lose binding order;
a separate position-to-name environment would restore it with more bookkeeping.
The current fragment rejects shadowing and duplicate active names. A stack of
bindings or distinct variable identities would need an explicit design if
shadowing is added. References and address aliasing would likewise require
revisiting whether a distinct location store is needed.

This division has close precedents. Isabelle's
[typed IMP](https://isabelle.in.tum.de/library/HOL/HOL-IMP/Types.html) separately
has tagged integer/real values, type codes, a state, a value-to-type function,
and a state-typing predicate. It uses a name-indexed state because its variable
syntax is named. CompCert's
[Clight](https://compcert.org/doc/html/compcert.cfrontend.Clight.html) distinguishes
addressable locals in memory from temporaries that map directly to values. Its
extra memory/environment machinery addresses C features absent here.

### What carries over from the earlier interpretation

The earlier `Interpretation/Runtime.lean` already used an association-list store,
updates that preserve its domain and order, and scope exit that preserves the
current values of outer variables. Those are representation choices useful for
SOS as well; they do not require command denotations.

Its `Interpretation/Types.lean` also paired a type code with a payload in a native
Lean carrier. The shared foundation now uses that carrier-family design, with
Mathlib's `Real` rather than the old interpretation's `Rat`. SOS and Hoare use
exactly the same `ValueType`, `Value`, and `VarDecl` declarations; no conversion
between separate source value universes is needed. Their state records and
execution rules remain distinct and their soundness connection is still future
work. Nothing imports the archived interpreter to obtain these definitions.

## Pure expressions

`UnaryOp` and `BinaryOp` are closed enumerations of source primitives. Their
argument/result types and `apply` functions define fixed native meanings.
For example:

```text
BinaryOp.intAdd.apply (Value.int 4) (Value.int 1) = some (Value.int 5)
BinaryOp.intAdd.apply (Value.int 4) (Value.bool true) = none
```

Equality rules relate a Boolean result to mathematical equality or inequality;
there is no global executable `DecidableEq Value`. This accommodates mathematical
carriers such as reals and functions without changing the int/bool fragment.

The source syntax decoders select these operations from the real Boole AST.
They contain no Core operator names or factory lookup. Typing and evaluation
share those decoders, so there is one table of supported syntax.

`ExprTyped bindings expression type` asks whether an expression is well typed under
the supplied declarations, without concrete variable values. `EvalExpr state
expression value` describes its value in a particular state. Typing checks both
branches of a conditional; evaluation selects one. These judgments are not
redundant.

`ExprInFragment` is derived from `ExprTyped`, not another inductive grammar. It
requires that some int/bool context can type the expression. Typing in the actual
executing context remains a separate condition. Evaluation stays relational,
although the supported pure expressions have deterministic native operations.

## Configurations and statement execution

A state alone cannot say which statement runs next. A `Config` contains that
work and its control-flow context:

| Case | Purpose | Core counterpart |
|---|---|---|
| `statement` | Execute one source AST statement | `Config.stmt` |
| `statements` | Begin an ordered statement list | `Config.stmts` |
| `terminal` | This computation has finished | `Config.terminal` |
| `scope` | Finish an inner computation and remove its locals | `Config.block` |
| `seq` | Finish an inner computation, then execute the rest | `Config.seq` |

Exits/calls are not supported, so no unused exit labels or call environment are
carried. `Step` includes ordinary statement rules and silent scope/sequence
bookkeeping. `Steps` connects arbitrarily many transitions and appends their
observations chronologically. There is no fuel bound or fabricated terminal
value for an infinite loop.

For `x := x + 1; assert x == 5`, starting with `x = 4`:

```text
start the list
→ run the assignment while remembering the assertion
→ evaluate x + 1 to Value.int 5 and update x
→ resume the remaining list
→ record the assertion with the snapshot x = 5
→ finish the list
```

A true loop guard schedules a scoped body followed by the original loop. A false
guard finishes the loop. Invariants/measures are proof annotations, not executed
checks in this SOS, matching Core's statement execution.

## Assertions and assumptions

A `Condition` captures an expression, its state snapshot, and optional explicit
label. Later updates must not change the meaning of that earlier check. `Event`
distinguishes assertions from assumptions; `Trace` is an alias for a list.

Like Core, raw steps record these events and continue. The logical reading is:

```text
valid(assert P :: rest) = P holds AND valid(rest)
valid(assume P :: rest) = P holds IMPLIES valid(rest)
```

Thus `assert false; assume false` has a violation before the assumption, while
`assume false; assert false` has an excluded suffix. `AssertionSafe` requires
valid observations on every finite prefix, even before a continuing loop.
`Progress` is the unproved claim that reachable configurations finish or have
a successor. Neither property definition establishes a program correctness result.

## Source views and the Core bridge

`Procedure` holds only the source name, bindings, and original body. Header readers
extract these fields; `ProcedureDeclaration` ties the view to a real declaration
and supported body. `ProgramInFragment` prevents ignoring unsupported globals,
functions, axioms, or other declarations.

`CheckedLowering` records successful parsing, unchecked lowering, and the actual
checking pipeline. The unchecked program is retained for the checker-erasure
statement; the headline target is the checked program.

**Core's model appears only on the bridge side.** `CoreRuntime` abbreviates its
`Lambda.ModeledFactory`. That bundle includes a factory, a consistent mathematical
model, and a residual-type-variable valuation. Those are Core evaluation
parameters, not arguments to Boole evaluation or transitions.

`coreSort` and `toCoreValue` are partial: they return `some` only for integers
and Booleans, and `none` for unsupported shared domains. `ValuesRelated` requires
a successful embedding. No two evaluation failures count as corresponding values.
Within the fragment, payloads are preserved while adding Core's tags:

```text
Value.int n  ↦ some (SemValue.ofInt coreRuntime.model.tcInterp n)
Value.bool b ↦ some (SemValue.ofBool coreRuntime.model.tcInterp b)
```

`StoresRelated` requires every bound source value to embed successfully into
the corresponding Core binding; unbound source names correspond to absent Core
bindings. Unsupported source values cannot disappear as absent Core bindings. `EnvsRelated` also checks
which Core runtime is used. Event relations compare kinds, snapshots, explicit
labels, and source/Core expression results using this embedding.

`ExpressionAgreement` is stated for the existing expression lowerer, with native
source evaluation on one side and Core evaluation on the other. It must be
proved using agreement of Core's consistent builtin interpretation with Lean's
fixed operations. No assumed primitive-agreement theorem is inserted.

`AdequacyStatement` says every typed source entry, after successful checking,
can be matched against the real checked Core body under every consistent Core
runtime for that body. Finite prefixes preserve observations and corresponding
current states. Source completion can be matched by Core completion with related
values. Source progress is included separately.

`StepCorrespondence` is a possible proof ingredient about a candidate machine
relation. Using it will also require initialization, state agreement, and
completion arguments. Neither it nor the headline statement is proved.

### Remaining Core dependencies

The source value foundation imports Mathlib, not Core. `Language.lean`,
`Semantics.lean`, and `SourceInterface.lean` do not use Core value domains,
evaluators, stores, models, or transitions. They do depend transitively on Core's
grammar: `Boole.lean` generates the AST from `Grammar.lean`, which imports Core's
DDM grammar and says `import Core` in the dialect. The resulting constructors
are Boole AST constructors; SOS assigns their meaning independently. Binding
indices, source ranges, and AST utilities are shared DDM infrastructure, not
Core execution semantics.

Removing that grammar dependency requires either extracting a neutral shared
grammar of expressions/types/bindings and making both dialects import it, or
making Boole's grammar self-contained. Prefer the shared syntax layer where
syntax is genuinely common. This is a grammar/generator migration with parser,
quotation, and lowering compatibility checks, not an SOS-only import edit. Do
not introduce a second executable AST and an unproved decoder just to hide the
current dependency.

`Adequacy.lean` intentionally imports the actual lowerer/checker and Core SOS.
Its Core-specific dependencies are `CoreRuntime`, semantic values and sorts,
stores/environments, events/traces, program/procedure types, and configurations
and finite-step relations. Those belong at the bridge boundary: an adequacy
statement about Core must mention Core. Keep source modules independent of this
file; if a stricter folder boundary is wanted, move it to a dedicated lowering
correctness folder without changing the source definitions. Core's Hoare gates
and `contractTriple` are not part of this draft's source semantics or goal.

## Complete datatype/judgment inventory

| Declaration | Role |
|---|---|
| `ValueType`, `ValueType.Carrier` | Shared source domains and their native Lean carriers |
| `Value` | A shared type code and payload in its native carrier |
| `VarDecl` | A shared static name/type declaration |
| `State` | Ordered current bindings |
| `UnaryOp`, `BinaryOp` | Closed source primitives with fixed meanings |
| `ExprTyped` | Declarative source expression typing |
| `EvalExpr` | Source expression evaluation |
| `StatementInFragment` | The supported-statement boundary |
| `Condition` | A captured check and its state |
| `Event` | Assertion versus assumption |
| `Config` | Current work, pending work, and scopes |
| `Step`, `Steps` | One transition and finite transition sequences |
| `Procedure` | The source entry interface and original body |
| `ProcedureDeclaration` | Connection to a real supported declaration |
| `CheckedLowering` | Evidence connecting the three frontend stages |

The added source value/type and operation tags replace imported Core semantic
representations; they do not add configurable mathematical worlds. List, block,
and statement aliases do not introduce replacement program syntax.

The fragment still excludes calls, globals, exits, `havoc`, constrained choice,
`for`, user functions, quantifiers, non-scalar types, naturals, reals, strings,
bitvectors, integer division/modulo, and multiple-name local declarations.
Requires/ensures syntax is restricted to the expression fragment; contracts are
not executed or proved correct here. Existing Hoare certificates are not yet
connected to this SOS.
