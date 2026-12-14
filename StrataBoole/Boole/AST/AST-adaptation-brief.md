# Boole AST

[BooleAST.lean](BooleAST.lean) defines the syntax shared by SOS and Hoare.
DDM generates the original AST from the [Boole grammar](../../Grammar.lean),
which imports Core syntax.

## Expressions and types

- **Original**. The recursive `Expr` follows grammar productions. Infix
addition, `nat_add`, and named real addition have different encodings, and
variable references carry indices.
- **Target**. All three forms use `.add`. Each operand carries its own type after type inference.
References carry local or global names. Decimal and fractional literals
share an exact rational payload, and `old(e)` remains an expression.
- **Benefit**. Evaluation uses one case per operation and looks up variables  
by name. Real literals stay exact when evaluation converts them to Mathlib  
`Real`.

### Name resolution and type inference

The same `Expr` represents parsed and checked expressions. A parser supplies
the range in `ExprInfo` and can leave `type?` empty. The DDM adapter already
decodes indexed references. It calls the draft
[NameResolution.lean](../FrontendDraft/NameResolution.lean) pass to check
references, resolve any remaining `.ident` nodes and infer expression types.

Scopes are temporary. A local declaration becomes visible after its initializer
and disappears at the end of its block. Expression binders introduce their
own scopes. For example, in `let x : bool := x == 0 in x`, the initializer
reads the enclosing integer and the body reads the new Boolean.

`Program.resolveNames` also visits specifications, triggers and expression
attributes. It returns a regular `Program`. Full program checking, including
procedure calls and write permissions, remains a separate obligation in
[Typing.lean](../Typing.lean).

Generic function and constructor calls infer type arguments from the supplied
operands. For `id<T>(x : T) : T`, the occurrence of `id` in `id(1)` carries
`.arrow .int .int`. The declaration retains its type parameter. This inference
does not use an expected result type to choose missing type arguments.

### Type annotations

All source declarations and expression annotations use `TypeExpr`.
For example, `Map int (Sequence bool)` becomes `.map .int (.sequence .bool)`.
The adapter resolves type parameters in the enclosing declaration and
restores source argument order for applied types. Pairs and options have dedicated
source types, as in `.option (.pair .int .bool)`.

[Expressions.lean](../Expressions.lean) defines `interpretType`. It returns
a runtime `ValueType` when a carrier is available. Named types and
type parameters have no carrier yet, including inside a collection or arrow.
[Values.lean](../Values.lean) maps a runtime sort back to its source type
when checking a store against the declared bindings.

### Operators and collections

The adapter normalizes `int.add(x, y)` and integer `x + y` to `.binary .add x y`.
For `x + y < z`, the three integer operands and the sum carry `some .int`.
The comparison carries `some .bool`. Similarly, `.mapGet` and `.mapSet` use the
map operand's key and value types. Explicit source arguments such as the
key type in `mapConst<K>(v)` and the target bit width of a cast stay on the operator.

Sequence literals retain their element type even when empty. Selection,
updates and slices distinguish checked operations from unchecked ones.
`Sequence.skip` uses the checked drop operation. These source operations
have typing rules. The current native evaluator and Hoare fragment do not
yet implement collection operations.

Pair construction and `getOrElse` are binary. Projections, tests, `some`
and `get` are unary. The adapter translates `isNone(x)` to `!isSome(x)` and
retains the operand of `isPair(x)` for checking. The nullary `none<T>`
keeps its element type in `.optionNone`. The native evaluator uses Lean products
and options for these values. Hoare verification still accepts only scalars.

### Expression binders

`Expr.quant.forall` and `Expr.quant.exists` represent universal and
existential quantification. The adapter preserves
binding order and trigger groups for both ASCII and Unicode spellings.
All bindings are visible in the triggers and the body. A `.lambda` introduces
its parameters in the body. A `.let_in` introduces its binding only in the
Boolean body, so the initializer sees the enclosing scope.

The typing rules hide shadowed locals and check applications using arrow
types, including partially applied lambdas. These expression binders have
no native evaluator or Hoare implementation yet.

### Pattern matching

A `.pattern_match` contains the scrutinee and ordered `(Pattern × Expr)` arms.
Only explicit bindings carry source types. The adapter resolves an arm body
with the names introduced by its own pattern, in source order. Each form of
`matches` becomes a two-arm match. The successful arm returns true or the
condition. The wildcard arm returns false for a test or conjunction, and
true for implication.

[Typing.lean](../Typing.lean) checks patterns against a scrutinee type,
instantiates constructor fields, and checks all bodies at the same result
type. Coverage follows the conservative rule in the current frontend.
The evaluator can inspect user-defined constructors through a supplied
`ConstructorView`. A declaration alone does not give a named type a carrier.

## Statements and blocks

- **Original**. Branches use `Block` and `Else` wrappers and a separate guard
category. The grammar distinguishes calls with and without outputs and
represents invariants and decreases with separate nodes.
- **Target**. Branch bodies are statement lists, an absent else is empty,  
and a guard of `none` means `*`. One call form carries the callee, inputs,
and outputs. `LoopSpec` holds invariants and the optional decreases expression.
- **Benefit**: Step rules can read the control flow directly, and Hoare can  
read the loop annotations from the same statement.

## Remaining gaps before switching lowering

The old lowering accepts programs that the adapter still rejects. These
examples exercise the boundary between the adapter and the draft resolver.

| Source form | Remaining work | Example |
| --- | --- | --- |
| Map access through a type alias | Expand aliases for operator checks while retaining source names in declarations. | [Stack](../../../StrataBooleTest/stack_array_based.lean) |
| Datatype tests and field selectors | Include the generated symbols and their signatures in lookup. | [Datatype testers](../../../StrataBooleTest/datatype_tester_freevar.lean) |
| Indexed assignment | Translate nested targets using the existing map reads and updates. | [Two-dimensional array](../../../StrataBooleTest/array_2d.lean) |
| All three forms of `for` | Preserve the loop variable's scope, step, invariants and measure. | [For loops](../../../StrataBooleTest/for_loop_init.lean) |
| Local functions | Use a local initialization with a lambda, preserving captures. | [Local functions](../../../StrataBooleTest/local_functions.lean) |

Block-local type declarations need a representation decision. The old
[lowering](../../Verify.lean) emits a scoped Core type declaration.
The native AST currently has only a top-level `Command.typeDeclaration`.

## Programs and commands

- **Original** — `Program.prog` wraps an ordered sequence of `Command` nodes.
  Several constructors encode variations of the same top-level item, such
  as a function signature and a function definition.
- **Target** — `Program.commands` is an ordered list of globals, procedures,
  constants, functions, type declarations and aliases, datatype groups,
  axioms, lemmas, distinctness assertions, and top-level blocks. A function
  record holds its signature and optional body.
- **Benefit** — The AST can represent a top-level construct before SOS or
  Hoare gives it a meaning.

## Procedures and specs

- **Original** — Procedure fields live on two command constructors,
`boole_procedure` and the inherited `command_procedure`. An optional
`Spec` wraps a sequence of `SpecElt` nodes.
- **Target** — One `Procedure` record has named fields and an ordered list of
`SpecClause` values. Clauses retain their labels and `free` flags where
applicable, and `modifies` names the affected globals.
- **Benefit** — SOS and Hoare can inspect signatures and contracts through
the same fields, regardless of the original procedure spelling.

## Source information

- **Original** — Ranges annotate grammar nodes and individual fields.
Metadata keys, entries, and values have their own grammar categories.
- **Target** — Expressions retain node ranges. Statements and procedures
group their range and attributes in `SourceInfo`.
- **Benefit** — Diagnostics can locate a construct while semantic rules
work with its syntax directly.
