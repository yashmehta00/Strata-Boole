# Boole AST

[BooleAST.lean](BooleAST.lean) defines the syntax shared by SOS and Hoare.
DDM generates the original AST from the [Boole grammar](../../Grammar.lean),
which imports Core syntax.

## Expressions and types

- **Original**. The recursive `Expr` follows grammar productions. Infix
addition, `nat_add`, and named real addition have different encodings, and
variable references carry indices.
- **Target**. All three forms use `.add` with a `ValueType` for the operands.
References carry local or global names. Decimal and fractional literals
share an exact rational payload, and `old(e)` remains an expression.
- **Benefit**. Evaluation uses one case per operation and looks up variables  
by name. Real literals stay exact when evaluation converts them to Mathlib  
`Real`.

## Statements and blocks

- **Original**. Branches use `Block` and `Else` wrappers and a separate guard
category. The grammar distinguishes calls with and without outputs and
represents invariants and decreases with separate nodes.
- **Target**. Branch bodies are statement lists, an absent else is empty,  
and a guard of `none` means `*`. One call form carries the callee, inputs,
and outputs. `LoopSpec` holds invariants and the optional decreases expression.
- **Benefit**: Step rules can read the control flow directly, and Hoare can  
read the loop annotations from the same statement.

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
