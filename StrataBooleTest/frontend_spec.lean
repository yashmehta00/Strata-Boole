/-
Copyright Strata Contributors
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all StrataBoole.Boole.FrontendDraft.Specification
import all StrataBoole.Boole.AST.BooleAST

namespace Strata.Boole.Frontend.Tests
open AST

private def intInfo : ExprInfo := { type? := some .int }

example : Resolved (.unary .neg (.literal (.int 2) intInfo) intInfo) := by
  simp [Resolved, Expr.type?, Expr.info, intInfo]

-- A parent annotation cannot substitute for a child's missing annotation.
example : ¬ Resolved (.unary .neg (.literal (.int 2)) intInfo) := by
  simp [Resolved, Expr.type?, Expr.info, intInfo]

-- Even a typed identifier must be resolved, including inside a trigger.
example : ¬ Resolved (Expr.quant.forall [⟨"x", .int⟩] [[.ident "x" intInfo]]
    (.literal (.bool true) { type? := some .bool }) { type? := some .bool }) := by
  simp [Resolved, Resolved.groups, Resolved.terms, Expr.type?, Expr.info, intInfo]

-- Typing permits bodyless declarations. Their specifications still reach the frontend.
example : ¬ ResolvedProgram { commands := [.procedure {
    name := "p", inputs := [], outputs := [], body := none
    specs := [.requires (.literal (.bool true)) none false default] }] } := by
  simp [ResolvedProgram, ResolvedProgram.command, ResolvedProgram.specs, Resolved,
    Expr.type?, Expr.info]

end Strata.Boole.Frontend.Tests
