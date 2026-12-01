/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
import Lean
import RawLean.RawRefine

/-!
`refine raw⟦ … ⟧` in `sym =>` mode: the holes of the raw term become `sym` goals (see
`RawLean/RawRefine.lean`).

This file is specific to the package: Lean releases before `refine` in `sym =>` mode lack the
general `refine` tactic, so the package declares `refine raw⟦ … ⟧` itself.
-/

namespace Lean.Elab.Tactic.Grind

/-- `refine raw⟦ t ⟧` refines the main goal with the raw term `t` (see `raw⟦ … ⟧`); its holes
become new goals. -/
syntax (name := symRefineRaw) "refine " Lean.Elab.RawTerm.rawTerm : grind

@[grind_tactic symRefineRaw] def evalSymRefineRaw : GrindTactic := fun stx => do
  ensureSym
  refineRawTerm stx[1]

end Lean.Elab.Tactic.Grind
