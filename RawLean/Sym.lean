/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Raw Lean in `sym =>` mode: `raw_refine raw⟦ … ⟧` refines the main goal with a raw term; its holes
become new `sym` goals (sharing the grind state of the parent goal).
-/
import RawLean.Elab

open Lean Elab Tactic Grind Meta

namespace RawLean

/-- `raw_refine raw⟦ t ⟧` refines the main goal with the raw term `t`. Every hole `?h` in `t`
becomes a new goal. Only available in `sym =>` mode. -/
syntax (name := symRawRefine) "raw_refine " rawTerm : grind

@[grind_tactic symRawRefine] def evalSymRawRefine : GrindTactic := fun stx => do
  ensureSym
  let goal ← getMainGoal
  let r ← goal.mvarId.withContext do
    parseRawStx stx[1] (← goal.mvarId.getType)
  goal.mvarId.assign r.expr
  let goals ← liftSymM <| r.holes.mapM fun m => do
    let m ← Sym.preprocessMVar m
    return { goal with mvarId := m }
  replaceMainGoal goals.toList

end RawLean
