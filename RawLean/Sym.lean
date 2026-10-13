/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Raw Lean in `sym =>` mode: `raw_refine⟦ … ⟧` refines the main goal with a raw term; its holes
become new `sym` goals (sharing the grind state of the parent goal).
-/
import RawLean.Elab

open Lean Elab Tactic Grind Meta

namespace RawLean

/-- `raw_refine⟦ t ⟧` refines the main goal with the raw term `t`. Every hole `?h` in `t`
becomes a new goal. Only available in `sym =>` mode. -/
-- (`"raw_refine⟦"` as a single token is not recognized in the `grind` category)
syntax (name := symRawRefine) "raw_refine" "⟦" rawBody "⟧" : grind

/-- Option to compare against the naive approach (`Sym.preprocessMVar` on every hole). -/
register_option raw.sym.preprocessPerHole : Bool := {
  defValue := false
  descr := "raw_refine: preprocess each hole's local context separately (for benchmarking)"
}

@[grind_tactic symRawRefine] def evalSymRawRefine : GrindTactic := fun stx => do
  ensureSym
  let goal ← getMainGoal
  if raw.sym.preprocessPerHole.get (← getOptions) then
    let r ← goal.mvarId.withContext do
      parseRawStx stx (← goal.mvarId.getType) (bodyIdx := 2)
    goal.mvarId.assign r.expr
    let goals ← liftSymM <| r.holes.mapM fun m => do
      return { goal with mvarId := (← Sym.preprocessMVar m) }
    replaceMainGoal goals.toList
    return
  -- The goal's local context already satisfies the `SymM` invariants. The parser applies
  -- `shareCommon` to each binder it materializes (once per binder, not once per hole) and to
  -- each hole type, so the holes' local contexts share the preprocessed prefix.
  let (symCtx, st0) ← liftSymM do return (← read, ← get)
  let stRef ← IO.mkRef st0
  let prep : Expr → MetaM Expr := fun e => do
    let (r, s) ← StateRefT'.run (ReaderT.run (Sym.preprocessExpr e) symCtx) (← stRef.get)
    stRef.set s
    return r
  let r ← goal.mvarId.withContext do
    parseRawStx stx (← goal.mvarId.getType) (bodyIdx := 2) (prep := prep)
  let st ← stRef.get
  liftSymM <| set st
  goal.mvarId.assign r.expr
  if Sym.sym.debug.get (← getOptions) then
    liftSymM <| r.holes.forM fun (m : MVarId) => m.withContext do
      m.checkMaxShared "raw_refine hole"
      for decl in (← getLCtx) do
        decl.type.checkMaxShared s!"raw_refine local {decl.userName}"
  replaceMainGoal (r.holes.toList.map fun m => { goal with mvarId := m })

end RawLean
