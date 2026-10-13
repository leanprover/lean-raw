/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Tools to turn a file of ordinary Lean declarations into a raw Lean benchmark file.
-/
import RawLean

open Lean Elab Command Meta

namespace RawLeanBench

/-- `#raw_export "out.lean" "header" c₁ c₂ …` writes `theorem cᵢ_raw : raw⟦ type ⟧ := sorry`
for each constant `cᵢ` to `out.lean`, preceded by `header`. -/
syntax (name := rawExport) "#raw_export " str str ident* : command

@[command_elab rawExport] def elabRawExport : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let some header := stx[2].isStrLit? | throwUnsupportedSyntax
  let mut out := header
  for id in stx[3].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverload id
    let ci ← getConstInfo n
    let s ← liftTermElabM <| RawLean.Delab.exprToRaw ci.type
    out := out ++ s!"theorem {n}_raw : raw⟦\n{s}\n⟧ := sorry\n\n"
  IO.FS.writeFile path out

end RawLeanBench
