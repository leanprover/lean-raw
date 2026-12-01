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

/-- `#raw_export "out.lean" "header" c₁ c₂ …` writes the constants `cᵢ` (under their original
names) to `out.lean` in raw syntax, preceded by `header`: theorems as `theorem c : raw⟦ type ⟧ :=
sorry`, definitions as `def c : raw⟦ type ⟧ := raw⟦ value ⟧`. -/
syntax (name := rawExport) "#raw_export " str str ident* : command

@[command_elab rawExport] def elabRawExport : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let some header := stx[2].isStrLit? | throwUnsupportedSyntax
  let mut out := header
  -- (Mathlib's linter, warns about the auxiliary lemmas we export)
  if (← getOptionDecls).contains `linter.auxLemma then
    out := out ++ "set_option linter.auxLemma false\n\n"
  let requested ← stx[3].getArgs.mapM fun id => liftCoreM <| realizeGlobalConstNoOverload id
  -- also export the file-local constants they depend on (auxiliary proofs, matchers, …)
  let env ← getEnv
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  let rec visit (fuel : Nat) (n : Name) (order : Array Name) (seen : NameSet) : Array Name × NameSet :=
    match fuel with
    | 0 => (order, seen)
    | fuel+1 =>
    if seen.contains n || (env.getModuleIdxFor? n).isSome then (order, seen) else
    -- only follow auxiliary declarations (`_proof_n`, matchers, …); everything else is either
    -- requested or provided otherwise (e.g. a structure in the raw prelude)
    if !requested.contains n && !n.isInternalDetail && !Lean.Meta.isMatcherCore env n then
      (order, seen) else
    let seen := seen.insert n
    match env.find? n with
    | none => (order, seen)
    | some ci =>
      let (order, seen) := ci.getUsedConstantsAsSet.foldl (init := (order, seen))
        fun (o, s) c => visit fuel c o s
      (order.push n, seen)
  for n in requested do
    (order, seen) := visit 1000 n order seen
  for n in order do
    let ci ← getConstInfo n
    let ty ← liftTermElabM <| Lean.Elab.RawTerm.Delab.exprToRaw ci.type
    let us := if ci.levelParams.isEmpty then "" else
      ".{" ++ ", ".intercalate (ci.levelParams.map toString) ++ "}"
    let nm := s!"_root_.{n}{us}"
    match ci with
    | .defnInfo d =>
      let v ← liftTermElabM <| Lean.Elab.RawTerm.Delab.exprToRaw d.value
      let nc := if isNoncomputable (← getEnv) n then "noncomputable " else ""
      out := out ++ s!"{nc}def {nm} : raw⟦\n{ty}\n⟧ := raw⟦\n{v}\n⟧\n\n"
    | .thmInfo t =>
      if requested.contains n then
        out := out ++ s!"theorem {nm} : raw⟦\n{ty}\n⟧ := sorry\n\n"
      else -- auxiliary lemma: export with its proof
        let v ← liftTermElabM <| Lean.Elab.RawTerm.Delab.exprToRaw t.value
        out := out ++ s!"theorem {nm} : raw⟦\n{ty}\n⟧ := raw⟦\n{v}\n⟧\n\n"
    | _ => throwError "#raw_export: unsupported declaration {n}"
  IO.FS.writeFile path out

end RawLeanBench
