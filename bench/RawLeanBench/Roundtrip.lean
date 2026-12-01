/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
Roundtrip all constants of the environment through the raw delaborator and parser.
-/
import RawLean

open Lean Elab Command Meta

namespace RawLeanBench

/-- `#raw_roundtrip_env "Prefix" n` roundtrips the types and values of (at most `n`) imported
constants whose module name starts with `Prefix`, and reports statistics and some failures. -/
syntax (name := rawRoundtripEnv) "#raw_roundtrip_env " str num : command

@[command_elab rawRoundtripEnv] def elabRawRoundtripEnv : CommandElab := fun stx => do
  let some pfx := stx[1].isStrLit? | throwUnsupportedSyntax
  let some limit := stx[2].isNatLit? | throwUnsupportedSyntax
  let env ← getEnv
  let pfx := pfx.toName
  let mut todo := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some modIdx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[modIdx]!
    unless pfx.isPrefixOf mod do continue
    todo := todo.push (n, ci)
  IO.eprintln s!"collected {todo.size}"
  todo := todo.qsort (fun a b => Name.quickLt a.1 b.1)
  IO.eprintln s!"sorted"
  todo := todo.extract 0 limit
  liftTermElabM do
    let mut ok := 0
    let mut fails : Array String := #[]
    let mut nfail := 0
    let mut kinds : Std.HashMap String Nat := {}
    let t0 ← IO.monoMsNow
    let mut bytes := 0
    for (n, ci) in todo do
      let mut es := #[("type", ci.type)]
      if let some v := ci.value? (allowOpaque := true) then es := es.push ("value", v)
      for (what, e) in es do
        let c0 ← IO.monoNanosNow
        if (← IO.getEnv "RT_TRACE").isSome then IO.eprintln s!"{n} ({what})"
        let r ← try Lean.Elab.RawTerm.roundtrip e (maxBytes := 20000000) catch ex => pure (some s!"exception: {← ex.toMessageData.toString}")
        let c1 ← IO.monoNanosNow
        if c1 - c0 > 1000000000 then
          IO.eprintln s!"slow: {n} ({what}): {(c1 - c0) / 1000000} ms"
        match r with
        | none => ok := ok + 1
        | some err =>
          nfail := nfail + 1
          let kind := (err.splitOn ":")[0]!
          kinds := kinds.insert kind (kinds.getD kind 0 + 1)
          if fails.size < 15 then fails := fails.push s!"{n} ({what}): {err.take 400}"
    let t1 ← IO.monoMsNow
    logInfo m!"{todo.size} constants, {ok} ok, {nfail} failed ({t1 - t0} ms)\nfailure kinds: {kinds.toList}\n\n{"\n\n".intercalate fails.toList}"

end RawLeanBench
