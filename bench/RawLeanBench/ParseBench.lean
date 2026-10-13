/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
/-
In-process micro-benchmark of the raw parser.
-/
import RawLean

open Lean Elab Command Meta

namespace RawLeanBench

/-- `#raw_parse_bench "file" n`: the file contains raw blocks `raw⟦ … ⟧`; parse each of them `n`
times and report throughput (excluding Lean's frontend). -/
syntax (name := rawParseBench) "#raw_parse_bench " str num : command

@[command_elab rawParseBench] def elabRawParseBench : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let some n := stx[2].isNatLit? | throwUnsupportedSyntax
  let text ← IO.FS.readFile path
  let blocks := (text.splitOn "raw⟦").drop 1 |>.map fun s => (s.splitOn "⟧")[0]!
  let bytes := blocks.foldl (· + ·.utf8ByteSize) 0
  liftTermElabM do
    let globalMetas ← RawLean.getGlobalMetas
    let t0 ← IO.monoNanosNow
    let mut nodes := 0
    for _ in [0:n] do
      for b in blocks do
        let r ← RawLean.parse b (globalMetas := globalMetas)
        nodes := nodes + r.expr.approxDepth.toNat
    let t1 ← IO.monoNanosNow
    let ms := (t1 - t0).toFloat / 1e6 / n.toFloat
    logInfo m!"{blocks.length} blocks, {bytes} bytes: {ms} ms per pass, {bytes.toFloat / ms / 1000} MB/s"

end RawLeanBench
