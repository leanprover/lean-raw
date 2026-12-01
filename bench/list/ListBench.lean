import RawLean
/-! Throughput of the raw parser on a long list of numerals, compared with Lean's parser and
elaborator on the same list written as `[…]`. The input is generated in-process, so the size is
easy to scale. Sizes: `LIST_BENCH_SIZES` (comma-separated), or small ones by default. -/

open Lean Elab Term Meta

/-- Pseudo-random numbers below 1000. -/
def values (n : Nat) : Array Nat := Id.run do
  let mut xs := Array.mkEmpty n
  let mut s := 12345
  for _ in [0:n] do
    s := (s * 1103515245 + 12345) % 2147483648
    xs := xs.push (s / 65536 % 1000)
  return xs

/-- `($c x₁ ($c x₂ … (@List.nil.{0} @Nat)))`, with `x` printed by `elem`. -/
def rawList (pre : String) (elem : Nat → String) (xs : Array Nat) : String := Id.run do
  let mut s := pre ++ "let $c := (@List.cons.{0} @Nat);\n"
  for x in xs do s := s ++ "($c " ++ elem x ++ " "
  s := s ++ "(@List.nil.{0} @Nat)"
  for _ in xs do s := s.push ')'
  return s

def surfaceList (xs : Array Nat) : String :=
  "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

/-- Run `act` until at least `minMs` have passed (at least once) and return its result and the
minimum time per run in ms. -/
def timeIt [Inhabited α] (act : MetaM α) (minMs := 300) : MetaM (α × Float) := do
  let start ← IO.monoNanosNow
  let mut best : Nat := 0
  let mut r? := none
  repeat
    let t0 ← IO.monoNanosNow
    let r ← act
    let t1 ← IO.monoNanosNow
    if r?.isNone || t1 - t0 < best then best := t1 - t0
    r? := some r
    if t1 - start ≥ minMs * 1000000 then break
  return (r?.get!, best.toFloat / 1e6)

def fmt (x : Float) : String :=
  let i := (x * 100).round.toUInt64.toNat
  s!"{i / 100}.{i % 100 / 10}{i % 10}"

/-- Long `[…]` literals elaborate to `let`s of chunks; inline them for the comparison. -/
partial def zeta (e : Expr) : Expr :=
  e.replace fun
    | .letE _ _ v b _ => some (zeta (b.instantiate1 v))
    | _ => none

def benchRaw (label : String) (text : String) (n : Nat) : MetaM Expr := do
  let (e, ms) ← timeIt ((·.expr) <$> RawLean.parse text (allowHoles := false))
  let mb := text.utf8ByteSize.toFloat / 1e6
  IO.println s!"  raw {label}: {text.utf8ByteSize} B, {fmt ms} ms, {fmt (mb / ms * 1000)} MB/s, {fmt (ms * 1e6 / n.toFloat)} ns/elem"
  return e

def benchSurface (text : String) (n : Nat) : TermElabM Expr := do
  let env ← getEnv
  let (stx, pms) ← timeIt (minMs := 0) do
    -- `lazyPure`, so that the pure call is not evaluated once outside the measurement
    ofExcept (← IO.lazyPure fun _ => Parser.runParserCategory env `term text)
  let (e, ems) ← timeIt (minMs := 0) <| (do
    let e ← elabTermEnsuringType stx (mkApp (.const ``List [0]) (.const ``Nat []))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e : TermElabM Expr).run'
  IO.println s!"  surface: {text.utf8ByteSize} B, parse {fmt pms} ms, elab {fmt ems} ms, {fmt ((pms + ems) * 1e6 / n.toFloat)} ns/elem"
  return e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval show TermElabM Unit from do
  let sizes : List Nat := match (← IO.getEnv "LIST_BENCH_SIZES") with
    | some s => s.splitOn "," |>.map String.toNat!
    | none => [1000, 10000]
  for n in sizes do
    IO.println s!"n = {n}"
    let xs := values n
    let lit ← benchRaw "Nat literals" (rawList "" toString xs) n
    let numeral ← benchRaw "OfNat numerals"
      (rawList "let $n := fun (k : @Nat) => (@OfNat.ofNat.{0} @Nat k (@instOfNatNat k));\n"
        (fun x => "($n " ++ toString x ++ ")") xs) n
    unless lit.isAppOf ``List.cons && numeral.isAppOf ``List.cons do throwError "unexpected result"
    if n ≤ 100000 then
      let surface ← benchSurface (surfaceList xs) n
      unless zeta surface == numeral do
        let some (a, b) := RawLean.findDiff (zeta surface) numeral | throwError "differ"
        throwError "raw and surface terms differ: {RawLean.describeNode a} vs {RawLean.describeNode b}"
