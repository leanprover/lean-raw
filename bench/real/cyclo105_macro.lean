import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
set_option maxHeartbeats 0
set_option maxRecDepth 100000
local macro_rules | `($a ^ $n:num) => `(rightact% HPow.hPow $a ($n : ℕ))

open Polynomial
theorem bench_cyclo105 :
    cyclotomic 105 ℤ =
      1 + X + X ^ 2 - X ^ 5 - X ^ 6 - 2 * X ^ 7 - X ^ 8 - X ^ 9 + X ^ 12 + X ^ 13 + X ^ 14 +
        X ^ 15 + X ^ 16 + X ^ 17 - X ^ 20 - X ^ 22 - X ^ 24 - X ^ 26 - X ^ 28 + X ^ 31 + X ^ 32 +
        X ^ 33 + X ^ 34 + X ^ 35 + X ^ 36 - X ^ 39 - X ^ 40 - 2 * X ^ 41 - X ^ 42 - X ^ 43 +
        X ^ 46 + X ^ 47 + X ^ 48 := sorry

-- EXPORT: bench_cyclo105
