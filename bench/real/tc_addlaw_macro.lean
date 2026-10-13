import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
set_option maxHeartbeats 0
set_option maxRecDepth 100000

local notation3 "x" => (0 : Fin 3)

local notation3 "y" => (1 : Fin 3)

local notation3 "z" => (2 : Fin 3)

/- The definitions and certificates below contain about a thousand numeric exponents. This rule
elaborates each one directly as a natural number. Without it, the type of each exponent is left to
default-instance resolution, and elaborating the statements of the three certificate lemmas exceeds
the default `maxHeartbeats`. -/
local macro_rules | `($a ^ $n:num) => `(rightact% HPow.hPow $a ($n : ℕ))

namespace WeierstrassCurve.Projective

variable {R : Type*} [CommRing R] {W' : Projective R}

/-! ### The addition law attached to the line `Y = 0` -/

-- The `a₃a₄` term printed in Bosma–Lenstra, p. 237 is easily misread as `a₃a₄(X₁Z₂ - 2X₂Z₁)X₂Z₁`;
-- with the misread term, `dblAddX_self`, `addX_mul_dblAddY` and `addX_mul_dblAddZ` would be false.
variable (W') in
/-- The `X`-coordinate of the addition law attached to the line `Y = 0`, evaluated at two
projective point representatives `P` and `Q` on a Weierstrass curve. On the curve, its diagonal is
`dblX` (`dblAddX_self`).

With `P = (X₁ : Y₁ : Z₁)` and `Q = (X₂ : Y₂ : Z₂)`, the `a₃a₄` term of this polynomial, viewed as a
polynomial in the curve coefficients, is `-a₃a₄(2X₁Z₂ + X₂Z₁)X₂Z₁`, as printed in Bosma–Lenstra,
p. 237. -/
@[expose] def dblAddX (P Q : Fin 3 → R) : R :=
  P x ^ 2 * (-W'.a₁ * W'.a₂ * Q x ^ 2 - W'.a₂ * Q x * Q y - W'.a₁ ^ 2 * W'.a₃ * Q x * Q z
      - 2 * W'.a₁ * W'.a₄ * Q x * Q z - W'.a₁ * W'.a₃ * Q y * Q z - W'.a₄ * Q y * Q z
      - W'.a₁ * W'.a₃ ^ 2 * Q z ^ 2 - 3 * W'.a₁ * W'.a₆ * Q z ^ 2)
    + P x * P y * (W'.a₁ ^ 2 * Q x ^ 2 - W'.a₂ * Q x ^ 2 + 2 * W'.a₁ * Q x * Q y
      - 2 * W'.a₄ * Q x * Q z + Q y ^ 2 - W'.a₃ ^ 2 * Q z ^ 2 - 3 * W'.a₆ * Q z ^ 2)
    + P x * P z * (-W'.a₁ * W'.a₄ * Q x ^ 2 - W'.a₂ * W'.a₃ * Q x ^ 2 - 2 * W'.a₄ * Q x * Q y
      - 2 * W'.a₁ * W'.a₃ ^ 2 * Q x * Q z - 6 * W'.a₁ * W'.a₆ * Q x * Q z
      - 2 * W'.a₃ * W'.a₄ * Q x * Q z - 2 * W'.a₃ ^ 2 * Q y * Q z - 6 * W'.a₆ * Q y * Q z
      - W'.a₁ ^ 3 * W'.a₆ * Q z ^ 2 + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q z ^ 2
      - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q z ^ 2 - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q z ^ 2
      + W'.a₁ * W'.a₄ ^ 2 * Q z ^ 2 - W'.a₃ ^ 3 * Q z ^ 2 - 3 * W'.a₃ * W'.a₆ * Q z ^ 2)
    + P y ^ 2 * (W'.a₁ * Q x ^ 2 + Q x * Q y + W'.a₃ * Q x * Q z)
    + P y * P z * (W'.a₁ * W'.a₃ * Q x ^ 2 - W'.a₄ * Q x ^ 2 + 2 * W'.a₃ * Q x * Q y
      - 6 * W'.a₆ * Q x * Q z - W'.a₁ ^ 2 * W'.a₆ * Q z ^ 2 + W'.a₁ * W'.a₃ * W'.a₄ * Q z ^ 2
      - W'.a₂ * W'.a₃ ^ 2 * Q z ^ 2 - 4 * W'.a₂ * W'.a₆ * Q z ^ 2 + W'.a₄ ^ 2 * Q z ^ 2)
    + P z ^ 2 * (-W'.a₃ * W'.a₄ * Q x ^ 2 - 3 * W'.a₆ * Q x * Q y - W'.a₃ ^ 3 * Q x * Q z
      - 6 * W'.a₃ * W'.a₆ * Q x * Q z - W'.a₁ ^ 2 * W'.a₆ * Q y * Q z
      + W'.a₁ * W'.a₃ * W'.a₄ * Q y * Q z - W'.a₂ * W'.a₃ ^ 2 * Q y * Q z
      - 4 * W'.a₂ * W'.a₆ * Q y * Q z + W'.a₄ ^ 2 * Q y * Q z - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q z ^ 2
      + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 2 - W'.a₂ * W'.a₃ ^ 3 * Q z ^ 2
      - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q z ^ 2 + W'.a₃ * W'.a₄ ^ 2 * Q z ^ 2)

variable (W') in
/-- The `Y`-coordinate of the addition law attached to the line `Y = 0`, evaluated at two
projective point representatives `P` and `Q` on a Weierstrass curve. On the curve, its diagonal is
`dblY` (`dblAddY_self`). -/
@[expose] def dblAddY (P Q : Fin 3 → R) : R :=
  P x ^ 2 * (-W'.a₂ ^ 2 * Q x ^ 2 + 3 * W'.a₄ * Q x ^ 2 + W'.a₁ ^ 2 * W'.a₄ * Q x * Q z
      - 2 * W'.a₁ * W'.a₂ * W'.a₃ * Q x * Q z - W'.a₂ * W'.a₄ * Q x * Q z
      + 3 * W'.a₃ ^ 2 * Q x * Q z + 9 * W'.a₆ * Q x * Q z + 3 * W'.a₁ ^ 2 * W'.a₆ * Q z ^ 2
      - 2 * W'.a₁ * W'.a₃ * W'.a₄ * Q z ^ 2 + W'.a₂ * W'.a₃ ^ 2 * Q z ^ 2
      + 3 * W'.a₂ * W'.a₆ * Q z ^ 2 - W'.a₄ ^ 2 * Q z ^ 2)
    + P x * P y * (W'.a₁ * W'.a₂ * Q x ^ 2 - 3 * W'.a₃ * Q x ^ 2 + 2 * W'.a₁ * W'.a₄ * Q x * Q z
      - 2 * W'.a₂ * W'.a₃ * Q x * Q z + 3 * W'.a₁ * W'.a₆ * Q z ^ 2 - W'.a₃ * W'.a₄ * Q z ^ 2)
    + P x * P z * (-W'.a₂ * W'.a₄ * Q x ^ 2 + 9 * W'.a₆ * Q x ^ 2
      + 6 * W'.a₁ ^ 2 * W'.a₆ * Q x * Q z - 4 * W'.a₁ * W'.a₃ * W'.a₄ * Q x * Q z
      + 2 * W'.a₂ * W'.a₃ ^ 2 * Q x * Q z + 12 * W'.a₂ * W'.a₆ * Q x * Q z
      - 4 * W'.a₄ ^ 2 * Q x * Q z + W'.a₁ ^ 4 * W'.a₆ * Q z ^ 2
      - W'.a₁ ^ 3 * W'.a₃ * W'.a₄ * Q z ^ 2 + W'.a₁ ^ 2 * W'.a₂ * W'.a₃ ^ 2 * Q z ^ 2
      + 5 * W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q z ^ 2 - W'.a₁ ^ 2 * W'.a₄ ^ 2 * Q z ^ 2
      - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q z ^ 2 - W'.a₁ * W'.a₃ ^ 3 * Q z ^ 2
      - 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q z ^ 2 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q z ^ 2
      + 4 * W'.a₂ ^ 2 * W'.a₆ * Q z ^ 2 - W'.a₂ * W'.a₄ ^ 2 * Q z ^ 2 - W'.a₃ ^ 2 * W'.a₄ * Q z ^ 2
      - 3 * W'.a₄ * W'.a₆ * Q z ^ 2)
    + P y ^ 2 * (W'.a₁ * Q x * Q y + Q y ^ 2 + W'.a₃ * Q y * Q z)
    + P y * P z * (W'.a₁ * W'.a₄ * Q x ^ 2 - W'.a₂ * W'.a₃ * Q x ^ 2 + 6 * W'.a₁ * W'.a₆ * Q x * Q z
      - 2 * W'.a₃ * W'.a₄ * Q x * Q z + W'.a₁ ^ 3 * W'.a₆ * Q z ^ 2
      - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q z ^ 2 + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q z ^ 2
      + 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q z ^ 2 - W'.a₁ * W'.a₄ ^ 2 * Q z ^ 2 - W'.a₃ ^ 3 * Q z ^ 2
      - 3 * W'.a₃ * W'.a₆ * Q z ^ 2)
    + P z ^ 2 * (3 * W'.a₂ * W'.a₆ * Q x ^ 2 - W'.a₄ ^ 2 * Q x ^ 2
      + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q x * Q z - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q x * Q z
      + 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q x * Q z + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q x * Q z
      + 4 * W'.a₂ ^ 2 * W'.a₆ * Q x * Q z - W'.a₂ * W'.a₄ ^ 2 * Q x * Q z
      - 2 * W'.a₃ ^ 2 * W'.a₄ * Q x * Q z - 3 * W'.a₄ * W'.a₆ * Q x * Q z
      + W'.a₁ ^ 3 * W'.a₃ * W'.a₆ * Q z ^ 2 - W'.a₁ ^ 2 * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 2
      + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q z ^ 2 + W'.a₁ * W'.a₂ * W'.a₃ ^ 3 * Q z ^ 2
      + 4 * W'.a₁ * W'.a₂ * W'.a₃ * W'.a₆ * Q z ^ 2 - 2 * W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q z ^ 2
      + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 2 + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q z ^ 2
      - W'.a₃ ^ 4 * Q z ^ 2 - 6 * W'.a₃ ^ 2 * W'.a₆ * Q z ^ 2 - W'.a₄ ^ 3 * Q z ^ 2
      - 9 * W'.a₆ ^ 2 * Q z ^ 2)

variable (W') in
/-- The `Z`-coordinate of the addition law attached to the line `Y = 0`, evaluated at two
projective point representatives `P` and `Q` on a Weierstrass curve. On the curve, its diagonal is
`dblZ` (`dblAddZ_self`). -/
@[expose] def dblAddZ (P Q : Fin 3 → R) : R :=
  P x ^ 2 * (3 * W'.a₁ * Q x ^ 2 + 3 * Q x * Q y + W'.a₁ ^ 3 * Q x * Q z
      + 2 * W'.a₁ * W'.a₂ * Q x * Q z + W'.a₁ ^ 2 * Q y * Q z + W'.a₂ * Q y * Q z
      + W'.a₁ ^ 2 * W'.a₃ * Q z ^ 2 + W'.a₁ * W'.a₄ * Q z ^ 2)
    + P x * P y * (3 * Q x ^ 2 + 2 * W'.a₁ ^ 2 * Q x * Q z + 2 * W'.a₂ * Q x * Q z
      + 2 * W'.a₁ * Q y * Q z + 2 * W'.a₁ * W'.a₃ * Q z ^ 2 + W'.a₄ * Q z ^ 2)
    + P x * P z * (W'.a₁ * W'.a₂ * Q x ^ 2 + 3 * W'.a₃ * Q x ^ 2 + 2 * W'.a₂ * Q x * Q y
      + 2 * W'.a₁ ^ 2 * W'.a₃ * Q x * Q z + 2 * W'.a₁ * W'.a₄ * Q x * Q z
      + 2 * W'.a₂ * W'.a₃ * Q x * Q z + 2 * W'.a₁ * W'.a₃ * Q y * Q z + 2 * W'.a₄ * Q y * Q z
      + 2 * W'.a₁ * W'.a₃ ^ 2 * Q z ^ 2 + 3 * W'.a₁ * W'.a₆ * Q z ^ 2 + W'.a₃ * W'.a₄ * Q z ^ 2)
    + P y ^ 2 * (W'.a₁ * Q x * Q z + Q y * Q z + W'.a₃ * Q z ^ 2)
    + P y * P z * (W'.a₂ * Q x ^ 2 + 2 * W'.a₁ * W'.a₃ * Q x * Q z + 2 * W'.a₄ * Q x * Q z + Q y ^ 2
      + 2 * W'.a₃ * Q y * Q z + 2 * W'.a₃ ^ 2 * Q z ^ 2 + 3 * W'.a₆ * Q z ^ 2)
    + P z ^ 2 * (W'.a₂ * W'.a₃ * Q x ^ 2 + W'.a₄ * Q x * Q y + W'.a₁ * W'.a₃ ^ 2 * Q x * Q z
      + 2 * W'.a₃ * W'.a₄ * Q x * Q z + W'.a₃ ^ 2 * Q y * Q z + 3 * W'.a₆ * Q y * Q z
      + W'.a₃ ^ 3 * Q z ^ 2 + 3 * W'.a₃ * W'.a₆ * Q z ^ 2)

variable (W') in
/-- The coordinates of the addition law attached to the line `Y = 0`, evaluated at two projective
point representatives `P` and `Q` on a Weierstrass curve. On the curve, its diagonal is `dblXYZ`
(`dblAddXYZ_self`). -/
def dblAddXYZ (P Q : Fin 3 → R) : Fin 3 → R :=
  ![W'.dblAddX P Q, W'.dblAddY P Q, W'.dblAddZ P Q]

/-- The `X`-coordinate of `dblAddXYZ P Q` is `dblAddX P Q`. -/
@[simp]
theorem dblAddXYZ_X (P Q : Fin 3 → R) : W'.dblAddXYZ P Q x = W'.dblAddX P Q :=
  sorry

/-- The `Y`-coordinate of `dblAddXYZ P Q` is `dblAddY P Q`. -/
@[simp]
theorem dblAddXYZ_Y (P Q : Fin 3 → R) : W'.dblAddXYZ P Q y = W'.dblAddY P Q :=
  sorry

/-- The `Z`-coordinate of `dblAddXYZ P Q` is `dblAddZ P Q`. -/
@[simp]
theorem dblAddXYZ_Z (P Q : Fin 3 → R) : W'.dblAddXYZ P Q z = W'.dblAddZ P Q :=
  sorry

/-! ### Bihomogeneity -/

theorem addX_mul_dblAddZ_sub_addZ_mul_dblAddX (P Q : Fin 3 → R) :
    W'.addX P Q * W'.dblAddZ P Q - W'.addZ P Q * W'.dblAddX P Q =
      MvPolynomial.eval P W'.polynomial * (P x * (3 * Q x ^ 3 * Q y + W'.a₁ ^ 3 * Q x ^ 3 * Q z
          + W'.a₁ * W'.a₂ * Q x ^ 3 * Q z + 6 * W'.a₃ * Q x ^ 3 * Q z
          + 3 * W'.a₁ ^ 2 * Q x ^ 2 * Q y * Q z + 3 * W'.a₂ * Q x ^ 2 * Q y * Q z
          + 3 * W'.a₁ ^ 2 * W'.a₃ * Q x ^ 2 * Q z ^ 2 + 3 * W'.a₁ * W'.a₄ * Q x ^ 2 * Q z ^ 2
          + 6 * W'.a₂ * W'.a₃ * Q x ^ 2 * Q z ^ 2 - 3 * W'.a₁ * W'.a₃ * Q x * Q y * Q z ^ 2
          + 3 * W'.a₄ * Q x * Q y * Q z ^ 2 + 3 * W'.a₁ * W'.a₃ ^ 2 * Q x * Q z ^ 3
          + 9 * W'.a₁ * W'.a₆ * Q x * Q z ^ 3 + 6 * W'.a₃ * W'.a₄ * Q x * Q z ^ 3
          - 3 * Q y ^ 3 * Q z - 9 * W'.a₃ * Q y ^ 2 * Q z ^ 2 - 6 * W'.a₃ ^ 2 * Q y * Q z ^ 3
          + 3 * W'.a₆ * Q y * Q z ^ 3 + W'.a₁ ^ 3 * W'.a₆ * Q z ^ 4
          - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q z ^ 4 + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q z ^ 4
          + 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q z ^ 4 - W'.a₁ * W'.a₄ ^ 2 * Q z ^ 4
          + 6 * W'.a₃ * W'.a₆ * Q z ^ 4)
        + P y * (W'.a₁ ^ 2 * Q x ^ 3 * Q z + W'.a₂ * Q x ^ 3 * Q z + 3 * W'.a₁ * Q x ^ 2 * Q y * Q z
          + 3 * W'.a₁ * W'.a₃ * Q x ^ 2 * Q z ^ 2 + 3 * W'.a₄ * Q x ^ 2 * Q z ^ 2
          + 3 * Q x * Q y ^ 2 * Q z + 3 * W'.a₃ * Q x * Q y * Q z ^ 2
          + 3 * W'.a₃ ^ 2 * Q x * Q z ^ 3 + 9 * W'.a₆ * Q x * Q z ^ 3 + W'.a₁ ^ 2 * W'.a₆ * Q z ^ 4
          - W'.a₁ * W'.a₃ * W'.a₄ * Q z ^ 4 + W'.a₂ * W'.a₃ ^ 2 * Q z ^ 4
          + 4 * W'.a₂ * W'.a₆ * Q z ^ 4 - W'.a₄ ^ 2 * Q z ^ 4)
        + P z * (W'.a₁ ^ 2 * Q x ^ 3 * Q y + W'.a₂ * Q x ^ 3 * Q y
          + W'.a₁ ^ 2 * W'.a₃ * Q x ^ 3 * Q z + W'.a₂ * W'.a₃ * Q x ^ 3 * Q z
          + 3 * W'.a₁ * Q x ^ 2 * Q y ^ 2 + 6 * W'.a₁ * W'.a₃ * Q x ^ 2 * Q y * Q z
          + 3 * W'.a₄ * Q x ^ 2 * Q y * Q z + 3 * W'.a₁ * W'.a₃ ^ 2 * Q x ^ 2 * Q z ^ 2
          + 3 * W'.a₃ * W'.a₄ * Q x ^ 2 * Q z ^ 2 + 3 * Q x * Q y ^ 3
          + 6 * W'.a₃ * Q x * Q y ^ 2 * Q z + 6 * W'.a₃ ^ 2 * Q x * Q y * Q z ^ 2
          + 9 * W'.a₆ * Q x * Q y * Q z ^ 2 + 3 * W'.a₃ ^ 3 * Q x * Q z ^ 3
          + 9 * W'.a₃ * W'.a₆ * Q x * Q z ^ 3 + W'.a₁ ^ 2 * W'.a₆ * Q y * Q z ^ 3
          - W'.a₁ * W'.a₃ * W'.a₄ * Q y * Q z ^ 3 + W'.a₂ * W'.a₃ ^ 2 * Q y * Q z ^ 3
          + 4 * W'.a₂ * W'.a₆ * Q y * Q z ^ 3 - W'.a₄ ^ 2 * Q y * Q z ^ 3
          + W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q z ^ 4 - W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 4
          + W'.a₂ * W'.a₃ ^ 3 * Q z ^ 4 + 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q z ^ 4
          - W'.a₃ * W'.a₄ ^ 2 * Q z ^ 4))
      + MvPolynomial.eval Q W'.polynomial * (Q y * (-3 * P x ^ 4 - W'.a₁ ^ 2 * P x ^ 3 * P z
          - 4 * W'.a₂ * P x ^ 3 * P z - 3 * W'.a₁ * W'.a₃ * P x ^ 2 * P z ^ 2
          - 6 * W'.a₄ * P x ^ 2 * P z ^ 2 - 3 * W'.a₃ ^ 2 * P x * P z ^ 3
          - 12 * W'.a₆ * P x * P z ^ 3 - W'.a₁ ^ 2 * W'.a₆ * P z ^ 4
          + W'.a₁ * W'.a₃ * W'.a₄ * P z ^ 4 - W'.a₂ * W'.a₃ ^ 2 * P z ^ 4
          - 4 * W'.a₂ * W'.a₆ * P z ^ 4 + W'.a₄ ^ 2 * P z ^ 4)
        + Q z * (-W'.a₁ ^ 3 * P x ^ 4 - W'.a₁ * W'.a₂ * P x ^ 4 - 6 * W'.a₃ * P x ^ 4
          - 4 * W'.a₁ ^ 2 * P x ^ 3 * P y - W'.a₂ * P x ^ 3 * P y
          - 4 * W'.a₁ ^ 2 * W'.a₃ * P x ^ 3 * P z - 3 * W'.a₁ * W'.a₄ * P x ^ 3 * P z
          - 7 * W'.a₂ * W'.a₃ * P x ^ 3 * P z - 6 * W'.a₁ * P x ^ 2 * P y ^ 2
          - 3 * W'.a₁ * W'.a₃ * P x ^ 2 * P y * P z - 3 * W'.a₄ * P x ^ 2 * P y * P z
          - 6 * W'.a₁ * W'.a₃ ^ 2 * P x ^ 2 * P z ^ 2 - 9 * W'.a₁ * W'.a₆ * P x ^ 2 * P z ^ 2
          - 9 * W'.a₃ * W'.a₄ * P x ^ 2 * P z ^ 2 - 3 * P x * P y ^ 3
          - 9 * W'.a₆ * P x * P y * P z ^ 2 - W'.a₁ ^ 3 * W'.a₆ * P x * P z ^ 3
          + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * P x * P z ^ 3 - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * P x * P z ^ 3
          - 4 * W'.a₁ * W'.a₂ * W'.a₆ * P x * P z ^ 3 + W'.a₁ * W'.a₄ ^ 2 * P x * P z ^ 3
          - 3 * W'.a₃ ^ 3 * P x * P z ^ 3 - 15 * W'.a₃ * W'.a₆ * P x * P z ^ 3
          - W'.a₁ ^ 2 * W'.a₆ * P y * P z ^ 3 + W'.a₁ * W'.a₃ * W'.a₄ * P y * P z ^ 3
          - W'.a₂ * W'.a₃ ^ 2 * P y * P z ^ 3 - 4 * W'.a₂ * W'.a₆ * P y * P z ^ 3
          + W'.a₄ ^ 2 * P y * P z ^ 3 - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * P z ^ 4
          + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * P z ^ 4 - W'.a₂ * W'.a₃ ^ 3 * P z ^ 4
          - 4 * W'.a₂ * W'.a₃ * W'.a₆ * P z ^ 4 + W'.a₃ * W'.a₄ ^ 2 * P z ^ 4)) := sorry

theorem addX_mul_negY_dblAddXYZ_sub_negAddY_mul_dblAddX (P Q : Fin 3 → R) :
    W'.addX P Q * W'.negY (W'.dblAddXYZ P Q) - W'.negAddY P Q * W'.dblAddX P Q =
      MvPolynomial.eval P W'.polynomial * (P x * (W'.a₁ ^ 2 * W'.a₂ * Q x ^ 4
          - 3 * W'.a₁ * W'.a₃ * Q x ^ 4 + W'.a₂ ^ 2 * Q x ^ 4 + 3 * W'.a₄ * Q x ^ 4
          + 3 * W'.a₁ * W'.a₂ * Q x ^ 3 * Q y - 6 * W'.a₃ * Q x ^ 3 * Q y
          + W'.a₁ ^ 2 * W'.a₄ * Q x ^ 3 * Q z + 7 * W'.a₂ * W'.a₄ * Q x ^ 3 * Q z
          - 3 * W'.a₃ ^ 2 * Q x ^ 3 * Q z + 9 * W'.a₆ * Q x ^ 3 * Q z
          + 3 * W'.a₂ * Q x ^ 2 * Q y ^ 2 + 3 * W'.a₁ ^ 2 * W'.a₃ * Q x ^ 2 * Q y * Q z
          - 3 * W'.a₂ * W'.a₃ * Q x ^ 2 * Q y * Q z + 18 * W'.a₂ * W'.a₆ * Q x ^ 2 * Q z ^ 2
          + 6 * W'.a₄ ^ 2 * Q x ^ 2 * Q z ^ 2 + 9 * W'.a₁ * W'.a₃ * Q x * Q y ^ 2 * Q z
          + 6 * W'.a₁ * W'.a₃ ^ 2 * Q x * Q y * Q z ^ 2 - 9 * W'.a₁ * W'.a₆ * Q x * Q y * Q z ^ 2
          - 6 * W'.a₃ * W'.a₄ * Q x * Q y * Q z ^ 2 + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q x * Q z ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q x * Q z ^ 3
          - 3 * W'.a₁ * W'.a₃ * W'.a₆ * Q x * Q z ^ 3 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q x * Q z ^ 3
          + 4 * W'.a₂ ^ 2 * W'.a₆ * Q x * Q z ^ 3 - W'.a₂ * W'.a₄ ^ 2 * Q x * Q z ^ 3
          + 21 * W'.a₄ * W'.a₆ * Q x * Q z ^ 3 + 6 * W'.a₃ * Q y ^ 3 * Q z
          + 9 * W'.a₃ ^ 2 * Q y ^ 2 * Q z ^ 2 - 9 * W'.a₆ * Q y ^ 2 * Q z ^ 2
          + 3 * W'.a₃ ^ 3 * Q y * Q z ^ 3 - 15 * W'.a₃ * W'.a₆ * Q y * Q z ^ 3
          + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q z ^ 4 - W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q z ^ 4
          + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 4 + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q z ^ 4
          - 3 * W'.a₃ ^ 2 * W'.a₆ * Q z ^ 4 - W'.a₄ ^ 3 * Q z ^ 4 + 9 * W'.a₆ ^ 2 * Q z ^ 4)
          + P y * (-W'.a₁ ^ 3 * Q x ^ 4 - W'.a₁ * W'.a₂ * Q x ^ 4 - 4 * W'.a₁ ^ 2 * Q x ^ 3 * Q y
          - W'.a₂ * Q x ^ 3 * Q y - 4 * W'.a₁ ^ 2 * W'.a₃ * Q x ^ 3 * Q z
          - 3 * W'.a₁ * W'.a₄ * Q x ^ 3 * Q z - W'.a₂ * W'.a₃ * Q x ^ 3 * Q z
          - 6 * W'.a₁ * Q x ^ 2 * Q y ^ 2 - 9 * W'.a₁ * W'.a₃ * Q x ^ 2 * Q y * Q z
          - 3 * W'.a₄ * Q x ^ 2 * Q y * Q z - 6 * W'.a₁ * W'.a₃ ^ 2 * Q x ^ 2 * Q z ^ 2
          - 9 * W'.a₁ * W'.a₆ * Q x ^ 2 * Q z ^ 2 - 3 * W'.a₃ * W'.a₄ * Q x ^ 2 * Q z ^ 2
          - 3 * Q x * Q y ^ 3 - 6 * W'.a₃ * Q x * Q y ^ 2 * Q z
          - 6 * W'.a₃ ^ 2 * Q x * Q y * Q z ^ 2 - 9 * W'.a₆ * Q x * Q y * Q z ^ 2
          - W'.a₁ ^ 3 * W'.a₆ * Q x * Q z ^ 3 + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q x * Q z ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q x * Q z ^ 3 - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q x * Q z ^ 3
          + W'.a₁ * W'.a₄ ^ 2 * Q x * Q z ^ 3 - 3 * W'.a₃ ^ 3 * Q x * Q z ^ 3
          - 9 * W'.a₃ * W'.a₆ * Q x * Q z ^ 3 - W'.a₁ ^ 2 * W'.a₆ * Q y * Q z ^ 3
          + W'.a₁ * W'.a₃ * W'.a₄ * Q y * Q z ^ 3 - W'.a₂ * W'.a₃ ^ 2 * Q y * Q z ^ 3
          - 4 * W'.a₂ * W'.a₆ * Q y * Q z ^ 3 + W'.a₄ ^ 2 * Q y * Q z ^ 3
          - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q z ^ 4 + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 4
          - W'.a₂ * W'.a₃ ^ 3 * Q z ^ 4 - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q z ^ 4
          + W'.a₃ * W'.a₄ ^ 2 * Q z ^ 4) + P z * (W'.a₁ ^ 2 * W'.a₄ * Q x ^ 4
          + W'.a₂ * W'.a₄ * Q x ^ 4 - W'.a₁ ^ 2 * W'.a₃ * Q x ^ 3 * Q y
          + 3 * W'.a₁ * W'.a₄ * Q x ^ 3 * Q y - W'.a₂ * W'.a₃ * Q x ^ 3 * Q y
          + 3 * W'.a₁ ^ 2 * W'.a₆ * Q x ^ 3 * Q z + 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q x ^ 3 * Q z
          + 3 * W'.a₂ * W'.a₆ * Q x ^ 3 * Q z + 3 * W'.a₄ ^ 2 * Q x ^ 3 * Q z
          - 3 * W'.a₁ * W'.a₃ * Q x ^ 2 * Q y ^ 2 + 3 * W'.a₄ * Q x ^ 2 * Q y ^ 2
          - 3 * W'.a₁ * W'.a₃ ^ 2 * Q x ^ 2 * Q y * Q z + 9 * W'.a₁ * W'.a₆ * Q x ^ 2 * Q y * Q z
          + 9 * W'.a₁ * W'.a₃ * W'.a₆ * Q x ^ 2 * Q z ^ 2
          + 3 * W'.a₃ ^ 2 * W'.a₄ * Q x ^ 2 * Q z ^ 2 + 18 * W'.a₄ * W'.a₆ * Q x ^ 2 * Q z ^ 2
          - 3 * W'.a₃ * Q x * Q y ^ 3 - 3 * W'.a₃ ^ 2 * Q x * Q y ^ 2 * Q z
          + 9 * W'.a₆ * Q x * Q y ^ 2 * Q z - 3 * W'.a₃ ^ 3 * Q x * Q y * Q z ^ 2
          + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q x * Q z ^ 3 - W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q x * Q z ^ 3
          + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q x * Q z ^ 3 + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q x * Q z ^ 3
          + 9 * W'.a₃ ^ 2 * W'.a₆ * Q x * Q z ^ 3 - W'.a₄ ^ 3 * Q x * Q z ^ 3
          + 27 * W'.a₆ ^ 2 * Q x * Q z ^ 3 - W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * Q y * Q z ^ 3
          + W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * Q y * Q z ^ 3 - W'.a₂ * W'.a₃ ^ 3 * Q y * Q z ^ 3
          - 4 * W'.a₂ * W'.a₃ * W'.a₆ * Q y * Q z ^ 3 + W'.a₃ * W'.a₄ ^ 2 * Q y * Q z ^ 3
          + 3 * W'.a₁ ^ 2 * W'.a₆ ^ 2 * Q z ^ 4 - 3 * W'.a₁ * W'.a₃ * W'.a₄ * W'.a₆ * Q z ^ 4
          + 3 * W'.a₂ * W'.a₃ ^ 2 * W'.a₆ * Q z ^ 4 + 12 * W'.a₂ * W'.a₆ ^ 2 * Q z ^ 4
          - 3 * W'.a₄ ^ 2 * W'.a₆ * Q z ^ 4))
      + MvPolynomial.eval Q W'.polynomial * (Q x * (-W'.a₁ ^ 2 * W'.a₂ * P x ^ 4
          + 3 * W'.a₁ * W'.a₃ * P x ^ 4 - W'.a₂ ^ 2 * P x ^ 4 - 3 * W'.a₄ * P x ^ 4
          + W'.a₁ ^ 3 * P x ^ 3 * P y - 2 * W'.a₁ * W'.a₂ * P x ^ 3 * P y
          - W'.a₁ ^ 2 * W'.a₄ * P x ^ 3 * P z - 7 * W'.a₂ * W'.a₄ * P x ^ 3 * P z
          + 3 * W'.a₁ ^ 2 * P x ^ 2 * P y ^ 2 - 3 * W'.a₂ * P x ^ 2 * P y ^ 2
          + 3 * W'.a₁ * W'.a₄ * P x ^ 2 * P y * P z - 3 * W'.a₂ * W'.a₃ * P x ^ 2 * P y * P z
          - 3 * W'.a₂ * W'.a₃ ^ 2 * P x ^ 2 * P z ^ 2 - 9 * W'.a₂ * W'.a₆ * P x ^ 2 * P z ^ 2
          - 6 * W'.a₄ ^ 2 * P x ^ 2 * P z ^ 2 + 3 * W'.a₁ * P x * P y ^ 3
          + 9 * W'.a₁ * W'.a₆ * P x * P y * P z ^ 2 - W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * P x * P z ^ 3
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P x * P z ^ 3
          + 3 * W'.a₁ * W'.a₃ * W'.a₆ * P x * P z ^ 3 - W'.a₂ ^ 2 * W'.a₃ ^ 2 * P x * P z ^ 3
          - 4 * W'.a₂ ^ 2 * W'.a₆ * P x * P z ^ 3 + W'.a₂ * W'.a₄ ^ 2 * P x * P z ^ 3
          - 3 * W'.a₃ ^ 2 * W'.a₄ * P x * P z ^ 3 - 12 * W'.a₄ * W'.a₆ * P x * P z ^ 3
          + W'.a₁ ^ 3 * W'.a₆ * P y * P z ^ 3 - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * P y * P z ^ 3
          + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * P y * P z ^ 3 + 4 * W'.a₁ * W'.a₂ * W'.a₆ * P y * P z ^ 3
          - W'.a₁ * W'.a₄ ^ 2 * P y * P z ^ 3 - W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * P z ^ 4
          + W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * P z ^ 4 - W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * P z ^ 4
          - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P z ^ 4 + W'.a₄ ^ 3 * P z ^ 4) + Q y * (6 * W'.a₃ * P x ^ 4
          + W'.a₁ ^ 2 * P x ^ 3 * P y + W'.a₂ * P x ^ 3 * P y + W'.a₁ ^ 2 * W'.a₃ * P x ^ 3 * P z
          + 7 * W'.a₂ * W'.a₃ * P x ^ 3 * P z + 3 * W'.a₁ * P x ^ 2 * P y ^ 2
          + 3 * W'.a₄ * P x ^ 2 * P y * P z + 3 * W'.a₁ * W'.a₃ ^ 2 * P x ^ 2 * P z ^ 2
          + 9 * W'.a₃ * W'.a₄ * P x ^ 2 * P z ^ 2 + 3 * P x * P y ^ 3
          + 9 * W'.a₆ * P x * P y * P z ^ 2 + 3 * W'.a₃ ^ 3 * P x * P z ^ 3
          + 15 * W'.a₃ * W'.a₆ * P x * P z ^ 3 + W'.a₁ ^ 2 * W'.a₆ * P y * P z ^ 3
          - W'.a₁ * W'.a₃ * W'.a₄ * P y * P z ^ 3 + W'.a₂ * W'.a₃ ^ 2 * P y * P z ^ 3
          + 4 * W'.a₂ * W'.a₆ * P y * P z ^ 3 - W'.a₄ ^ 2 * P y * P z ^ 3
          + W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * P z ^ 4 - W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * P z ^ 4
          + W'.a₂ * W'.a₃ ^ 3 * P z ^ 4 + 4 * W'.a₂ * W'.a₃ * W'.a₆ * P z ^ 4
          - W'.a₃ * W'.a₄ ^ 2 * P z ^ 4) + Q z * (-W'.a₁ ^ 2 * W'.a₄ * P x ^ 4
          - W'.a₂ * W'.a₄ * P x ^ 4 + 3 * W'.a₃ ^ 2 * P x ^ 4 - 9 * W'.a₆ * P x ^ 4
          + W'.a₁ ^ 2 * W'.a₃ * P x ^ 3 * P y - 3 * W'.a₁ * W'.a₄ * P x ^ 3 * P y
          + W'.a₂ * W'.a₃ * P x ^ 3 * P y - 3 * W'.a₁ ^ 2 * W'.a₆ * P x ^ 3 * P z
          - 3 * W'.a₁ * W'.a₃ * W'.a₄ * P x ^ 3 * P z + 3 * W'.a₂ * W'.a₃ ^ 2 * P x ^ 3 * P z
          - 12 * W'.a₂ * W'.a₆ * P x ^ 3 * P z - 3 * W'.a₄ ^ 2 * P x ^ 3 * P z
          + 3 * W'.a₁ * W'.a₃ * P x ^ 2 * P y ^ 2 - 3 * W'.a₄ * P x ^ 2 * P y ^ 2
          - 9 * W'.a₁ * W'.a₃ * W'.a₆ * P x ^ 2 * P z ^ 2 - 27 * W'.a₄ * W'.a₆ * P x ^ 2 * P z ^ 2
          + 3 * W'.a₃ * P x * P y ^ 3 + 9 * W'.a₃ * W'.a₆ * P x * P y * P z ^ 2
          - W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * P x * P z ^ 3 + W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * P x * P z ^ 3
          - W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * P x * P z ^ 3 - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P x * P z ^ 3
          - 6 * W'.a₃ ^ 2 * W'.a₆ * P x * P z ^ 3 + W'.a₄ ^ 3 * P x * P z ^ 3
          - 36 * W'.a₆ ^ 2 * P x * P z ^ 3 + W'.a₁ ^ 2 * W'.a₃ * W'.a₆ * P y * P z ^ 3
          - W'.a₁ * W'.a₃ ^ 2 * W'.a₄ * P y * P z ^ 3 + W'.a₂ * W'.a₃ ^ 3 * P y * P z ^ 3
          + 4 * W'.a₂ * W'.a₃ * W'.a₆ * P y * P z ^ 3 - W'.a₃ * W'.a₄ ^ 2 * P y * P z ^ 3
          - 3 * W'.a₁ ^ 2 * W'.a₆ ^ 2 * P z ^ 4 + 3 * W'.a₁ * W'.a₃ * W'.a₄ * W'.a₆ * P z ^ 4
          - 3 * W'.a₂ * W'.a₃ ^ 2 * W'.a₆ * P z ^ 4 - 12 * W'.a₂ * W'.a₆ ^ 2 * P z ^ 4
          + 3 * W'.a₄ ^ 2 * W'.a₆ * P z ^ 4)) := sorry

theorem negAddY_mul_dblAddZ_sub_addZ_mul_negY_dblAddXYZ (P Q : Fin 3 → R) :
    W'.negAddY P Q * W'.dblAddZ P Q - W'.addZ P Q * W'.negY (W'.dblAddXYZ P Q) =
      MvPolynomial.eval P W'.polynomial * (P x * (3 * W'.a₁ ^ 2 * Q x ^ 4 + 6 * W'.a₂ * Q x ^ 4
          + 6 * W'.a₁ * Q x ^ 3 * Q y + W'.a₁ ^ 2 * W'.a₂ * Q x ^ 3 * Q z
          + 9 * W'.a₁ * W'.a₃ * Q x ^ 3 * Q z + 4 * W'.a₂ ^ 2 * Q x ^ 3 * Q z
          + 12 * W'.a₄ * Q x ^ 3 * Q z + 9 * Q x ^ 2 * Q y ^ 2
          - 3 * W'.a₁ * W'.a₂ * Q x ^ 2 * Q y * Q z + 9 * W'.a₃ * Q x ^ 2 * Q y * Q z
          + 3 * W'.a₁ * W'.a₂ * W'.a₃ * Q x ^ 2 * Q z ^ 2 + 9 * W'.a₂ * W'.a₄ * Q x ^ 2 * Q z ^ 2
          + 9 * W'.a₃ ^ 2 * Q x ^ 2 * Q z ^ 2 + 27 * W'.a₆ * Q x ^ 2 * Q z ^ 2
          + 3 * W'.a₁ ^ 2 * Q x * Q y ^ 2 * Q z - 6 * W'.a₁ * W'.a₄ * Q x * Q y * Q z ^ 2
          + 3 * W'.a₁ ^ 2 * W'.a₆ * Q x * Q z ^ 3 - 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q x * Q z ^ 3
          + 6 * W'.a₂ * W'.a₃ ^ 2 * Q x * Q z ^ 3 + 24 * W'.a₂ * W'.a₆ * Q x * Q z ^ 3
          + 3 * W'.a₁ * Q y ^ 3 * Q z + 3 * W'.a₁ * W'.a₃ * Q y ^ 2 * Q z ^ 2
          - 3 * W'.a₄ * Q y ^ 2 * Q z ^ 2 - 3 * W'.a₁ * W'.a₆ * Q y * Q z ^ 3
          - 3 * W'.a₃ * W'.a₄ * Q y * Q z ^ 3 + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q z ^ 4
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q z ^ 4 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q z ^ 4
          + 4 * W'.a₂ ^ 2 * W'.a₆ * Q z ^ 4 - W'.a₂ * W'.a₄ ^ 2 * Q z ^ 4
          + 3 * W'.a₄ * W'.a₆ * Q z ^ 4) + P z * (W'.a₁ ^ 2 * W'.a₂ * Q x ^ 4 + W'.a₂ ^ 2 * Q x ^ 4
          - W'.a₁ ^ 3 * Q x ^ 3 * Q y + 2 * W'.a₁ * W'.a₂ * Q x ^ 3 * Q y
          + W'.a₁ ^ 2 * W'.a₄ * Q x ^ 3 * Q z + 3 * W'.a₁ * W'.a₂ * W'.a₃ * Q x ^ 3 * Q z
          + 4 * W'.a₂ * W'.a₄ * Q x ^ 3 * Q z - 3 * W'.a₁ ^ 2 * Q x ^ 2 * Q y ^ 2
          + 3 * W'.a₂ * Q x ^ 2 * Q y ^ 2 - 3 * W'.a₁ ^ 2 * W'.a₃ * Q x ^ 2 * Q y * Q z
          + 3 * W'.a₂ * W'.a₃ * Q x ^ 2 * Q y * Q z + 3 * W'.a₁ * W'.a₃ * W'.a₄ * Q x ^ 2 * Q z ^ 2
          + 3 * W'.a₂ * W'.a₃ ^ 2 * Q x ^ 2 * Q z ^ 2 + 9 * W'.a₂ * W'.a₆ * Q x ^ 2 * Q z ^ 2
          + 3 * W'.a₄ ^ 2 * Q x ^ 2 * Q z ^ 2 - 3 * W'.a₁ * Q x * Q y ^ 3
          - 3 * W'.a₁ * W'.a₃ * Q x * Q y ^ 2 * Q z + 3 * W'.a₄ * Q x * Q y ^ 2 * Q z
          - 3 * W'.a₁ * W'.a₃ ^ 2 * Q x * Q y * Q z ^ 2 - 9 * W'.a₁ * W'.a₆ * Q x * Q y * Q z ^ 2
          + 3 * W'.a₃ * W'.a₄ * Q x * Q y * Q z ^ 2 + W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * Q x * Q z ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * Q x * Q z ^ 3 + W'.a₂ ^ 2 * W'.a₃ ^ 2 * Q x * Q z ^ 3
          + 4 * W'.a₂ ^ 2 * W'.a₆ * Q x * Q z ^ 3 - W'.a₂ * W'.a₄ ^ 2 * Q x * Q z ^ 3
          + 3 * W'.a₃ ^ 2 * W'.a₄ * Q x * Q z ^ 3 + 9 * W'.a₄ * W'.a₆ * Q x * Q z ^ 3
          - W'.a₁ ^ 3 * W'.a₆ * Q y * Q z ^ 3 + W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * Q y * Q z ^ 3
          - W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * Q y * Q z ^ 3 - 4 * W'.a₁ * W'.a₂ * W'.a₆ * Q y * Q z ^ 3
          + W'.a₁ * W'.a₄ ^ 2 * Q y * Q z ^ 3 + W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * Q z ^ 4
          - W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * Q z ^ 4 + W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * Q z ^ 4
          + 4 * W'.a₂ * W'.a₄ * W'.a₆ * Q z ^ 4 - W'.a₄ ^ 3 * Q z ^ 4))
      + MvPolynomial.eval Q W'.polynomial * (Q x * (-3 * W'.a₁ ^ 2 * P x ^ 4 - 6 * W'.a₂ * P x ^ 4
          - 9 * W'.a₁ * P x ^ 3 * P y - W'.a₁ ^ 2 * W'.a₂ * P x ^ 3 * P z
          - 9 * W'.a₁ * W'.a₃ * P x ^ 3 * P z - 4 * W'.a₂ ^ 2 * P x ^ 3 * P z
          - 9 * W'.a₄ * P x ^ 3 * P z - 9 * P x ^ 2 * P y ^ 2 - 9 * W'.a₃ * P x ^ 2 * P y * P z
          - 3 * W'.a₁ * W'.a₂ * W'.a₃ * P x ^ 2 * P z ^ 2 - 6 * W'.a₂ * W'.a₄ * P x ^ 2 * P z ^ 2
          - 9 * W'.a₃ ^ 2 * P x ^ 2 * P z ^ 2 - 27 * W'.a₆ * P x ^ 2 * P z ^ 2
          - 3 * W'.a₁ ^ 2 * W'.a₆ * P x * P z ^ 3 + 3 * W'.a₁ * W'.a₃ * W'.a₄ * P x * P z ^ 3
          - 6 * W'.a₂ * W'.a₃ ^ 2 * P x * P z ^ 3 - 24 * W'.a₂ * W'.a₆ * P x * P z ^ 3
          + 3 * W'.a₄ ^ 2 * P x * P z ^ 3 - W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * P z ^ 4
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P z ^ 4 - W'.a₂ ^ 2 * W'.a₃ ^ 2 * P z ^ 4
          - 4 * W'.a₂ ^ 2 * W'.a₆ * P z ^ 4 + W'.a₂ * W'.a₄ ^ 2 * P z ^ 4)
          + Q y * (3 * W'.a₁ * P x ^ 4 + W'.a₁ ^ 3 * P x ^ 3 * P z
          + 4 * W'.a₁ * W'.a₂ * P x ^ 3 * P z + 3 * W'.a₁ ^ 2 * W'.a₃ * P x ^ 2 * P z ^ 2
          + 6 * W'.a₁ * W'.a₄ * P x ^ 2 * P z ^ 2 + 3 * W'.a₁ * W'.a₃ ^ 2 * P x * P z ^ 3
          + 12 * W'.a₁ * W'.a₆ * P x * P z ^ 3 + W'.a₁ ^ 3 * W'.a₆ * P z ^ 4
          - W'.a₁ ^ 2 * W'.a₃ * W'.a₄ * P z ^ 4 + W'.a₁ * W'.a₂ * W'.a₃ ^ 2 * P z ^ 4
          + 4 * W'.a₁ * W'.a₂ * W'.a₆ * P z ^ 4 - W'.a₁ * W'.a₄ ^ 2 * P z ^ 4)
          + Q z * (-W'.a₁ ^ 2 * W'.a₂ * P x ^ 4 - W'.a₂ ^ 2 * P x ^ 4 - 3 * W'.a₄ * P x ^ 4
          - 3 * W'.a₁ * W'.a₂ * P x ^ 3 * P y - W'.a₁ ^ 2 * W'.a₄ * P x ^ 3 * P z
          - 3 * W'.a₁ * W'.a₂ * W'.a₃ * P x ^ 3 * P z - 7 * W'.a₂ * W'.a₄ * P x ^ 3 * P z
          - 3 * W'.a₂ * P x ^ 2 * P y ^ 2 - 3 * W'.a₂ * W'.a₃ * P x ^ 2 * P y * P z
          - 3 * W'.a₁ * W'.a₃ * W'.a₄ * P x ^ 2 * P z ^ 2
          - 3 * W'.a₂ * W'.a₃ ^ 2 * P x ^ 2 * P z ^ 2 - 9 * W'.a₂ * W'.a₆ * P x ^ 2 * P z ^ 2
          - 6 * W'.a₄ ^ 2 * P x ^ 2 * P z ^ 2 - W'.a₁ ^ 2 * W'.a₂ * W'.a₆ * P x * P z ^ 3
          + W'.a₁ * W'.a₂ * W'.a₃ * W'.a₄ * P x * P z ^ 3 - W'.a₂ ^ 2 * W'.a₃ ^ 2 * P x * P z ^ 3
          - 4 * W'.a₂ ^ 2 * W'.a₆ * P x * P z ^ 3 + W'.a₂ * W'.a₄ ^ 2 * P x * P z ^ 3
          - 3 * W'.a₃ ^ 2 * W'.a₄ * P x * P z ^ 3 - 12 * W'.a₄ * W'.a₆ * P x * P z ^ 3
          - W'.a₁ ^ 2 * W'.a₄ * W'.a₆ * P z ^ 4 + W'.a₁ * W'.a₃ * W'.a₄ ^ 2 * P z ^ 4
          - W'.a₂ * W'.a₃ ^ 2 * W'.a₄ * P z ^ 4 - 4 * W'.a₂ * W'.a₄ * W'.a₆ * P z ^ 4
          + W'.a₄ ^ 3 * P z ^ 4)) := sorry

end WeierstrassCurve.Projective

-- EXPORT: WeierstrassCurve.Projective.dblAddX WeierstrassCurve.Projective.dblAddY WeierstrassCurve.Projective.dblAddZ WeierstrassCurve.Projective.dblAddXYZ WeierstrassCurve.Projective.dblAddXYZ_X WeierstrassCurve.Projective.dblAddXYZ_Y WeierstrassCurve.Projective.dblAddXYZ_Z WeierstrassCurve.Projective.addX_mul_dblAddZ_sub_addZ_mul_dblAddX WeierstrassCurve.Projective.addX_mul_negY_dblAddXYZ_sub_negAddY_mul_dblAddX WeierstrassCurve.Projective.negAddY_mul_dblAddZ_sub_addZ_mul_negY_dblAddXYZ
