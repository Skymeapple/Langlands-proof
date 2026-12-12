import Mathlib

/-!
# Schwarzschild geodesics: circular orbits and the ISCO (`G = c = 1`, unit mass test body)

Radial motion of a massive particle with conserved angular momentum `L` is governed by
the effective potential `V(r) = (1 − 2M/r)(1 + L²/r²)`
`= 1 − 2M/r + L²/r² − 2ML²/r³`.

* `V'` and `V''` are computed by `HasDerivAt`;
* circular orbits (`V' = 0`) exist at radius `r` with `L² = M r²/(r − 3M)`;
* **innermost stable circular orbit**: at `r = 6M`, `L² = 12M²`, both `V' = 0` and
  `V'' = 0` (marginal stability);
* the ISCO energy is `E² = V = 8/9`, so accretion releases `1 − √(8/9) ≈ 5.7%` of the
  rest mass.
-/

open Real

noncomputable section

namespace FormalPhys.Geodesics

def V (M L r : ℝ) : ℝ := 1 - 2 * M * r⁻¹ + L ^ 2 * (r⁻¹) ^ 2 - 2 * M * L ^ 2 * (r⁻¹) ^ 3

def V1 (M L r : ℝ) : ℝ := 2 * M / r ^ 2 - 2 * L ^ 2 / r ^ 3 + 6 * M * L ^ 2 / r ^ 4

def V2 (M L r : ℝ) : ℝ := -4 * M / r ^ 3 + 6 * L ^ 2 / r ^ 4 - 24 * M * L ^ 2 / r ^ 5

theorem V_deriv (M L r : ℝ) (hr : r ≠ 0) : HasDerivAt (V M L) (V1 M L r) r := by
  have hi := hasDerivAt_inv hr
  have := ((((hi.const_mul (2 * M)).const_sub 1).add ((hi.pow 2).const_mul (L ^ 2))).sub
    ((hi.pow 3).const_mul (2 * M * L ^ 2)))
  unfold V V1
  convert this using 1
  norm_num
  field_simp
  ring

theorem V1_deriv (M L r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => V1 M L r) (V2 M L r) r := by
  have hi := hasDerivAt_inv hr
  have h : (fun r => V1 M L r) =
      fun r => 2 * M * (r⁻¹) ^ 2 - 2 * L ^ 2 * (r⁻¹) ^ 3 + 6 * M * L ^ 2 * (r⁻¹) ^ 4 := by
    funext x; simp only [V1]; field_simp
  rw [h]
  have := (((hi.pow 2).const_mul (2 * M)).sub ((hi.pow 3).const_mul (2 * L ^ 2))).add
    ((hi.pow 4).const_mul (6 * M * L ^ 2))
  convert this using 1
  unfold V2; field_simp; ring

/-- Circular orbits: `V'(r) = 0` when `L² (r − 3M) = M r²`. -/
theorem circular_orbit (M L r : ℝ) (hr : r ≠ 0) (h : L ^ 2 * (r - 3 * M) = M * r ^ 2) :
    V1 M L r = 0 := by
  have e : V1 M L r = (-2 * (L ^ 2 * (r - 3 * M) - M * r ^ 2)) / r ^ 4 := by
    unfold V1; field_simp; ring
  rw [e, h, sub_self, mul_zero, zero_div]

/-- **ISCO** at `r = 6M`, `L² = 12M²`: both `V' = 0` and `V'' = 0`. -/
theorem isco (M L : ℝ) (hM : M ≠ 0) (hL : L ^ 2 = 12 * M ^ 2) :
    V1 M L (6 * M) = 0 ∧ V2 M L (6 * M) = 0 := by
  constructor
  · unfold V1; rw [hL]; field_simp; ring
  · unfold V2; rw [hL]; field_simp; ring

/-- ISCO specific energy: `E² = V(6M) = 8/9`. -/
theorem isco_energy (M L : ℝ) (hM : M ≠ 0) (hL : L ^ 2 = 12 * M ^ 2) :
    V M L (6 * M) = 8 / 9 := by
  unfold V; rw [hL]; field_simp; ring

end FormalPhys.Geodesics
