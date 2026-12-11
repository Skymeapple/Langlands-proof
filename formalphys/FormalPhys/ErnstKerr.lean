import Mathlib

/-!
# The Kerr solution of the Ernst equation

For stationary axisymmetric vacuum spacetimes, Einstein's equations reduce to the
**Ernst equation** for a complex potential `ξ`. In prolate spheroidal coordinates `(x, y)`:

`(ξξ̄ − 1) [∂ₓ((x²−1)∂ₓξ) + ∂_y((1−y²)∂_yξ)] = 2ξ̄ [(x²−1)(∂ₓξ)² + (1−y²)(∂_yξ)²]`.

* `kerr_ernst`: **the Kerr potential `ξ = p x + i q y` with `p² + q² = 1` solves it**,
  with every derivative computed (`hasDerivAt_x`, `hasDerivAt_y`, `flux_x`, `flux_y`);
* `boyer_lindquist`: the parameters are `p = σ/M`, `q = a/M` with `σ = √(M² − a²)`, and
  `x = (r − M)/σ`, `y = cos θ` (Boyer–Lindquist coordinates), so `p² + q² = 1` for
  `|a| ≤ M`;
* `schwarzschild`: `a = 0` gives `ξ = x`, the Schwarzschild potential.

The reduction of the vacuum equations to the Ernst equation is classical (Ernst 1968);
the full Ricci-flatness of the Kerr metric is checked by computer algebra in
`tools/kerr_ricci_check.py`.
-/

open Complex

namespace FormalPhys.ErnstKerr

/-- The Kerr Ernst potential. -/
noncomputable def ξ (p q x y : ℝ) : ℂ := p * x + I * (q * y)

theorem hasDerivAt_x (p q y x : ℝ) : HasDerivAt (fun x : ℝ => ξ p q x y) (p : ℂ) x := by
  have := ((hasDerivAt_id (x : ℂ)).const_mul (p : ℂ)).comp_ofReal
  unfold ξ
  simpa using this.add_const (I * (q * y))

theorem hasDerivAt_y (p q x y : ℝ) : HasDerivAt (fun y : ℝ => ξ p q x y) (I * q) y := by
  have := (((hasDerivAt_id (y : ℂ)).const_mul ((q : ℂ))).const_mul I).comp_ofReal
  unfold ξ
  simpa [mul_assoc] using this.const_add ((p : ℂ) * x)

/-- The radial flux `(x² − 1) ∂ₓξ` and its derivative. -/
theorem flux_x (p x : ℝ) :
    HasDerivAt (fun x : ℝ => ((x : ℂ) ^ 2 - 1) * p) (2 * (x : ℂ) * p) x := by
  have := (((hasDerivAt_id (x : ℂ)).pow 2).sub_const 1).mul_const (p : ℂ)
  simpa using this.comp_ofReal

/-- The angular flux `(1 − y²) ∂_yξ` and its derivative. -/
theorem flux_y (q y : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - (y : ℂ) ^ 2) * (I * q)) (-2 * (y : ℂ) * (I * q)) y := by
  have := (((hasDerivAt_id (y : ℂ)).pow 2).const_sub 1).mul_const (I * (q : ℂ))
  convert this.comp_ofReal using 1
  simp

/-- **Kerr solves the Ernst equation.** -/
theorem kerr_ernst {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (x y : ℝ) :
    let z := ξ p q x y
    (z * (starRingEnd ℂ) z - 1) * (2 * (x : ℂ) * p + -2 * (y : ℂ) * (I * q)) =
      2 * (starRingEnd ℂ) z * (((x : ℂ) ^ 2 - 1) * (p : ℂ) ^ 2 + (1 - (y : ℂ) ^ 2) * (I * q) ^ 2) := by
  intro z
  have hc : (starRingEnd ℂ) z = p * x - I * (q * y) := by
    simp [z, ξ, map_add, map_mul, conj_ofReal, conj_I]; ring
  have hpq' : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq
  rw [hc]
  simp only [z, ξ]
  linear_combination (2 * ((p : ℂ) * x - I * (q * y))) * hpq' -
    (2 * ((p : ℂ) * x - I * (q * y)) * (q : ℂ) ^ 2) * I_sq

/-- Boyer–Lindquist parameters: `p = σ/M`, `q = a/M` satisfy `p² + q² = 1` for `|a| ≤ M`. -/
theorem boyer_lindquist {M a : ℝ} (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2) :
    (Real.sqrt (M ^ 2 - a ^ 2) / M) ^ 2 + (a / M) ^ 2 = 1 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
  field_simp

/-- Schwarzschild (`a = 0`): `ξ = x`. -/
theorem schwarzschild (x y : ℝ) : ξ 1 0 x y = x := by simp [ξ]

end FormalPhys.ErnstKerr
