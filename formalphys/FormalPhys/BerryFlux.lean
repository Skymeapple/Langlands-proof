import Mathlib

/-!
# Berry flux of a massive Dirac cone: the half-quantized Chern number

For a two-band Hamiltonian `H(k) = d(k)·σ` the lower-band Berry curvature is
`F = ½ n·(∂ₓn × ∂ᵧn)` with `n = d/|d|`, and the Chern number is `(1/2π)∫F`.

* `triple_normalize`: if `∂n = ∂d/|d| − (d·∂d) d/|d|³` (the derivative of `d/|d|`), then
  `n·(∂ₓn × ∂ᵧn) = d·(∂ₓd × ∂ᵧd)/|d|³`: the curvature can be computed from `d`.
* `dirac_triple`: for the massive Dirac cone `d(k) = (kₓ, k_y, m)`, `d·(∂ₓd × ∂ᵧd) = m`, so
  `F(k) = m / (2 |d(k)|³)` (`F`).
* `radial_integral`: `∫₀^∞ r / (r² + m²)^{3/2} dr = 1/|m|`.
* `berry_flux`: **`∫_{ℝ²} F d²k = π · m/|m|`**, i.e. the Chern number of a massive Dirac cone
  is `±1/2`, by polar coordinates;
* `flux_jump`: as `m` changes sign the flux jumps by exactly `2π`: the Chern number changes by
  one unit at a Dirac gap closing, which is how the QWZ Chern numbers of `QWZChern.lean` change
  at `m = 0, ±2`.
-/

noncomputable section

open Real MeasureTheory Set Filter Topology

namespace FormalPhys.BerryFlux

open Matrix

/-- Normalizing `d` rescales the triple product by `|d|³`. -/
theorem triple_normalize (d a b : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) :
    let n := r⁻¹ • d
    let na := r⁻¹ • a - ((d ⬝ᵥ a) / r ^ 3) • d
    let nb := r⁻¹ • b - ((d ⬝ᵥ b) / r ^ 3) • d
    n ⬝ᵥ (na ×₃ nb) = d ⬝ᵥ (a ×₃ b) / r ^ 3 := by
  intro n na nb
  simp only [n, na, nb, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  field_simp
  ring

/-- For `d = (kₓ, k_y, m)`: `∂ₓd = e₁`, `∂ᵧd = e₂`, and `d·(e₁ × e₂) = m`. -/
theorem dirac_triple (kx ky m : ℝ) : ![kx, ky, m] ⬝ᵥ (![1, 0, 0] ×₃ ![0, 1, 0]) = m := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- The Berry curvature of the massive Dirac cone. -/
def F (m : ℝ) (k : ℝ × ℝ) : ℝ := m / (2 * √(k.1 ^ 2 + k.2 ^ 2 + m ^ 2) ^ 3)

lemma hasDerivAt_G {m : ℝ} (hm : m ≠ 0) (r : ℝ) :
    HasDerivAt (fun r => -(√(r ^ 2 + m ^ 2))⁻¹) (r / √(r ^ 2 + m ^ 2) ^ 3) r := by
  have hpos : 0 < r ^ 2 + m ^ 2 := by positivity
  have hs : HasDerivAt (fun r => √(r ^ 2 + m ^ 2)) ((2 * r) / (2 * √(r ^ 2 + m ^ 2))) r := by
    have := ((hasDerivAt_pow 2 r).add_const (m ^ 2)).sqrt hpos.ne'
    simpa using this
  have hsq : √(r ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq2 : √(r ^ 2 + m ^ 2) ^ 2 = r ^ 2 + m ^ 2 := Real.sq_sqrt hpos.le
  convert (hs.inv hsq).neg using 1
  field_simp
  linear_combination (-2 * r * √(r ^ 2 + m ^ 2)) * hsq2

/-- `∫₀^∞ r/(r² + m²)^{3/2} dr = 1/|m|`. -/
theorem radial_integral {m : ℝ} (hm : m ≠ 0) :
    ∫ r in Ioi (0 : ℝ), r / √(r ^ 2 + m ^ 2) ^ 3 = 1 / |m| := by
  have hlim : Tendsto (fun r : ℝ => -(√(r ^ 2 + m ^ 2))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 2 + m ^ 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    have hsqrt : Tendsto (fun x : ℝ => √x) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun x hx => ?_⟩
      calc b ≤ |b| := le_abs_self b
        _ = √(b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ √x := Real.sqrt_le_sqrt hx
    have h2 := (tendsto_inv_atTop_zero.comp (hsqrt.comp h1)).neg
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (g := fun r => -(√(r ^ 2 + m ^ 2))⁻¹)
    ((hasDerivAt_G hm 0).continuousAt.continuousWithinAt) (fun r _ => hasDerivAt_G hm r)
    (fun r hr => by have : (0 : ℝ) < r := hr; positivity) hlim]
  simp [Real.sqrt_sq_eq_abs]

/-- **The Berry flux of a massive Dirac cone is `π m/|m|`**: Chern number `±1/2`. -/
theorem berry_flux {m : ℝ} (hm : m ≠ 0) : ∫ k, F m k = π * (m / |m|) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have e : ∀ p : ℝ × ℝ, p.1 • F m (polarCoord.symm p) =
      (m / 2 * (p.1 / √(p.1 ^ 2 + m ^ 2) ^ 3)) * (fun _ => (1 : ℝ)) p.2 := by
    intro p
    simp only [polarCoord_symm_apply, F, smul_eq_mul, mul_one]
    rw [show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 by
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]]
    have : √(p.1 ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
    ring
  simp_rw [e]
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r => m / 2 * (r / √(r ^ 2 + m ^ 2) ^ 3)) (fun _ => (1 : ℝ)) (Ioi 0) (Ioo (-π) π)
  simp only [mul_one] at h
  rw [Measure.volume_eq_prod]
  simp only [mul_one]
  rw [h, integral_mul_left, radial_integral hm]
  simp only [integral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, smul_eq_mul, mul_one]
  rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]
  field_simp
  ring

/-- **The flux jumps by `2π` when the mass changes sign**: the Chern number changes by one. -/
theorem flux_jump {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : m₂ < 0) :
    (∫ k, F m₁ k) - (∫ k, F m₂ k) = 2 * π := by
  rw [berry_flux h₁.ne', berry_flux h₂.ne, abs_of_pos h₁, abs_of_neg h₂, div_self h₁.ne',
    div_neg, div_self h₂.ne]
  ring

end FormalPhys.BerryFlux
