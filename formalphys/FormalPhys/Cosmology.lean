import Mathlib

/-!
# Cosmology: Friedmann equations for a flat universe (`G = c = 1`)

For a perfect fluid with equation of state `P = w ρ` (`w > −1`), the power-law scale factor
`a(t) = t^p` with `p = 2/(3(1+w))` and density `ρ(t) = ρ₀/t²`, `ρ₀ = 3p²/(8π)`, satisfies

* the Friedmann equation `H² = (8π/3) ρ`, with Hubble rate `H = ȧ/a = p/t`;
* the continuity equation `ρ̇ + 3H(1+w)ρ = 0`;
* the acceleration equation `ä/a = −(4π/3)(ρ + 3P)`.

Special cases: matter (`w = 0`, `a ∝ t^{2/3}`) and radiation (`w = 1/3`, `a ∝ t^{1/2}`)
decelerate. De Sitter (`w = −1`, `a = e^{Ht}`) has constant density and accelerates.
-/

open Real

noncomputable section

namespace FormalPhys.Cosmology

/-- Hubble rate of a power-law scale factor: `(t^p)' / t^p = p/t`. -/
theorem power_law_hubble (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => t ^ p) (p * t ^ (p - 1)) t ∧ p * t ^ (p - 1) / t ^ p = p / t := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl ht.ne'), ?_⟩
  rw [Real.rpow_sub_one ht.ne']
  have : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
  field_simp; ring

/-- Second derivative of the scale factor. -/
theorem power_law_accel (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => p * t ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t ∧
    p * ((p - 1) * t ^ (p - 1 - 1)) / t ^ p = p * (p - 1) / t ^ 2 := by
  refine ⟨(Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p, ?_⟩
  rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one ht.ne']
  have : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht p).ne'
  field_simp; ring

/-- **Friedmann equation** for `w > −1`: with `p = 2/(3(1+w))`, `ρ = ρ₀/t²`,
`ρ₀ = 3p²/(8π)`, we have `(p/t)² = (8π/3) ρ`. -/
theorem friedmann (w t : ℝ) (hw : -1 < w) (ht : 0 < t) :
    let p := 2 / (3 * (1 + w))
    let ρ := 3 * p ^ 2 / (8 * π) / t ^ 2
    (p / t) ^ 2 = 8 * π / 3 * ρ := by
  intro p ρ
  have : (0 : ℝ) < π := pi_pos
  have h1 : (1 + w) ≠ 0 := by linarith
  simp only [ρ, p]
  field_simp; ring

/-- **Continuity equation** `ρ̇ + 3H(1+w)ρ = 0` (energy conservation of the fluid). -/
theorem continuity (w t : ℝ) (hw : -1 < w) (ht : 0 < t) :
    let p := 2 / (3 * (1 + w))
    let ρ₀ := 3 * p ^ 2 / (8 * π)
    HasDerivAt (fun t => ρ₀ / t ^ 2) (-(2 * ρ₀) / t ^ 3) t ∧
      -(2 * ρ₀) / t ^ 3 + 3 * (p / t) * (1 + w) * (ρ₀ / t ^ 2) = 0 := by
  intro p ρ₀
  have h1 : (1 + w) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · have := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).const_mul ρ₀
    convert this using 1; field_simp; ring
  · simp only [p]; field_simp; ring

/-- **Acceleration equation** `ä/a = −(4π/3)(ρ + 3P)` with `P = wρ`. -/
theorem acceleration (w t : ℝ) (hw : -1 < w) (ht : 0 < t) :
    let p := 2 / (3 * (1 + w))
    let ρ := 3 * p ^ 2 / (8 * π) / t ^ 2
    p * (p - 1) / t ^ 2 = -(4 * π / 3) * (ρ + 3 * (w * ρ)) := by
  intro p ρ
  have h1 : (1 + w) ≠ 0 := by linarith
  have : (0 : ℝ) < π := pi_pos
  simp only [ρ, p]
  field_simp; ring

/-- Matter and radiation decelerate: `ä < 0` since `0 < p < 1`. -/
theorem matter_radiation_decelerate (w : ℝ) (hw : 0 ≤ w) (t : ℝ) (ht : 0 < t) :
    2 / (3 * (1 + w)) * (2 / (3 * (1 + w)) - 1) / t ^ 2 < 0 := by
  have hp : 0 < 2 / (3 * (1 + w)) := by positivity
  have hp1 : 2 / (3 * (1 + w)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact mul_neg_of_pos_of_neg hp (by linarith)

/-- **De Sitter** (`w = −1`): `a = e^{Ht}` has constant Hubble rate `H`, constant density
`ρ = 3H²/(8π)` solving the Friedmann equation, and accelerates: `ä/a = H² > 0`. -/
theorem de_sitter (Hc t : ℝ) (hH : Hc ≠ 0) :
    HasDerivAt (fun t => exp (Hc * t)) (Hc * exp (Hc * t)) t ∧
    Hc * exp (Hc * t) / exp (Hc * t) = Hc ∧
    Hc ^ 2 = 8 * π / 3 * (3 * Hc ^ 2 / (8 * π)) ∧
    0 < Hc ^ 2 := by
  have : (0 : ℝ) < π := pi_pos
  refine ⟨?_, by field_simp, by field_simp; ring, by positivity⟩
  have := ((hasDerivAt_id t).const_mul Hc).exp
  convert this using 1; simp; ring

end FormalPhys.Cosmology
