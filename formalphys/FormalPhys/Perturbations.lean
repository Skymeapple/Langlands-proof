import Mathlib

/-!
# Cosmological perturbation theory: growth of structure

In a flat matter-dominated universe (`a ∝ t^{2/3}`, `H = 2/(3t)`, `4πGρ = 3H²/2`) a small
density contrast `δ` obeys the linearized Newtonian growth equation

  `δ'' + 2H δ' − 4πGρ δ = 0`,  i.e.  `δ'' + (4/(3t)) δ' − (2/(3t²)) δ = 0`.

Its two independent solutions are the **growing mode** `δ = t^{2/3} ∝ a` and the
**decaying mode** `δ = t^{−1}`: perturbations grow in proportion to the scale factor —
gravitational instability, the origin of galaxies and clusters.
-/

open Real

noncomputable section

namespace FormalPhys.Perturbations

/-- Derivative of a real power on `t > 0`. -/
theorem rpow_deriv (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => t ^ p) (p * t ^ (p - 1)) t :=
  hasDerivAt_rpow_const (Or.inl ht.ne')

/-- The growth operator applied to `t^p` is `(p(p−1) + 4p/3 − 2/3) t^{p−2}`. -/
theorem growth_operator (p t : ℝ) (ht : 0 < t) :
    p * (p - 1) * t ^ (p - 2) + 4 / (3 * t) * (p * t ^ (p - 1)) - 2 / (3 * t ^ 2) * t ^ p =
      (p * (p - 1) + 4 * p / 3 - 2 / 3) * t ^ (p - 2) := by
  have h1 : t ^ (p - 1) = t * t ^ (p - 2) := by
    rw [show p - 1 = 1 + (p - 2) by ring, rpow_add ht, rpow_one]
  have h2 : t ^ p = t ^ 2 * t ^ (p - 2) := by
    rw [show p = 2 + (p - 2) by ring, rpow_add ht, rpow_two]; ring_nf
  rw [h1, h2]; field_simp; ring

/-- Second derivative of `t^p`. -/
theorem rpow_second_deriv (p t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => p * t ^ (p - 1)) (p * (p - 1) * t ^ (p - 2)) t := by
  have := (rpow_deriv (p - 1) t ht).const_mul p
  convert this using 1; ring_nf

/-- **Growing mode** `δ = t^{2/3}` solves the growth equation. -/
theorem growing_mode (t : ℝ) (ht : 0 < t) :
    (2/3 : ℝ) * (2/3 - 1) * t ^ ((2/3 : ℝ) - 2) + 4 / (3 * t) * ((2/3) * t ^ ((2/3 : ℝ) - 1))
      - 2 / (3 * t ^ 2) * t ^ (2/3 : ℝ) = 0 := by
  rw [growth_operator _ t ht]; norm_num

/-- **Decaying mode** `δ = t^{−1}` solves the growth equation. -/
theorem decaying_mode (t : ℝ) (ht : 0 < t) :
    (-1 : ℝ) * (-1 - 1) * t ^ ((-1 : ℝ) - 2) + 4 / (3 * t) * ((-1) * t ^ ((-1 : ℝ) - 1))
      - 2 / (3 * t ^ 2) * t ^ (-1 : ℝ) = 0 := by
  rw [growth_operator _ t ht]; norm_num

/-- These are the only power-law modes: `t^p` solves the equation iff `p = 2/3` or `p = −1`. -/
theorem power_modes (p : ℝ) : p * (p - 1) + 4 * p / 3 - 2 / 3 = 0 ↔ p = 2/3 ∨ p = -1 := by
  constructor
  · intro h
    have : (p - 2/3) * (p + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- The growing mode tracks the scale factor: `δ ∝ a` with `a = t^{2/3}`. -/
theorem growth_tracks_scale_factor (t₁ t₂ : ℝ) (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    t₂ ^ (2/3 : ℝ) / t₁ ^ (2/3 : ℝ) = (t₂ / t₁) ^ (2/3 : ℝ) := by
  rw [div_rpow h₂.le h₁.le]

end FormalPhys.Perturbations
