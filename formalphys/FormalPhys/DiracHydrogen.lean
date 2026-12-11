import Mathlib

/-!
# Relativistic hydrogen: the Dirac–Coulomb ground state

Units `ħ = c = 1`, potential `V = -a/r` with `a = Zα ∈ (0,1)`. For `κ = -1` (the `1s₁/₂` state)
the radial Dirac equations are

  `G' − G/r − (E + m + a/r) F = 0`,   `F' + F/r + (E − m + a/r) G = 0`.

They are solved exactly by `G = r^γ e^{−λr}` and `F = −c G`, with
`γ = √(1 − a²)`, `λ = m a`, `c = a/(1+γ)`. The energy eigenvalue is the Sommerfeld–Dirac value

  `E = m √(1 − (Zα)²)`.

Expanding the square root, `E ≤ m (1 − a²/2 − a⁴/8)`: the rest mass, then the Schrödinger
(Rydberg) binding `−m a²/2`, then a relativistic correction that lowers the level further.
-/

namespace FormalPhys.DiracHydrogen

open Real

variable (m a : ℝ)

noncomputable def γ : ℝ := Real.sqrt (1 - a ^ 2)
noncomputable def E : ℝ := m * γ a
noncomputable def c : ℝ := a / (1 + γ a)
noncomputable def G (r : ℝ) : ℝ := r ^ γ a * Real.exp (-(m * a) * r)
noncomputable def F (r : ℝ) : ℝ := -(c a) * G m a r

variable {m a}

theorem γ_sq (ha : a ^ 2 < 1) : γ a ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)

theorem γ_nonneg : 0 ≤ γ a := Real.sqrt_nonneg _

theorem hasDerivAt_G (r : ℝ) (hr : 0 < r) :
    HasDerivAt (G m a) ((γ a / r - m * a) * G m a r) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ γ a) (γ a * r ^ (γ a - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(m * a) * r)) (Real.exp (-(m * a) * r) * (-(m * a))) r := by
    have := ((hasDerivAt_id r).const_mul (-(m * a))).exp
    simpa using this
  convert h1.mul h2 using 1
  rw [Real.rpow_sub_one hr.ne', G]
  field_simp
  ring

theorem hasDerivAt_F (r : ℝ) (hr : 0 < r) :
    HasDerivAt (F m a) (-(c a) * ((γ a / r - m * a) * G m a r)) r :=
  (hasDerivAt_G r hr).const_mul _

/-- **The Dirac–Coulomb radial equations hold** for `G`, `F` at `E = m √(1 − (Zα)²)`. -/
theorem radial_dirac (ha : a ^ 2 < 1) (r : ℝ) (hr : 0 < r) :
    (γ a / r - m * a) * G m a r - G m a r / r - (E m a + m + a / r) * F m a r = 0 ∧
    -(c a) * ((γ a / r - m * a) * G m a r) + F m a r / r + (E m a - m + a / r) * G m a r = 0 := by
  have hγ := γ_sq ha
  have hpos : 0 < 1 + γ a := by linarith [γ_nonneg (a := a)]
  have hca : c a * a = 1 - γ a := by
    rw [c]; field_simp; nlinarith
  have hc1 : c a * (1 + γ a) = a := by rw [c]; field_simp
  simp only [F, E]
  constructor
  · have : (γ a / r - m * a) * G m a r - G m a r / r + (m * γ a + m + a / r) * (c a * G m a r) =
        G m a r / r * ((γ a - 1) + c a * a) + G m a r * m * (c a * (1 + γ a) - a) := by
      field_simp; ring
    linear_combination this + (G m a r / r) * hca + G m a r * m * hc1
  · have e : (m * γ a - m) + c a * (m * a) = m * (a ^ 2 + γ a ^ 2 - 1) / (1 + γ a) := by
      rw [c]; field_simp; ring
    have e0 : (m * γ a - m) + c a * (m * a) = 0 := by rw [e, hγ]; ring
    have : -(c a) * ((γ a / r - m * a) * G m a r) + -(c a) * G m a r / r
        + (m * γ a - m + a / r) * G m a r =
        G m a r / r * (a - c a * (1 + γ a)) + G m a r * ((m * γ a - m) + c a * (m * a)) := by
      field_simp; ring
    rw [this, e0, hc1]; ring

/-- The `1s₁/₂` energy lies below the rest mass by at least the Rydberg binding plus the
leading relativistic correction: `E ≤ m (1 − a²/2 − a⁴/8)`. -/
theorem energy_bound (hm : 0 ≤ m) (ha : a ^ 2 < 1) :
    E m a ≤ m * (1 - a ^ 2 / 2 - a ^ 4 / 8) := by
  have h0 : 0 ≤ 1 - a ^ 2 / 2 - a ^ 4 / 8 := by nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  have hle : γ a ≤ 1 - a ^ 2 / 2 - a ^ 4 / 8 := by
    rw [γ]
    calc Real.sqrt (1 - a ^ 2) ≤ Real.sqrt ((1 - a ^ 2 / 2 - a ^ 4 / 8) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg (a ^ 2), pow_nonneg (sq_nonneg a) 3])
      _ = 1 - a ^ 2 / 2 - a ^ 4 / 8 := Real.sqrt_sq h0
  rw [E]; exact mul_le_mul_of_nonneg_left hle hm

/-- The level is bound (`E < m`) yet stays positive (`E > 0`) for `0 < Zα < 1`. -/
theorem bound_state (hm : 0 < m) (ha0 : 0 < a ^ 2) (ha : a ^ 2 < 1) : 0 < E m a ∧ E m a < m := by
  have hγ := γ_sq ha
  have hg0 : 0 < γ a := Real.sqrt_pos.mpr (by linarith)
  have hg1 : γ a < 1 := by nlinarith [γ_nonneg (a := a)]
  exact ⟨mul_pos hm hg0, by rw [E]; nlinarith⟩

end FormalPhys.DiracHydrogen
