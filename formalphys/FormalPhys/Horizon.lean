import Mathlib

/-!
# Cosmology: the particle horizon

In a flat FRW universe with scale factor `a(t) = t^p` (`0 ≤ p < 1`), the proper distance
to the particle horizon is `d(t) = a(t) ∫₀ᵗ dt'/a(t')`. We compute it exactly:

  `d(t) = t / (1 − p)`;

matter era (`p = 2/3`): `d = 3t`; radiation era (`p = 1/2`): `d = 2t`. The finiteness of
`d` is the **horizon problem**: regions further apart than `d` were never in causal
contact, yet the CMB is isotropic — the motivation for inflation (see `FRONTIERS.md`).
-/

open Real intervalIntegral

noncomputable section

namespace FormalPhys.Horizon

/-- Comoving horizon `∫₀ᵗ t'^(−p) dt' = t^(1−p)/(1−p)`. -/
theorem comoving_horizon (p t : ℝ) (hp : p < 1) :
    ∫ s in (0:ℝ)..t, s ^ (-p) = t ^ (1 - p) / (1 - p) := by
  rw [integral_rpow (Or.inl (by linarith))]
  have h1 : -p + 1 = 1 - p := by ring
  rw [h1, zero_rpow (by linarith)]
  ring

/-- **Particle horizon** `d(t) = t^p ∫₀ᵗ t'^(−p) dt' = t/(1 − p)`. -/
theorem particle_horizon (p t : ℝ) (hp : p < 1) (ht : 0 < t) :
    t ^ p * ∫ s in (0:ℝ)..t, s ^ (-p) = t / (1 - p) := by
  rw [comoving_horizon p t hp, mul_div_assoc', ← rpow_add ht]
  ring_nf; rw [rpow_one]; ring

theorem matter_era (t : ℝ) (ht : 0 < t) :
    t ^ (2/3 : ℝ) * ∫ s in (0:ℝ)..t, s ^ (-(2/3 : ℝ)) = 3 * t := by
  rw [particle_horizon _ t (by norm_num) ht]; ring

theorem radiation_era (t : ℝ) (ht : 0 < t) :
    t ^ (1/2 : ℝ) * ∫ s in (0:ℝ)..t, s ^ (-(1/2 : ℝ)) = 2 * t := by
  rw [particle_horizon _ t (by norm_num) ht]; ring

/-- The horizon grows faster than the Hubble radius `t/p` would allow causal contact to
keep up with in the past: `d(t)/t` is a constant `1/(1−p) > 1`. -/
theorem horizon_exceeds_ct (p t : ℝ) (hp0 : 0 < p) (hp : p < 1) (ht : 0 < t) :
    t < t / (1 - p) := by
  rw [lt_div_iff (by linarith)]; nlinarith

end FormalPhys.Horizon
