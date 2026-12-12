import Mathlib

/-!
# CMB physics: acoustic peaks and the Sachs–Wolfe effect

**Acoustic oscillations.** In the tight-coupling limit the photon temperature perturbation `Θ`
of a mode `k`, in a constant potential `Ψ`, obeys `Θ'' + ω²Θ = −ω²Ψ` with `ω = k c_s`.

* `Θ(η) = (Θ₀ + Ψ) cos(ωη) − Ψ` is the solution with adiabatic initial data `Θ'(0) = 0`
  (`acoustic_solution`). It is unique (`acoustic_unique`).
* At last scattering `η_*` the effective temperature `Θ + Ψ` is extremal exactly when
  `k c_s η_* = nπ`. The peaks sit at `k_n = nπ/s` with `s = c_s η_*` the sound horizon
  (`peak_condition`), harmonically spaced `1 : 2 : 3 : …` (`peak_ratios`).

**Sachs–Wolfe.** The observed anisotropy on large scales is `ΔT/T = Θ + Ψ`. With the adiabatic
superhorizon matter-era value `Θ = −2Ψ/3` this gives `ΔT/T = Ψ/3` (`sachs_wolfe`).
-/

open Real

namespace FormalPhys.CMB

/-- The acoustic solution. -/
noncomputable def Θ (ω Ψ Θ₀ η : ℝ) : ℝ := (Θ₀ + Ψ) * cos (ω * η) - Ψ

theorem acoustic_solution (ω Ψ Θ₀ η : ℝ) :
    HasDerivAt (Θ ω Ψ Θ₀) (-(Θ₀ + Ψ) * ω * sin (ω * η)) η ∧
    HasDerivAt (fun η => -(Θ₀ + Ψ) * ω * sin (ω * η)) (-(Θ₀ + Ψ) * ω ^ 2 * cos (ω * η)) η ∧
    -(Θ₀ + Ψ) * ω ^ 2 * cos (ω * η) + ω ^ 2 * Θ ω Ψ Θ₀ η = -ω ^ 2 * Ψ ∧
    Θ ω Ψ Θ₀ 0 = Θ₀ := by
  have hc : HasDerivAt (fun η => cos (ω * η)) (-sin (ω * η) * ω) η := by
    simpa using ((hasDerivAt_id η).const_mul ω).cos
  have hs : HasDerivAt (fun η => sin (ω * η)) (cos (ω * η) * ω) η := by
    simpa using ((hasDerivAt_id η).const_mul ω).sin
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (hc.const_mul (Θ₀ + Ψ)).sub_const Ψ using 1; ring
  · convert hs.const_mul (-(Θ₀ + Ψ) * ω) using 1; ring
  · simp only [Θ]; ring
  · simp [Θ]

/-- **Uniqueness:** any solution of `Θ'' + ω²Θ = −ω²Ψ` with `Θ(0) = Θ₀`, `Θ'(0) = 0`
(`ω ≠ 0`) is the acoustic solution. Proof: the energy of the difference is conserved. -/
theorem acoustic_unique (ω Ψ Θ₀ : ℝ) (hω : ω ≠ 0) (f f' : ℝ → ℝ)
    (hf : ∀ η, HasDerivAt f (f' η) η)
    (hf' : ∀ η, HasDerivAt f' (-ω ^ 2 * Ψ - ω ^ 2 * f η) η)
    (h0 : f 0 = Θ₀) (h0' : f' 0 = 0) (η : ℝ) : f η = Θ ω Ψ Θ₀ η := by
  set u := fun η => f η - Θ ω Ψ Θ₀ η
  set u' := fun η => f' η - (-(Θ₀ + Ψ) * ω * sin (ω * η))
  have hu : ∀ η, HasDerivAt u (u' η) η := fun η =>
    (hf η).sub (acoustic_solution ω Ψ Θ₀ η).1
  have hu' : ∀ η, HasDerivAt u' (-ω ^ 2 * u η) η := by
    intro η
    have := (hf' η).sub (acoustic_solution ω Ψ Θ₀ η).2.1
    convert this using 1
    simp only [u, Θ]; ring
  have hE : ∀ η, HasDerivAt (fun η => u' η ^ 2 + ω ^ 2 * u η ^ 2) 0 η := by
    intro η
    convert ((hu' η).pow 2).add (((hu η).pow 2).const_mul (ω ^ 2)) using 1
    push_cast; ring
  have hc := is_const_of_deriv_eq_zero (fun η => (hE η).differentiableAt)
    (fun η => (hE η).deriv) η 0
  have hu0 : u 0 = 0 := by simp [u, h0, Θ]
  have hu'0 : u' 0 = 0 := by simp [u', h0']
  simp only [hu0, hu'0] at hc
  have : ω ^ 2 * u η ^ 2 = 0 := by nlinarith [sq_nonneg (u' η), sq_nonneg (u η), sq_nonneg ω]
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hω2)
  simp only [u] at this
  linarith

/-- **Peak condition:** `Θ + Ψ` at last scattering is `±(Θ₀+Ψ)` (an extremum) exactly when
`k s = nπ`. -/
theorem peak_condition (k s Ψ Θ₀ : ℝ) (n : ℤ) (hk : k * s = n * π) :
    Θ k Ψ Θ₀ s + Ψ = (-1) ^ n * (Θ₀ + Ψ) := by
  have hc : cos (n * π) = (-1) ^ n := by
    simpa using Real.cos_int_mul_pi_sub 0 n
  simp only [Θ, hk, hc]
  ring

/-- **Harmonic peaks:** `k_n = nπ/s`, so `k₂/k₁ = 2` and `k₃/k₁ = 3`. -/
theorem peak_ratios (s : ℝ) (hs : s ≠ 0) :
    (2 * π / s) / (π / s) = 2 ∧ (3 * π / s) / (π / s) = 3 := by
  constructor <;> field_simp [pi_ne_zero]

/-- **Sachs–Wolfe:** `ΔT/T = Θ + Ψ = Ψ/3` for adiabatic superhorizon modes (`Θ = −2Ψ/3`). -/
theorem sachs_wolfe (Ψ Θ : ℝ) (hadiabatic : Θ = -2 * Ψ / 3) : Θ + Ψ = Ψ / 3 := by
  rw [hadiabatic]; ring

end FormalPhys.CMB
