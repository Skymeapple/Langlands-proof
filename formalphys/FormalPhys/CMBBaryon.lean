import FormalPhys.CMB

/-!
# CMB peaks: baryon loading and Silk damping

**Baryon loading.** With baryon-to-photon momentum ratio `R`, the tight-coupling oscillator
becomes `Θ'' + ω²Θ = −ω²(1+R)Ψ` with `ω = k c_s`, `c_s² = 1/(3(1+R))`. This is the oscillator of
`CMB.lean` with `Ψ` replaced by `(1+R)Ψ`, so its solution and uniqueness carry over
(`baryon_solution`, `baryon_unique`). At last scattering the extrema of `Θ + Ψ` are
`(−1)ⁿA − RΨ` with `A = Θ₀ + (1+R)Ψ` (`baryon_peaks`): the zero point is shifted by `−RΨ`
(`peak_sum`), so in a potential well (`Ψ < 0`) the compression peaks are higher than the
rarefaction peaks (`odd_even_asymmetry`). Baryons also lower the sound speed (`sound_speed`).

**Silk damping.** Photon diffusion adds friction: `Θ'' + 2ΓΘ' + ω²Θ = 0`. For `Γ < ω` the
solution with `Θ(0) = 1`, `Θ'(0) = 0` is `e^{−Γη}(cos Ωη + (Γ/Ω) sin Ωη)`, `Ω² = ω² − Γ²`
(`damped_solution`), bounded by the envelope `(1 + Γ/Ω) e^{−Γη}` (`damped_envelope`). With
the diffusive rate `Γ = d k²` the envelope `e^{−dk²η}` falls strictly with `k`
(`silk_suppression`), which damps the high-`ℓ` peaks.
-/

open Real

namespace FormalPhys.CMBBaryon

/-- The baryon-loaded acoustic solution. -/
noncomputable def ΘB (ω R Ψ Θ₀ η : ℝ) : ℝ := CMB.Θ ω ((1 + R) * Ψ) Θ₀ η

theorem baryon_solution (ω R Ψ Θ₀ η : ℝ) :
    HasDerivAt (ΘB ω R Ψ Θ₀) (-(Θ₀ + (1 + R) * Ψ) * ω * sin (ω * η)) η ∧
    HasDerivAt (fun η => -(Θ₀ + (1 + R) * Ψ) * ω * sin (ω * η))
      (-(Θ₀ + (1 + R) * Ψ) * ω ^ 2 * cos (ω * η)) η ∧
    -(Θ₀ + (1 + R) * Ψ) * ω ^ 2 * cos (ω * η) + ω ^ 2 * ΘB ω R Ψ Θ₀ η = -ω ^ 2 * ((1 + R) * Ψ) ∧
    ΘB ω R Ψ Θ₀ 0 = Θ₀ :=
  CMB.acoustic_solution ω ((1 + R) * Ψ) Θ₀ η

theorem baryon_unique (ω R Ψ Θ₀ : ℝ) (hω : ω ≠ 0) (f f' : ℝ → ℝ)
    (hf : ∀ η, HasDerivAt f (f' η) η)
    (hf' : ∀ η, HasDerivAt f' (-ω ^ 2 * ((1 + R) * Ψ) - ω ^ 2 * f η) η)
    (h0 : f 0 = Θ₀) (h0' : f' 0 = 0) (η : ℝ) : f η = ΘB ω R Ψ Θ₀ η :=
  CMB.acoustic_unique ω ((1 + R) * Ψ) Θ₀ hω f f' hf hf' h0 h0' η

/-- **Peak heights with baryons:** at `ω s = nπ`, `Θ + Ψ = (−1)ⁿ(Θ₀ + (1+R)Ψ) − RΨ`. -/
theorem baryon_peaks (ω s R Ψ Θ₀ : ℝ) (n : ℤ) (h : ω * s = n * π) :
    ΘB ω R Ψ Θ₀ s + Ψ = (-1) ^ n * (Θ₀ + (1 + R) * Ψ) - R * Ψ := by
  have := CMB.peak_condition ω s ((1 + R) * Ψ) Θ₀ n h
  unfold ΘB; linarith

/-- The zero point of the oscillation is shifted: consecutive extrema sum to `−2RΨ`. -/
theorem peak_sum (A R Ψ : ℝ) (n : ℤ) :
    ((-1) ^ n * A - R * Ψ) + ((-1) ^ (n + 1) * A - R * Ψ) = -2 * R * Ψ := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

/-- **Odd–even asymmetry:** in a potential well (`Ψ < 0`) with `R > 0` and positive amplitude
`A`, the compression peaks (`n` even) are strictly higher than the rarefaction peaks. -/
theorem odd_even_asymmetry (A R Ψ : ℝ) (hA : 0 < A) (hR : 0 < R) (hΨ : Ψ < 0) :
    |(-A) - R * Ψ| < |A - R * Ψ| := by
  have h1 : 0 < -(R * Ψ) := by nlinarith
  rw [abs_of_pos (by linarith : 0 < A - R * Ψ), abs_lt]
  constructor <;> linarith

/-- Baryons lower the sound speed: `c_s² = 1/(3(1+R)) < 1/3`, so all peaks move to larger `k`. -/
theorem sound_speed (R : ℝ) (hR : 0 < R) : 1 / (3 * (1 + R)) < 1 / 3 := by
  apply one_div_lt_one_div_of_lt (by norm_num); linarith

/-- The Silk-damped oscillator solution. -/
noncomputable def D (Γ Ω η : ℝ) : ℝ := exp (-Γ * η) * (cos (Ω * η) + Γ / Ω * sin (Ω * η))

/-- **Damped acoustic oscillation:** with `Ω² = ω² − Γ²`, `D` solves `Θ'' + 2ΓΘ' + ω²Θ = 0`
with `D(0) = 1`, `D'(0) = 0`. -/
theorem damped_solution (Γ Ω ω η : ℝ) (hΩ : Ω ≠ 0) (hω : Ω ^ 2 = ω ^ 2 - Γ ^ 2) :
    HasDerivAt (D Γ Ω) (-(ω ^ 2 / Ω) * exp (-Γ * η) * sin (Ω * η)) η ∧
    HasDerivAt (fun η => -(ω ^ 2 / Ω) * exp (-Γ * η) * sin (Ω * η))
      (ω ^ 2 / Ω * exp (-Γ * η) * (Γ * sin (Ω * η) - Ω * cos (Ω * η))) η ∧
    ω ^ 2 / Ω * exp (-Γ * η) * (Γ * sin (Ω * η) - Ω * cos (Ω * η))
      + 2 * Γ * (-(ω ^ 2 / Ω) * exp (-Γ * η) * sin (Ω * η)) + ω ^ 2 * D Γ Ω η = 0 ∧
    D Γ Ω 0 = 1 := by
  have he : HasDerivAt (fun η => exp (-Γ * η)) (exp (-Γ * η) * (-Γ)) η := by
    simpa using ((hasDerivAt_id η).const_mul (-Γ)).exp
  have hc : HasDerivAt (fun η => cos (Ω * η)) (-sin (Ω * η) * Ω) η := by
    simpa using ((hasDerivAt_id η).const_mul Ω).cos
  have hs : HasDerivAt (fun η => sin (Ω * η)) (cos (Ω * η) * Ω) η := by
    simpa using ((hasDerivAt_id η).const_mul Ω).sin
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert he.mul (hc.add (hs.const_mul (Γ / Ω))) using 1
    rw [show ω ^ 2 = Ω ^ 2 + Γ ^ 2 by linarith]
    field_simp
    ring
  · convert (he.const_mul (-(ω ^ 2 / Ω))).mul hs using 1
    ring
  · simp only [D]; field_simp; ring
  · simp [D]

/-- **The damping envelope:** `|D(η)| ≤ (1 + |Γ/Ω|) e^{−Γη}`. -/
theorem damped_envelope (Γ Ω η : ℝ) : |D Γ Ω η| ≤ (1 + |Γ / Ω|) * exp (-Γ * η) := by
  unfold D
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  calc |cos (Ω * η) + Γ / Ω * sin (Ω * η)|
      ≤ |cos (Ω * η)| + |Γ / Ω| * |sin (Ω * η)| := by
        rw [← abs_mul]; exact abs_add _ _
    _ ≤ 1 + |Γ / Ω| * 1 := by
        gcongr
        · exact abs_cos_le_one _
        · exact abs_sin_le_one _
    _ = 1 + |Γ / Ω| := by ring

/-- **Silk damping:** with diffusive rate `Γ = d k²`, the envelope `e^{−d k² η}` is strictly
smaller for larger `k`. -/
theorem silk_suppression (d η k₁ k₂ : ℝ) (hd : 0 < d) (hη : 0 < η) (h1 : 0 ≤ k₁) (h12 : k₁ < k₂) :
    exp (-(d * k₂ ^ 2) * η) < exp (-(d * k₁ ^ 2) * η) := by
  apply exp_lt_exp.mpr
  have : k₁ ^ 2 < k₂ ^ 2 := by nlinarith
  nlinarith [mul_pos hd hη]

end FormalPhys.CMBBaryon
