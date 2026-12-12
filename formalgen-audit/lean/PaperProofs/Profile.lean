/-
The graded bamboo wall of FormalGen's `bamboo_radial_gradient` mechanism and of the
sunflower–bamboo child: a C¹ quadratic radial modulus profile, and the section
integrals J₁ = ∫ E r dr and J₃ = ∫ E r³ dr that give the mean modulus and the
flexural rigidity B_g = π J₃.

The closed forms are the ones FormalGen's reference uses (`J1_D`, `J3_D`, ... in
`examples/sunflower_bamboo/reference.json`). Here they are derived as genuine
interval integrals, not assumed.
-/
import Mathlib

open Real intervalIntegral MeasureTheory Set

noncomputable section

set_option linter.unusedSectionVars false

namespace PaperProofs

variable {ri rw ro : ℝ}

/-- Inner branch of the profile (rises from 0 at r_i). -/
def phiL (ri rw ro r : ℝ) : ℝ := (r - ri) ^ 2 / ((rw - ri) * (ro - ri))
/-- Outer branch of the profile (reaches 1 at r_o). -/
def phiR (ri rw ro r : ℝ) : ℝ := 1 - (ro - r) ^ 2 / ((ro - rw) * (ro - ri))

/-- Normalized reinforcement profile across the wall, joined at r_w. -/
def phi (ri rw ro r : ℝ) : ℝ := if r ≤ rw then phiL ri rw ro r else phiR ri rw ro r

/-- Wall modulus: matrix value `Ei` at the inner face, `Ei + Δ` at the outer face. -/
def Emod (Ei Δ ri rw ro r : ℝ) : ℝ := Ei + Δ * phi ri rw ro r

section Shape
variable (h1 : ri < rw) (h2 : rw < ro)
include h1 h2

theorem phiL_ri : phiL ri rw ro ri = 0 := by simp [phiL]

theorem phiR_ro : phiR ri rw ro ro = 1 := by simp [phiR]

/-- The two branches agree at the join. -/
theorem phi_join_value : phiL ri rw ro rw = phiR ri rw ro rw := by
  have a : rw - ri ≠ 0 := by linarith
  have b : ro - rw ≠ 0 := by linarith
  have c : ro - ri ≠ 0 := by linarith
  simp only [phiL, phiR]; field_simp; ring

theorem hasDerivAt_phiL (r : ℝ) :
    HasDerivAt (phiL ri rw ro) (2 * (r - ri) / ((rw - ri) * (ro - ri))) r := by
  have := (((hasDerivAt_id r).sub_const ri).pow 2).div_const ((rw - ri) * (ro - ri))
  convert this using 1
  simp

theorem hasDerivAt_phiR (r : ℝ) :
    HasDerivAt (phiR ri rw ro) (2 * (ro - r) / ((ro - rw) * (ro - ri))) r := by
  have := ((((hasDerivAt_id r).const_sub ro).pow 2).div_const ((ro - rw) * (ro - ri))).const_sub 1
  convert this using 1
  simp; ring

/-- The slopes agree at the join, so the profile is C¹. -/
theorem phi_join_slope :
    2 * (rw - ri) / ((rw - ri) * (ro - ri)) = 2 * (ro - rw) / ((ro - rw) * (ro - ri)) := by
  have a : rw - ri ≠ 0 := by linarith
  have b : ro - rw ≠ 0 := by linarith
  have c : ro - ri ≠ 0 := by linarith
  field_simp; ring

theorem phi_eq_left {r : ℝ} (hr : r ≤ rw) : phi ri rw ro r = phiL ri rw ro r := by
  simp [phi, hr]

theorem phi_eq_right {r : ℝ} (hr : rw ≤ r) : phi ri rw ro r = phiR ri rw ro r := by
  by_cases h : r ≤ rw
  · have : r = rw := le_antisymm h hr
    subst this
    simp only [phi, le_refl, if_true]
    exact phi_join_value h1 h2
  · simp [phi, h]

theorem continuous_phi : Continuous (phi ri rw ro) := by
  apply Continuous.if_le
  · show Continuous fun r => (r - ri) ^ 2 / ((rw - ri) * (ro - ri)); fun_prop
  · show Continuous fun r => 1 - (ro - r) ^ 2 / ((ro - rw) * (ro - ri)); fun_prop
  · fun_prop
  · fun_prop
  · intro x hx; rw [hx]; exact phi_join_value h1 h2

/-- The modulus stays between the two face values across the wall. -/
theorem phi_mem_unit {r : ℝ} (hr0 : ri ≤ r) (hr1 : r ≤ ro) :
    0 ≤ phi ri rw ro r ∧ phi ri rw ro r ≤ 1 := by
  have a : 0 < rw - ri := by linarith
  have b : 0 < ro - rw := by linarith
  have c : 0 < ro - ri := by linarith
  by_cases h : r ≤ rw
  · rw [phi_eq_left h1 h2 h]
    simp only [phiL]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith
  · push_neg at h
    rw [phi_eq_right h1 h2 h.le]
    simp only [phiR]
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    · have : 0 ≤ (ro - r) ^ 2 / ((ro - rw) * (ro - ri)) := by positivity
      linarith

end Shape

/-! ## Polynomial integrals -/

theorem integral_poly5 (a b c0 c1 c2 c3 c4 c5 : ℝ) :
    ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5) =
      (c0 * b + c1 * b ^ 2 / 2 + c2 * b ^ 3 / 3 + c3 * b ^ 4 / 4 + c4 * b ^ 5 / 5 + c5 * b ^ 6 / 6) -
      (c0 * a + c1 * a ^ 2 / 2 + c2 * a ^ 3 / 3 + c3 * a ^ 4 / 4 + c4 * a ^ 5 / 5 + c5 * a ^ 6 / 6) := by
  apply integral_eq_sub_of_hasDerivAt
  · intro x _
    have h := fun (n : ℕ) (c : ℝ) => ((hasDerivAt_pow (n + 1) x).const_mul (c / (n + 1)))
    have := (((((((hasDerivAt_id x).const_mul c0).add (h 1 c1)).add (h 2 c2)).add (h 3 c3)).add
      (h 4 c4)).add (h 5 c5))
    convert this using 1
    · ext y; simp; ring
    · simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

/-! ## The section integrals -/

section Integrals
variable (Ei Δ : ℝ) (h1 : ri < rw) (h2 : rw < ro)
include h1 h2

theorem intervalIntegrable_Emod_mul (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun r => Emod Ei Δ ri rw ro r * r ^ n) volume a b := by
  apply Continuous.intervalIntegrable
  have := continuous_phi h1 h2
  simp only [Emod]; fun_prop

/-- J₁ = ∫_{r_i}^{r_o} E(r) r dr, FormalGen's `J1`. -/
theorem J1_closed_form :
    ∫ r in ri..ro, Emod Ei Δ ri rw ro r * r ^ 1 =
      Ei * (ro ^ 2 - ri ^ 2) / 2 +
        Δ * (5 * ro ^ 2 - rw ^ 2 - ri ^ 2 - ri * rw - ri * ro - rw * ro) / 12 := by
  have a : rw - ri ≠ 0 := by linarith
  have b : ro - rw ≠ 0 := by linarith
  have c : ro - ri ≠ 0 := by linarith
  set K1 := (rw - ri) * (ro - ri)
  set K2 := (ro - rw) * (ro - ri)
  rw [← integral_add_adjacent_intervals (intervalIntegrable_Emod_mul Ei Δ h1 h2 1 ri rw)
    (intervalIntegrable_Emod_mul Ei Δ h1 h2 1 rw ro)]
  have hL : ∫ r in ri..rw, Emod Ei Δ ri rw ro r * r ^ 1 =
      ∫ r in ri..rw, (0 + (Ei + Δ * ri ^ 2 / K1) * r + (-2 * Δ * ri / K1) * r ^ 2 +
        (Δ / K1) * r ^ 3 + 0 * r ^ 4 + 0 * r ^ 5) := by
    apply integral_congr
    intro r hr
    rw [uIcc_of_le h1.le] at hr
    simp only [Emod, phi_eq_left h1 h2 hr.2, phiL]
    ring
  have hR : ∫ r in rw..ro, Emod Ei Δ ri rw ro r * r ^ 1 =
      ∫ r in rw..ro, (0 + (Ei + Δ - Δ * ro ^ 2 / K2) * r + (2 * Δ * ro / K2) * r ^ 2 +
        (-Δ / K2) * r ^ 3 + 0 * r ^ 4 + 0 * r ^ 5) := by
    apply integral_congr
    intro r hr
    rw [uIcc_of_le h2.le] at hr
    simp only [Emod, phi_eq_right h1 h2 hr.1, phiR]
    ring
  rw [hL, hR, integral_poly5, integral_poly5]
  simp only [K1, K2]
  field_simp
  ring

/-- J₃ = ∫_{r_i}^{r_o} E(r) r³ dr, FormalGen's `J3`; B_g = π J₃. -/
theorem J3_closed_form :
    ∫ r in ri..ro, Emod Ei Δ ri rw ro r * r ^ 3 =
      Ei * (ro ^ 4 - ri ^ 4) / 4 +
        Δ * (15 * ro ^ 4 - ((ro ^ 6 - rw ^ 6) / (ro - rw) - (rw ^ 6 - ri ^ 6) / (rw - ri)) /
          (ro - ri)) / 60 := by
  have a : rw - ri ≠ 0 := by linarith
  have b : ro - rw ≠ 0 := by linarith
  have c : ro - ri ≠ 0 := by linarith
  set K1 := (rw - ri) * (ro - ri)
  set K2 := (ro - rw) * (ro - ri)
  rw [← integral_add_adjacent_intervals (intervalIntegrable_Emod_mul Ei Δ h1 h2 3 ri rw)
    (intervalIntegrable_Emod_mul Ei Δ h1 h2 3 rw ro)]
  have hL : ∫ r in ri..rw, Emod Ei Δ ri rw ro r * r ^ 3 =
      ∫ r in ri..rw, (0 + 0 * r + 0 * r ^ 2 + (Ei + Δ * ri ^ 2 / K1) * r ^ 3 +
        (-2 * Δ * ri / K1) * r ^ 4 + (Δ / K1) * r ^ 5) := by
    apply integral_congr
    intro r hr
    rw [uIcc_of_le h1.le] at hr
    simp only [Emod, phi_eq_left h1 h2 hr.2, phiL]
    ring
  have hR : ∫ r in rw..ro, Emod Ei Δ ri rw ro r * r ^ 3 =
      ∫ r in rw..ro, (0 + 0 * r + 0 * r ^ 2 + (Ei + Δ - Δ * ro ^ 2 / K2) * r ^ 3 +
        (2 * Δ * ro / K2) * r ^ 4 + (-Δ / K2) * r ^ 5) := by
    apply integral_congr
    intro r hr
    rw [uIcc_of_le h2.le] at hr
    simp only [Emod, phi_eq_right h1 h2 hr.1, phiR]
    ring
  rw [hL, hR, integral_poly5, integral_poly5]
  simp only [K1, K2]
  field_simp
  ring

end Integrals

/-- Homogenized rigidity: the mean modulus Ē = 2J₁/(r_o² − r_i²) times the annulus
second moment π(r_o⁴ − r_i⁴)/4 equals FormalGen's `B_h = π(r_o² + r_i²) J₁ / 2`. -/
theorem Bh_eq_mean_modulus_times_I (J1 : ℝ) (h : ri < ro) (h0 : 0 < ri) :
    (2 * J1 / (ro ^ 2 - ri ^ 2)) * (π * (ro ^ 4 - ri ^ 4) / 4) = π * (ro ^ 2 + ri ^ 2) * J1 / 2 := by
  have : ro ^ 2 - ri ^ 2 ≠ 0 := by nlinarith
  field_simp; ring

end PaperProofs

end
