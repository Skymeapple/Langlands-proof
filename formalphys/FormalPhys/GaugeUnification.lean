import Mathlib

/-!
# Running of the three Standard-Model gauge couplings and (non-)unification

At one loop each inverse gauge coupling runs linearly in `t = ln(μ/M_Z)/(2π)`:
`α_i⁻¹(t) = a_i − b_i t`, with GUT-normalized coefficients
`b = (41/10, −19/6, −7)` in the Standard Model and `b = (33/5, 1, −3)` in the MSSM.

* `running`: `α_i⁻¹(t) = a_i − b_i t` solves `d(α_i⁻¹)/dt = −b_i`.
* `meet_iff`: the three lines meet at one point iff
  `(a₁ − a₂)(b₂ − b₃) = (a₂ − a₃)(b₁ − b₂)`, i.e. iff the measured ratio
  `R = (a₁ − a₂)/(a₂ − a₃)` equals the model ratio `B = (b₁ − b₂)/(b₂ − b₃)`.
* `sm_ratio`, `mssm_ratio`: `B_SM = 218/115 ≈ 1.90`, `B_MSSM = 7/5`.
* With the measured `α⁻¹(M_Z) ≈ (59.01, 29.59, 8.47)`, `R ≈ 1.393`:
  `sm_misses` (`|R − B_SM| > 0.5`: no unification in the Standard Model) and
  `mssm_meets` (`|R − B_MSSM| < 0.01`: supersymmetric unification to better than 1%).
* `mssm_scale`: the MSSM unification point has `ln(M_GUT/M_Z) = 2π(a₁ − a₂)/(b₁ − b₂)`
  between `33.0` and `33.02`, i.e. `M_GUT ≈ 2 × 10¹⁶ GeV`.
-/

namespace FormalPhys.GaugeUnification

/-- One-loop running of an inverse coupling. -/
def inv (a b t : ℝ) : ℝ := a - b * t

theorem running (a b t : ℝ) : HasDerivAt (inv a b) (-b) t := by
  unfold inv
  simpa using ((hasDerivAt_id t).const_mul b).const_sub a

/-- **Unification criterion.** -/
theorem meet_iff (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (h₁₂ : b₁ ≠ b₂) :
    (∃ t, inv a₁ b₁ t = inv a₂ b₂ t ∧ inv a₂ b₂ t = inv a₃ b₃ t) ↔
      (a₁ - a₂) * (b₂ - b₃) = (a₂ - a₃) * (b₁ - b₂) := by
  unfold inv
  have hb : b₁ - b₂ ≠ 0 := sub_ne_zero.2 h₁₂
  constructor
  · rintro ⟨t, h1, h2⟩
    linear_combination (b₂ - b₃) * h1 - (b₁ - b₂) * h2
  · intro h
    have ht : (b₁ - b₂) * ((a₁ - a₂) / (b₁ - b₂)) = a₁ - a₂ := mul_div_cancel₀ _ hb
    refine ⟨(a₁ - a₂) / (b₁ - b₂), ?_, ?_⟩
    · linear_combination -ht
    · apply mul_left_cancel₀ hb
      linear_combination -h - (b₂ - b₃) * ht

/-- Standard-Model one-loop coefficients (GUT normalization). -/
noncomputable def bSM : ℝ × ℝ × ℝ := (41 / 10, -19 / 6, -7)
/-- MSSM one-loop coefficients. -/
noncomputable def bMSSM : ℝ × ℝ × ℝ := (33 / 5, 1, -3)
/-- Measured inverse couplings at `M_Z`. -/
noncomputable def aMZ : ℝ × ℝ × ℝ := (59.01, 29.59, 8.47)

/-- The ratio `(x₁ − x₂)/(x₂ − x₃)`. -/
noncomputable def ratio (x : ℝ × ℝ × ℝ) : ℝ := (x.1 - x.2.1) / (x.2.1 - x.2.2)

theorem sm_ratio : ratio bSM = 218 / 115 := by norm_num [ratio, bSM]
theorem mssm_ratio : ratio bMSSM = 7 / 5 := by norm_num [ratio, bMSSM]
theorem measured_ratio : ratio aMZ = 2942 / 2112 := by norm_num [ratio, aMZ]

/-- **The Standard-Model couplings do not unify.** -/
theorem sm_misses : 1 / 2 < |ratio aMZ - ratio bSM| := by
  rw [measured_ratio, sm_ratio]; norm_num [abs_of_neg]

/-- **The MSSM couplings unify to better than 1%.** -/
theorem mssm_meets : |ratio aMZ - ratio bMSSM| < 1 / 100 := by
  rw [measured_ratio, mssm_ratio]; norm_num [abs_lt]

/-- The MSSM unification scale: `33.0 < 2π (a₁ − a₂)/(b₁ − b₂) < 33.02`. -/
theorem mssm_scale :
    33 < 2 * Real.pi * ((aMZ.1 - aMZ.2.1) / (bMSSM.1 - bMSSM.2.1)) ∧
      2 * Real.pi * ((aMZ.1 - aMZ.2.1) / (bMSSM.1 - bMSSM.2.1)) < 33.02 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  norm_num [aMZ, bMSSM] at h1 h2 ⊢
  constructor <;> linarith

end FormalPhys.GaugeUnification
