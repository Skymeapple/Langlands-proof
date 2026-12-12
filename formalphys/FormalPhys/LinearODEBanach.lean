import FormalPhys.LinearODE

/-!
# Linear ODEs with time-dependent coefficients on Banach spaces

`LinearODE.lean` proves global existence for `x' = A(t)x + b(t)` on finite-dimensional spaces by
clamping coordinates. On an arbitrary Banach space the clamp is replaced by the **radial
retraction** onto the closed ball of radius `R`,

  `r(x) = x` if `‖x‖ ≤ R`, `r(x) = (R/‖x‖) x` otherwise,

which is `2`-Lipschitz (`retract_lipschitz`), bounded by `R` (`norm_retract_le_R`), shrinks
norms (`norm_retract_le`) and fixes the ball (`retract_of_le`). Hence:

* `exists_solution`: for continuous `A : ℝ → (E →L[ℝ] E)` and `b : ℝ → E` on a **Banach space**
  `E`, every initial value has a solution on every interval `[0, T]`; uniqueness is
  `LinearODE.unique`, which holds on any normed space.
-/

open Set Metric

namespace FormalPhys.LinearODEBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto the closed ball of radius `R`. -/
noncomputable def retract (R : ℝ) (x : E) : E := if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem retract_of_le {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : retract R x = x := if_pos h

theorem retract_of_gt {R : ℝ} {x : E} (h : R < ‖x‖) : retract R x = (R / ‖x‖) • x :=
  if_neg (not_le.2 h)

theorem norm_retract_le_R {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖retract R x‖ ≤ R := by
  by_cases h : ‖x‖ ≤ R
  · rw [retract_of_le h]; exact h
  · push_neg at h
    have hx : 0 < ‖x‖ := hR.trans_lt h
    rw [retract_of_gt h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hx.le),
      div_mul_cancel₀ _ hx.ne']

theorem norm_retract_le {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖retract R x‖ ≤ ‖x‖ := by
  by_cases h : ‖x‖ ≤ R
  · rw [retract_of_le h]
  · push_neg at h; exact (norm_retract_le_R hR x).trans h.le

/-- `‖y − (‖x‖/‖y‖) y‖ = |‖y‖ − ‖x‖|`. -/
theorem norm_sub_rescale {x y : E} (hy : 0 < ‖y‖) :
    ‖y - (‖x‖ / ‖y‖) • y‖ = |‖y‖ - ‖x‖| := by
  have : y - (‖x‖ / ‖y‖) • y = ((‖y‖ - ‖x‖) / ‖y‖) • y := by
    rw [sub_div, div_self hy.ne', sub_smul, one_smul]
  rw [this, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hy, div_mul_cancel₀ _ hy.ne']

/-- Retraction of a point outside the ball, compared with a point inside. -/
theorem out_in {R : ℝ} {x y : E} (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
    ‖x - (R / ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
  have hy0 : 0 < ‖y‖ := (norm_nonneg x).trans_lt (hx.trans_lt hy)
  have h1 : ‖y - (R / ‖y‖) • y‖ = ‖y‖ - R := by
    have : y - (R / ‖y‖) • y = ((‖y‖ - R) / ‖y‖) • y := by
      rw [sub_div, div_self hy0.ne', sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hy0, abs_of_pos (by linarith),
      div_mul_cancel₀ _ hy0.ne']
  have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; exact this
  calc ‖x - (R / ‖y‖) • y‖ = ‖(x - y) + (y - (R / ‖y‖) • y)‖ := by congr 1; abel
    _ ≤ ‖x - y‖ + ‖y - (R / ‖y‖) • y‖ := norm_add_le _ _
    _ ≤ 2 * ‖x - y‖ := by rw [h1]; linarith

/-- **The radial retraction is `2`-Lipschitz.** -/
theorem retract_lipschitz {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    ‖retract R x - retract R y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [retract_of_le hx, retract_of_le hy]; linarith [norm_nonneg (x - y)]
  · push_neg at hy; rw [retract_of_le hx, retract_of_gt hy]; exact out_in hx hy
  · push_neg at hx
    rw [retract_of_gt hx, retract_of_le hy, norm_sub_rev, norm_sub_rev x y]
    exact out_in hy hx
  · push_neg at hx hy
    rw [retract_of_gt hx, retract_of_gt hy]
    have hx0 : 0 < ‖x‖ := hR.trans_lt hx
    have hy0 : 0 < ‖y‖ := hR.trans_lt hy
    have e : (R / ‖x‖) • x - (R / ‖y‖) • y = (R / ‖x‖) • (x - (‖x‖ / ‖y‖) • y) := by
      rw [smul_sub, smul_smul]
      congr 2
      field_simp
    have hc : R / ‖x‖ ≤ 1 := (div_le_one hx0).2 hx.le
    have hc0 : 0 ≤ R / ‖x‖ := div_nonneg hR hx0.le
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have h3 : ‖x - (‖x‖ / ‖y‖) • y‖ ≤ 2 * ‖x - y‖ := by
      calc ‖x - (‖x‖ / ‖y‖) • y‖ = ‖(x - y) + (y - (‖x‖ / ‖y‖) • y)‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y - (‖x‖ / ‖y‖) • y‖ := norm_add_le _ _
        _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by rw [norm_sub_rescale hy0]
        _ ≤ ‖x - y‖ + ‖x - y‖ := by
            have := abs_norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
        _ = 2 * ‖x - y‖ := by ring
    calc R / ‖x‖ * ‖x - (‖x‖ / ‖y‖) • y‖ ≤ 1 * ‖x - (‖x‖ / ‖y‖) • y‖ :=
          mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ 2 * ‖x - y‖ := by rw [one_mul]; exact h3

/-- **Global existence on a Banach space.** -/
theorem exists_solution [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (b : ℝ → E)
    (hA : Continuous A) (hb : Continuous b) {T : ℝ} (hT : 0 ≤ T) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t (x t) + b t) (Icc 0 T) t := by
  obtain ⟨Λ₀, hΛ₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hb.continuousOn
  set Λ := max Λ₀ 0
  set B := max B₀ 0
  have hΛ : 0 ≤ Λ := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hAb : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ Λ := fun t ht => (hΛ₀ t ht).trans (le_max_left _ _)
  have hbb : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ B := fun t ht => (hB₀ t ht).trans (le_max_left _ _)
  set R := gronwallBound ‖x₀‖ Λ B T
  have hR : 0 ≤ R := LinearODE.gb_nonneg (norm_nonneg _) hΛ hB hT
  set v : ℝ → E → E := fun t x => A t (retract R x) + b t
  set C := Λ * R + B
  have hC : 0 ≤ C := by positivity
  have hpl : IsPicardLindelof v 0 0 T x₀ ⟨2 * Λ, by positivity⟩ (C * T) C :=
    { ht₀ := ⟨le_rfl, hT⟩
      hR := mul_nonneg hC hT
      lipschitz := fun t ht => by
        refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
        rw [dist_eq_norm, dist_eq_norm]
        show ‖A t (retract R x) + b t - (A t (retract R y) + b t)‖ ≤ 2 * Λ * ‖x - y‖
        rw [add_sub_add_right_eq_sub, ← map_sub]
        calc ‖A t (retract R x - retract R y)‖ ≤ Λ * (2 * ‖x - y‖) :=
              ((A t).le_opNorm _).trans
                (mul_le_mul (hAb t ht) (retract_lipschitz hR x y) (norm_nonneg _) hΛ)
          _ = 2 * Λ * ‖x - y‖ := by ring
      cont := fun x _ => ((hA.clm_apply continuous_const).add hb).continuousOn
      norm_le := fun t ht x _ => by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hbb t ht))
        exact ((A t).le_opNorm _).trans
          (mul_le_mul (hAb t ht) (norm_retract_le_R hR x) (norm_nonneg _) hΛ)
      C_mul_le_R := by
        rw [sub_zero, sub_self, max_eq_left hT] }
  obtain ⟨x, hx0, hx⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x₀
  have hbd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (f' := fun t => v t (x t))
      (δ := ‖x₀‖) (K := Λ) (ε := B) (a := 0) (b := T)
      (fun t ht => (hx t ht).continuousWithinAt)
      (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem (Icc_mem_nhdsWithin_Ici ht))
      (by rw [hx0]) (fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        refine (norm_add_le _ _).trans (add_le_add ?_ (hbb t ht'))
        exact ((A t).le_opNorm _).trans
          (mul_le_mul (hAb t ht') (norm_retract_le hR _) (norm_nonneg _) hΛ))
    intro t ht
    refine (this t ht).trans ?_
    rw [sub_zero]
    exact LinearODE.gb_mono (norm_nonneg _) hΛ hB ht.1 ht.2
  refine ⟨x, hx0, fun t ht => ?_⟩
  have := hx t ht
  simp only [v, retract_of_le (hbd t ht)] at this
  exact this

end FormalPhys.LinearODEBanach
