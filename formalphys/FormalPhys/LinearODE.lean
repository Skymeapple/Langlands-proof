import Mathlib

/-!
# Linear ODEs with time-dependent coefficients: global existence and uniqueness

For `x' = A(t) x + b(t)` with `A : ℝ → (E →L[ℝ] E)` and `b : ℝ → E` continuous, on a
finite-dimensional real normed space `E`, and any interval `[0, T]`:

* `exists_solution`: **for every initial value there is a solution on the whole interval**;
* `unique`: two solutions with the same initial value agree on `[0, T]`.

Picard–Lindelöf on its own gives only a short existence interval, because the linear field is
unbounded. The proof applies it to the field `A(t) c(x) + b(t)`, where `c` clamps every
coordinate to `[−R, R]` (a `1`-Lipschitz map, `clamp_lipschitz`), so the field is globally
bounded and Lipschitz; Gronwall then shows that the solution never leaves the ball of radius
`R = gronwallBound ‖x₀‖ Λ B T`, where the clamp is the identity (`clamp_of_le`). A general
finite-dimensional space is reduced to `Fin n → ℝ` by a continuous linear equivalence.
-/

open Set Metric

namespace FormalPhys.LinearODE

/-! ### Gronwall bookkeeping -/

theorem gb_mono {δ K ε s T : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hsT : s ≤ T) : gronwallBound δ K ε s ≤ gronwallBound δ K ε T := by
  by_cases hK0 : K = 0
  · simp only [hK0, gronwallBound_K0]; nlinarith
  · simp only [gronwallBound_of_K_ne_0 hK0]
    have hKp : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have he := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hK)
    have h1 : ε / K * (Real.exp (K * s) - 1) ≤ ε / K * (Real.exp (K * T) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hKp.le)
    nlinarith

theorem gb_nonneg {δ K ε T : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    0 ≤ gronwallBound δ K ε T := by
  have := gb_mono hδ hK hε le_rfl hT
  rw [gronwallBound_x0] at this
  linarith

/-! ### The coordinate clamp -/

variable {n : ℕ}

/-- Clamp every coordinate to `[−R, R]`. -/
noncomputable def clamp (R : ℝ) (hR : 0 ≤ R) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (projIcc (-R) R (by linarith) (x i) : ℝ)

theorem clamp_lipschitz (R : ℝ) (hR : 0 ≤ R) (x y : Fin n → ℝ) :
    ‖clamp R hR x - clamp R hR y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine (abs_projIcc_sub_projIcc _).trans ?_
  have := norm_le_pi_norm (x - y) i
  rwa [Pi.sub_apply, Real.norm_eq_abs] at this

theorem norm_clamp_le (R : ℝ) (hR : 0 ≤ R) (x : Fin n → ℝ) : ‖clamp R hR x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have hx := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at hx ⊢
  refine le_trans ?_ hx
  simp only [clamp, coe_projIcc]
  refine abs_le.2 ⟨?_, ?_⟩
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (x i)]) (neg_abs_le _))
  · exact max_le (by linarith [abs_nonneg (x i)]) ((min_le_right _ _).trans (le_abs_self _))

theorem clamp_of_le (R : ℝ) (hR : 0 ≤ R) {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) : clamp R hR x = x := by
  funext i
  have h := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs] at h
  simp only [clamp]
  rw [projIcc_of_mem]
  exact ⟨by linarith [neg_abs_le (x i)], (le_abs_self _).trans h⟩

theorem norm_clamp_le_R (R : ℝ) (hR : 0 ≤ R) (x : Fin n → ℝ) : ‖clamp R hR x‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨(projIcc (-R) R (by linarith) (x i)).2.1, (projIcc (-R) R (by linarith) (x i)).2.2⟩

/-! ### Existence on `Fin n → ℝ` -/

theorem exists_solution_pi (A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hb : Continuous b) {T : ℝ} (hT : 0 ≤ T) (x₀ : Fin n → ℝ) :
    ∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t (x t) + b t) (Icc 0 T) t := by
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
  have hR : 0 ≤ R := gb_nonneg (norm_nonneg _) hΛ hB hT
  set v : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x => A t (clamp R hR x) + b t
  set C := Λ * R + B
  have hC : 0 ≤ C := by positivity
  have hpl : IsPicardLindelof v 0 0 T x₀ ⟨Λ, hΛ⟩ (C * T) C :=
    { ht₀ := ⟨le_rfl, hT⟩
      hR := mul_nonneg hC hT
      lipschitz := fun t ht => by
        refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
        rw [dist_eq_norm, dist_eq_norm]
        show ‖A t (clamp R hR x) + b t - (A t (clamp R hR y) + b t)‖ ≤ Λ * ‖x - y‖
        rw [add_sub_add_right_eq_sub, ← map_sub]
        exact ((A t).le_opNorm _).trans
          (mul_le_mul (hAb t ht) (clamp_lipschitz R hR x y) (norm_nonneg _) hΛ)
      cont := fun x _ => ((hA.clm_apply continuous_const).add hb).continuousOn
      norm_le := fun t ht x _ => by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hbb t ht))
        exact ((A t).le_opNorm _).trans
          (mul_le_mul (hAb t ht) (norm_clamp_le_R R hR x) (norm_nonneg _) hΛ)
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
          (mul_le_mul (hAb t ht') (norm_clamp_le R hR _) (norm_nonneg _) hΛ))
    intro t ht
    refine (this t ht).trans ?_
    rw [sub_zero]
    exact gb_mono (norm_nonneg _) hΛ hB ht.1 ht.2
  refine ⟨x, hx0, fun t ht => ?_⟩
  have := hx t ht
  simp only [v, clamp_of_le R hR (hbd t ht)] at this
  exact this

/-! ### General finite-dimensional spaces -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Global existence** for linear ODEs with continuous coefficients. -/
theorem exists_solution [FiniteDimensional ℝ E] (A : ℝ → E →L[ℝ] E) (b : ℝ → E)
    (hA : Continuous A) (hb : Continuous b) {T : ℝ} (hT : 0 ≤ T) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t (x t) + b t) (Icc 0 T) t := by
  let e : E ≃L[ℝ] (Fin (FiniteDimensional.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  set A' : ℝ → (Fin (FiniteDimensional.finrank ℝ E) → ℝ) →L[ℝ] (Fin (FiniteDimensional.finrank ℝ E) → ℝ) :=
    fun t => (e : E →L[ℝ] _).comp ((A t).comp (e.symm : _ →L[ℝ] E))
  have hA' : Continuous A' := continuous_const.clm_comp (hA.clm_comp continuous_const)
  have hb' : Continuous fun t => e (b t) := e.continuous.comp hb
  obtain ⟨y, hy0, hy⟩ := exists_solution_pi A' (fun t => e (b t)) hA' hb' hT (e x₀)
  refine ⟨fun t => e.symm (y t), by simp [hy0], fun t ht => ?_⟩
  have := (e.symm : _ →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
  convert this using 1
  simp [A']

/-- **Uniqueness** for linear ODEs with continuous coefficients. -/
theorem unique (A : ℝ → E →L[ℝ] E) (b : ℝ → E) (hA : Continuous A) {T : ℝ} {x y : ℝ → E}
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t (x t) + b t) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (A t (y t) + b t) (Icc 0 T) t) (h0 : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨Λ₀, hΛ₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  set Λ := max Λ₀ 0
  have hΛ : 0 ≤ Λ := le_max_right _ _
  have hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith ⟨Λ, hΛ⟩ (fun z => A t z + b t) := by
    intro t ht
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [dist_eq_norm, dist_eq_norm]
    show ‖A t p + b t - (A t q + b t)‖ ≤ Λ * ‖p - q‖
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hΛ₀ t ht).trans (le_max_left _ _)) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t z => A t z + b t) (s := fun t => if t ∈ Icc 0 T then univ else ∅)
    (K := ⟨Λ, hΛ⟩) (fun t => by
      show LipschitzOnWith _ (fun z => A t z + b t) (if t ∈ Icc 0 T then univ else ∅)
      split_ifs with ht
      · exact (hlip t ht).lipschitzOnWith
      · exact lipschitzOnWith_empty _ _) (fun t ht => (hx t ht).continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem (Icc_mem_nhdsWithin_Ici ht))
    (fun t ht => by simp [Ico_subset_Icc_self ht]) (fun t ht => (hy t ht).continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem (Icc_mem_nhdsWithin_Ici ht))
    (fun t ht => by simp [Ico_subset_Icc_self ht]) h0

end FormalPhys.LinearODE
