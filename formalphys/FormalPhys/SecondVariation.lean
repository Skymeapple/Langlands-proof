import FormalPhys.SmoothDependenceND

/-!
# Second-order dependence on initial data: the second variational equation

`SmoothDependenceND.lean` proves that the flow `Φ(t, ξ)` of `ẋ = f(x)` on a real normed space is
Fréchet differentiable in `ξ`, with derivative `Y(t, ξ)` solving the variational equation
`Y' = Df(Φ) ∘ Y`, `Y(0) = id`. This module proves the next order. Assume `Df` is itself
differentiable with derivative `D²f`, `‖Df‖ ≤ L`, `‖D²f‖ ≤ M`, and `D²f` is `K₂`-Lipschitz.

* `taylor2`: `‖Df b − Df a − D²f a (b − a)‖ ≤ K₂ ‖b − a‖²`;
* `second_order`: if `Z` solves the **second variational equation**
  `Z' v = Df(x) ∘ Z v + D²f(x)(Y v) ∘ Y`, `Z(0) = 0`, then
  `‖Y_y(t) − Y_x(t) − Z(t) h‖ ≤ C(t) ‖h‖²` for trajectories with `y(0) = x(0) + h`;
* `variation_differentiable`: `ξ ↦ Y(t, ξ)` is Fréchet differentiable with derivative `Z(t)`;
* `flow_twice_differentiable`: hence `ξ ↦ D_ξΦ(t, ξ)` is differentiable: **the flow is twice
  Fréchet differentiable in the initial point**, with second derivative the solution of the
  second variational equation.
-/

open Set Filter Topology Asymptotics

namespace FormalPhys.SecondVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Gronwall bookkeeping -/

theorem gb_smul (L a c x : ℝ) : gronwallBound 0 L (a * c) x = a * gronwallBound 0 L c x := by
  by_cases hL : L = 0
  · simp only [hL, gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hL]; ring

theorem gb_mono {L ε s T : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hs : 0 ≤ s) (hsT : s ≤ T) :
    gronwallBound 0 L ε s ≤ gronwallBound 0 L ε T := by
  by_cases hL0 : L = 0
  · simp only [hL0, gronwallBound_K0]; nlinarith
  · simp only [gronwallBound_of_K_ne_0 hL0, zero_mul, zero_add]
    have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hε hLp.le)
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hL)
    linarith

theorem gb_nonneg {L ε T : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    0 ≤ gronwallBound 0 L ε T := by
  have := gb_mono hL hε le_rfl hT
  rwa [gronwallBound_x0] at this

theorem gb_mono_eps {L ε ε' T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (h : ε ≤ ε') :
    gronwallBound 0 L ε T ≤ gronwallBound 0 L ε' T := by
  have h1 := gb_smul L ε 1 T; have h2 := gb_smul L ε' 1 T
  rw [mul_one] at h1 h2
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right h (gb_nonneg hL zero_le_one hT)

/-- Gronwall from a zero start, bounded at the end of the interval. -/
theorem gron {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r r' : ℝ → F}
    {L ε T : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hr : ∀ s, HasDerivAt r (r' s) s) (h0 : r 0 = 0)
    (hb : ∀ s ∈ Ico (0 : ℝ) T, ‖r' s‖ ≤ L * ‖r s‖ + ε) :
    ∀ s ∈ Icc (0 : ℝ) T, ‖r s‖ ≤ gronwallBound 0 L ε T := by
  intro s hs
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := r) (f' := r') (δ := 0)
    (a := 0) (b := s) (fun s _ => (hr s).continuousAt.continuousWithinAt)
    (fun s _ => (hr s).hasDerivWithinAt) (by simp [h0])
    (fun u hu => hb u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩) s ⟨hs.1, le_rfl⟩
  rw [sub_zero] at this
  exact this.trans (gb_mono hL hε hs.1 hs.2)

/-! ### Taylor bounds for the derivative -/

variable {f : E → E} {Df : E → E →L[ℝ] E} {D2f : E → E →L[ℝ] (E →L[ℝ] E)} {L M K₂ : ℝ}

theorem Df_lipschitz (hD2 : ∀ z, HasFDerivAt Df (D2f z) z) (hD2b : ∀ z, ‖D2f z‖ ≤ M)
    (a b : E) : ‖Df a - Df b‖ ≤ M * ‖a - b‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hD2 z).hasFDerivWithinAt) (fun z _ => hD2b z) (mem_univ b) (mem_univ a)

/-- Second-order Taylor bound: `‖Df b − Df a − D²f a (b − a)‖ ≤ K₂ ‖b − a‖²`. -/
theorem taylor2 (hK : 0 ≤ K₂) (hD2 : ∀ z, HasFDerivAt Df (D2f z) z)
    (hD2L : ∀ a b, ‖D2f a - D2f b‖ ≤ K₂ * ‖a - b‖) (a b : E) :
    ‖Df b - Df a - D2f a (b - a)‖ ≤ K₂ * ‖b - a‖ ^ 2 := by
  have hs : Convex ℝ (segment ℝ a b) := convex_segment a b
  have hbound : ∀ z ∈ segment ℝ a b, ‖D2f z - D2f a‖ ≤ K₂ * ‖b - a‖ := fun z hz =>
    (hD2L z a).trans (mul_le_mul_of_nonneg_left
      (SmoothDependenceND.norm_sub_le_of_mem_segment hz) hK)
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hD2 z).hasFDerivWithinAt) hbound (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  calc ‖Df b - Df a - D2f a (b - a)‖ ≤ K₂ * ‖b - a‖ * ‖b - a‖ := this
    _ = K₂ * ‖b - a‖ ^ 2 := by ring

/-! ### The second variational estimate -/

/-- Growth of a solution of the variational equation: `‖Y(s)‖ ≤ e^{Ls}`. -/
theorem norm_Y_le (hDfb : ∀ z, ‖Df z‖ ≤ L) (x : ℝ → E) (Y : ℝ → E →L[ℝ] E)
    (hY : ∀ s, HasDerivAt Y ((Df (x s)).comp (Y s)) s) (hY0 : Y 0 = ContinuousLinearMap.id ℝ E)
    {T : ℝ} (hL : 0 ≤ L) : ∀ s ∈ Icc (0 : ℝ) T, ‖Y s‖ ≤ Real.exp (L * T) := by
  intro s hs
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := Y) (δ := 1) (ε := 0) (K := L)
    (a := 0) (b := s) (fun s _ => (hY s).continuousAt.continuousWithinAt)
    (fun s _ => (hY s).hasDerivWithinAt) (by rw [hY0]; exact ContinuousLinearMap.norm_id_le)
    (fun u _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDfb _) (norm_nonneg _))) s ⟨hs.1, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0, one_mul] at this
  exact this.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL))

/-- The constant of the second-order estimate. -/
noncomputable def C2 (L M K₂ T : ℝ) : ℝ :=
  gronwallBound 0 L (K₂ * Real.exp (L * T) ^ 3
    + M * Real.exp (L * T) * gronwallBound 0 L (M * Real.exp (2 * L * T)) T
    + M * Real.exp (L * T) * gronwallBound 0 L (M * Real.exp (L * T) ^ 2) T) T

/-- **The second-order estimate.** -/
theorem second_order (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K₂)
    (hfd : ∀ z, HasFDerivAt f (Df z) z) (hDfb : ∀ z, ‖Df z‖ ≤ L)
    (hD2 : ∀ z, HasFDerivAt Df (D2f z) z) (hD2b : ∀ z, ‖D2f z‖ ≤ M)
    (hD2L : ∀ a b, ‖D2f a - D2f b‖ ≤ K₂ * ‖a - b‖)
    (x y : ℝ → E) (Yx Yy : ℝ → E →L[ℝ] E) (Z : ℝ → E →L[ℝ] (E →L[ℝ] E))
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t)
    (hYx : ∀ t, HasDerivAt Yx ((Df (x t)).comp (Yx t)) t)
    (hYy : ∀ t, HasDerivAt Yy ((Df (y t)).comp (Yy t)) t)
    (hZ : ∀ t v, HasDerivAt (fun s => Z s v)
      ((Df (x t)).comp (Z t v) + (D2f (x t) (Yx t v)).comp (Yx t)) t)
    (h : E) (h0 : y 0 = x 0 + h) (hYx0 : Yx 0 = ContinuousLinearMap.id ℝ E)
    (hYy0 : Yy 0 = ContinuousLinearMap.id ℝ E) (hZ0 : Z 0 = 0) (T : ℝ) (hT : 0 ≤ T) :
    ‖Yy T - Yx T - Z T h‖ ≤ ‖h‖ ^ 2 * C2 L M K₂ T := by
  set e := Real.exp (L * T) with he_def
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hDfL := Df_lipschitz hD2 hD2b
  -- (B1) growth of `Yx`, `Yy`
  have B1x := norm_Y_le hDfb x Yx hYx hYx0 (T := T) hL
  have B1y := norm_Y_le hDfb y Yy hYy hYy0 (T := T) hL
  -- (B2) separation of trajectories
  have hlip : LipschitzWith (Real.toNNReal L) f := by
    apply lipschitzWith_of_nnnorm_fderiv_le (fun z => (hfd z).differentiableAt)
    intro z
    rw [(hfd z).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL]
    exact hDfb z
  have B2 : ∀ s ∈ Icc (0 : ℝ) T, ‖y s - x s‖ ≤ ‖h‖ * e := by
    intro s hs
    have := FlowDependence.dependence (v := fun _ => f) (fun _ => hlip) hy hx s hs
    rw [dist_eq_norm, dist_eq_norm, h0, Real.coe_toNNReal _ hL] at this
    simp only [add_sub_cancel_left, norm_neg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hL)) (norm_nonneg _))
  -- (B3) first-order remainder
  set G1 := gronwallBound 0 L (M * Real.exp (2 * L * T)) T
  have B3 : ∀ s ∈ Icc (0 : ℝ) T, ‖y s - x s - Yx s h‖ ≤ ‖h‖ ^ 2 * G1 := by
    intro s hs
    have := SmoothDependenceND.first_order hL hM hfd hDfb hDfL x y Yx hx hy hYx h h0 hYx0 s hs.1
    refine this.trans ?_
    rw [show M * ‖h‖ ^ 2 * Real.exp (2 * L * s) = ‖h‖ ^ 2 * (M * Real.exp (2 * L * s)) by ring,
      gb_smul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (gb_mono hL (by positivity) hs.1 hs.2).trans (gb_mono_eps hL hT ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hs.2])) hM
  -- (B4) Lipschitz dependence of `Y`
  set C4 := gronwallBound 0 L (M * e ^ 2) T
  have B4 : ∀ s ∈ Icc (0 : ℝ) T, ‖Yy s - Yx s‖ ≤ ‖h‖ * C4 := by
    have hr : ∀ s, HasDerivAt (fun s => Yy s - Yx s)
        ((Df (y s)).comp (Yy s) - (Df (x s)).comp (Yx s)) s := fun s => (hYy s).sub (hYx s)
    have := gron (ε := ‖h‖ * (M * e ^ 2)) (T := T) hL (by positivity) hr (by simp [hYx0, hYy0]) ?_
    · intro s hs; rw [← gb_smul]; exact this s hs
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have hsplit : (Df (y s)).comp (Yy s) - (Df (x s)).comp (Yx s)
        = (Df (x s)).comp (Yy s - Yx s) + (Df (y s) - Df (x s)).comp (Yy s) := by
      ext v; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(Df (x s)).comp (Yy s - Yx s)‖ ≤ L * ‖Yy s - Yx s‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDfb _) (norm_nonneg _))
    have t2 : ‖(Df (y s) - Df (x s)).comp (Yy s)‖ ≤ ‖h‖ * (M * e ^ 2) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have a1 := (hDfL (y s) (x s)).trans (mul_le_mul_of_nonneg_left (B2 s hs') hM)
      have a2 := B1y s hs'
      calc ‖Df (y s) - Df (x s)‖ * ‖Yy s‖ ≤ (M * (‖h‖ * e)) * e :=
            mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
        _ = ‖h‖ * (M * e ^ 2) := by ring
    linarith
  -- the main Gronwall argument
  set ε := K₂ * e ^ 3 + M * e * G1 + M * e * C4
  have hG1 : 0 ≤ G1 := gb_nonneg hL (by positivity) hT
  have hC4 : 0 ≤ C4 := gb_nonneg hL (by positivity) hT
  have hr : ∀ s, HasDerivAt (fun s => Yy s - Yx s - Z s h)
      ((Df (y s)).comp (Yy s) - (Df (x s)).comp (Yx s)
        - ((Df (x s)).comp (Z s h) + (D2f (x s) (Yx s h)).comp (Yx s))) s :=
    fun s => ((hYy s).sub (hYx s)).sub (hZ s h)
  have hmain := gron (ε := ‖h‖ ^ 2 * ε) (T := T) hL (by positivity) hr (by simp [hYx0, hYy0, hZ0]) ?_
  · have := hmain T ⟨hT, le_rfl⟩
    rw [gb_smul] at this
    exact this
  intro s hs
  have hs' := Ico_subset_Icc_self hs
  set W := Yy s - Yx s - Z s h
  have hsplit : (Df (y s)).comp (Yy s) - (Df (x s)).comp (Yx s)
        - ((Df (x s)).comp (Z s h) + (D2f (x s) (Yx s h)).comp (Yx s))
      = (Df (x s)).comp W + (Df (y s) - Df (x s) - D2f (x s) (y s - x s)).comp (Yy s)
        + (D2f (x s) (y s - x s - Yx s h)).comp (Yy s)
        + (D2f (x s) (Yx s h)).comp (Yy s - Yx s) := by
    ext v; simp only [W, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, map_sub]; abel
  rw [hsplit]
  have t0 : ‖(Df (x s)).comp W‖ ≤ L * ‖W‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hDfb _) (norm_nonneg _))
  have hyx := B2 s hs'
  have hYy := B1y s hs'
  have hYx := B1x s hs'
  have t1 : ‖(Df (y s) - Df (x s) - D2f (x s) (y s - x s)).comp (Yy s)‖ ≤ ‖h‖ ^ 2 * (K₂ * e ^ 3) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have a1 := taylor2 hK hD2 hD2L (x s) (y s)
    have a2 : ‖y s - x s‖ ^ 2 ≤ (‖h‖ * e) ^ 2 := pow_le_pow_left (norm_nonneg _) hyx 2
    calc _ ≤ (K₂ * (‖h‖ * e) ^ 2) * e :=
          mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left a2 hK)) hYy (norm_nonneg _)
            (by positivity)
      _ = ‖h‖ ^ 2 * (K₂ * e ^ 3) := by ring
  have t2 : ‖(D2f (x s) (y s - x s - Yx s h)).comp (Yy s)‖ ≤ ‖h‖ ^ 2 * (M * e * G1) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have a1 : ‖D2f (x s) (y s - x s - Yx s h)‖ ≤ M * (‖h‖ ^ 2 * G1) :=
      ((D2f (x s)).le_opNorm _).trans (mul_le_mul (hD2b _) (B3 s hs') (norm_nonneg _) hM)
    calc _ ≤ (M * (‖h‖ ^ 2 * G1)) * e := mul_le_mul a1 hYy (norm_nonneg _) (by positivity)
      _ = ‖h‖ ^ 2 * (M * e * G1) := by ring
  have t3 : ‖(D2f (x s) (Yx s h)).comp (Yy s - Yx s)‖ ≤ ‖h‖ ^ 2 * (M * e * C4) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have a0 : ‖Yx s h‖ ≤ e * ‖h‖ :=
      ((Yx s).le_opNorm h).trans (mul_le_mul_of_nonneg_right hYx (norm_nonneg _))
    have a1 : ‖D2f (x s) (Yx s h)‖ ≤ M * (e * ‖h‖) :=
      ((D2f (x s)).le_opNorm _).trans (mul_le_mul (hD2b _) a0 (norm_nonneg _) hM)
    calc _ ≤ (M * (e * ‖h‖)) * (‖h‖ * C4) :=
          mul_le_mul a1 (B4 s hs') (norm_nonneg _) (by positivity)
      _ = ‖h‖ ^ 2 * (M * e * C4) := by ring
  have := norm_add_le ((Df (x s)).comp W + (Df (y s) - Df (x s) - D2f (x s) (y s - x s)).comp (Yy s)
        + (D2f (x s) (y s - x s - Yx s h)).comp (Yy s)) ((D2f (x s) (Yx s h)).comp (Yy s - Yx s))
  have := norm_add_le ((Df (x s)).comp W + (Df (y s) - Df (x s) - D2f (x s) (y s - x s)).comp (Yy s))
        ((D2f (x s) (y s - x s - Yx s h)).comp (Yy s))
  have := norm_add_le ((Df (x s)).comp W) ((Df (y s) - Df (x s) - D2f (x s) (y s - x s)).comp (Yy s))
  simp only [ε]
  nlinarith

/-- **The variation `Y(t, ξ)` is Fréchet differentiable in `ξ`**, with derivative the solution of
the second variational equation. -/
theorem variation_differentiable (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K₂)
    (hfd : ∀ z, HasFDerivAt f (Df z) z) (hDfb : ∀ z, ‖Df z‖ ≤ L)
    (hD2 : ∀ z, HasFDerivAt Df (D2f z) z) (hD2b : ∀ z, ‖D2f z‖ ≤ M)
    (hD2L : ∀ a b, ‖D2f a - D2f b‖ ≤ K₂ * ‖a - b‖)
    (Φ : ℝ → E → E) (hΦ : ∀ ξ t, HasDerivAt (fun s => Φ s ξ) (f (Φ t ξ)) t)
    (hΦ0 : ∀ ξ, Φ 0 ξ = ξ) (Y : ℝ → E → E →L[ℝ] E)
    (hY : ∀ ξ t, HasDerivAt (fun s => Y s ξ) ((Df (Φ t ξ)).comp (Y t ξ)) t)
    (hY0 : ∀ ξ, Y 0 ξ = ContinuousLinearMap.id ℝ E) (ξ₀ : E) (Z : ℝ → E →L[ℝ] (E →L[ℝ] E))
    (hZ : ∀ t v, HasDerivAt (fun s => Z s v)
      ((Df (Φ t ξ₀)).comp (Z t v) + (D2f (Φ t ξ₀) (Y t ξ₀ v)).comp (Y t ξ₀)) t)
    (hZ0 : Z 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    HasFDerivAt (fun ξ => Y t ξ) (Z t) ξ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h => Y t (ξ₀ + h) - Y t ξ₀ - Z t h) =O[𝓝 0] fun h : E => ‖h‖ ^ 2 := by
    apply IsBigO.of_bound (C2 L M K₂ t)
    filter_upwards with h
    have := second_order hL hM hK hfd hDfb hD2 hD2b hD2L (fun s => Φ s ξ₀)
      (fun s => Φ s (ξ₀ + h)) (fun s => Y s ξ₀) (fun s => Y s (ξ₀ + h)) Z (hΦ ξ₀) (hΦ (ξ₀ + h))
      (hY ξ₀) (hY (ξ₀ + h)) hZ h (by simp [hΦ0]) (hY0 ξ₀) (hY0 (ξ₀ + h)) hZ0 t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith
  have h1 : (fun h : E => ‖h‖ ^ 2) =o[𝓝 0] fun h : E => ‖h‖ :=
    (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto
      (tendsto_norm_zero (E := E))
  exact hO.trans_isLittleO (isLittleO_norm_right.1 h1)

/-- **The flow is twice Fréchet differentiable in the initial point:** `ξ ↦ D_ξΦ(t, ξ)` has
derivative `Z(t)` at `ξ₀`, the solution of the second variational equation. -/
theorem flow_twice_differentiable (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K₂)
    (hfd : ∀ z, HasFDerivAt f (Df z) z) (hDfb : ∀ z, ‖Df z‖ ≤ L)
    (hD2 : ∀ z, HasFDerivAt Df (D2f z) z) (hD2b : ∀ z, ‖D2f z‖ ≤ M)
    (hD2L : ∀ a b, ‖D2f a - D2f b‖ ≤ K₂ * ‖a - b‖)
    (Φ : ℝ → E → E) (hΦ : ∀ ξ t, HasDerivAt (fun s => Φ s ξ) (f (Φ t ξ)) t)
    (hΦ0 : ∀ ξ, Φ 0 ξ = ξ) (Y : ℝ → E → E →L[ℝ] E)
    (hY : ∀ ξ t, HasDerivAt (fun s => Y s ξ) ((Df (Φ t ξ)).comp (Y t ξ)) t)
    (hY0 : ∀ ξ, Y 0 ξ = ContinuousLinearMap.id ℝ E) (ξ₀ : E) (Z : ℝ → E →L[ℝ] (E →L[ℝ] E))
    (hZ : ∀ t v, HasDerivAt (fun s => Z s v)
      ((Df (Φ t ξ₀)).comp (Z t v) + (D2f (Φ t ξ₀) (Y t ξ₀ v)).comp (Y t ξ₀)) t)
    (hZ0 : Z 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    (∀ ξ, HasFDerivAt (fun ξ => Φ t ξ) (Y t ξ) ξ) ∧
      HasFDerivAt (fderiv ℝ (fun ξ => Φ t ξ)) (Z t) ξ₀ := by
  have h1 : ∀ ξ, HasFDerivAt (fun ξ => Φ t ξ) (Y t ξ) ξ := fun ξ =>
    SmoothDependenceND.flow_differentiable hL hM hfd hDfb (Df_lipschitz hD2 hD2b) Φ hΦ hΦ0 ξ
      (fun s => Y s ξ) (hY ξ) (hY0 ξ) t ht
  refine ⟨h1, ?_⟩
  have : fderiv ℝ (fun ξ => Φ t ξ) = fun ξ => Y t ξ := funext fun ξ => (h1 ξ).fderiv
  rw [this]
  exact variation_differentiable hL hM hK hfd hDfb hD2 hD2b hD2L Φ hΦ hΦ0 Y hY hY0 ξ₀ Z hZ hZ0 t ht

end FormalPhys.SecondVariation
