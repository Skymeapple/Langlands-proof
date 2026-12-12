import FormalPhys.FlowDependence

/-!
# Differentiable dependence on initial data in any normed space

The multi-dimensional (indeed Banach-space) version of `SmoothDependence`. Let `E` be a real
normed space and `f : E → E` a field with derivative `Df : E → (E →L[ℝ] E)` that is bounded,
`‖Df z‖ ≤ L`, and Lipschitz, `‖Df a − Df b‖ ≤ K ‖a − b‖`. Let `x`, `y` solve `ẋ = f(x)` with
`y(0) = x(0) + h`, and let the operator `Y(t)` solve the **variational equation**
`Y' = Df(x(t)) ∘ Y`, `Y(0) = id`.

* `taylor_bound`: `‖f b − f a − Df a (b − a)‖ ≤ K ‖b − a‖²`;
* `first_order`: for `t ≥ 0`, `‖y(t) − x(t) − Y(t) h‖ ≤ gronwallBound 0 L (K ‖h‖² e^{2Lt}) t`;
* `flow_differentiable`: a flow `Φ(t, ξ)` is Fréchet differentiable in the initial point,
  with derivative `Y(t)`, the solution of the variational equation.
-/

open Set Filter Topology Asymptotics

namespace FormalPhys.SmoothDependenceND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → E} {Df : E → E →L[ℝ] E} {L K : ℝ}

lemma norm_sub_le_of_mem_segment {a b z : E} (hz : z ∈ segment ℝ a b) :
    ‖z - a‖ ≤ ‖b - a‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

/-- First-order Taylor bound for a field with `K`-Lipschitz derivative. -/
theorem taylor_bound (hK : 0 ≤ K) (hfd : ∀ z, HasFDerivAt f (Df z) z)
    (hDfL : ∀ a b, ‖Df a - Df b‖ ≤ K * ‖a - b‖) (a b : E) :
    ‖f b - f a - Df a (b - a)‖ ≤ K * ‖b - a‖ ^ 2 := by
  have hs : Convex ℝ (segment ℝ a b) := convex_segment a b
  have hbound : ∀ z ∈ segment ℝ a b, ‖Df z - Df a‖ ≤ K * ‖b - a‖ := fun z hz =>
    (hDfL z a).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hK)
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hfd z).hasFDerivWithinAt) hbound (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  calc ‖f b - f a - Df a (b - a)‖ ≤ K * ‖b - a‖ * ‖b - a‖ := this
    _ = K * ‖b - a‖ ^ 2 := by ring

/-- **First-order expansion of the flow in the initial data.** -/
theorem first_order (hL : 0 ≤ L) (hK : 0 ≤ K) (hfd : ∀ z, HasFDerivAt f (Df z) z)
    (hDfb : ∀ z, ‖Df z‖ ≤ L) (hDfL : ∀ a b, ‖Df a - Df b‖ ≤ K * ‖a - b‖)
    (x y : ℝ → E) (Y : ℝ → E →L[ℝ] E)
    (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t)
    (hY : ∀ t, HasDerivAt Y ((Df (x t)).comp (Y t)) t) (h : E) (h0 : y 0 = x 0 + h)
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ E) (t : ℝ) (ht : 0 ≤ t) :
    ‖y t - x t - Y t h‖ ≤ gronwallBound 0 L (K * ‖h‖ ^ 2 * Real.exp (2 * L * t)) t := by
  have hlip : LipschitzWith (Real.toNNReal L) f := by
    apply lipschitzWith_of_nnnorm_fderiv_le (fun z => (hfd z).differentiableAt)
    intro z
    rw [(hfd z).fderiv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL]
    exact hDfb z
  have hsep : ∀ s ∈ Icc (0 : ℝ) t, ‖y s - x s‖ ≤ ‖h‖ * Real.exp (L * s) := by
    intro s hs
    have := FlowDependence.dependence (v := fun _ => f) (fun _ => hlip) hy hx s hs
    rw [dist_eq_norm, dist_eq_norm, h0, Real.coe_toNNReal _ hL] at this
    simpa using this
  set r := fun s => y s - x s - Y s h
  set r' := fun s => f (y s) - f (x s) - Df (x s) (Y s h)
  have hr : ∀ s, HasDerivAt r (r' s) s := by
    intro s
    have hYh : HasDerivAt (fun s => Y s h) ((Df (x s)).comp (Y s) h) s := by
      have := (hY s).clm_apply (hasDerivAt_const s h)
      simpa using this
    exact ((hy s).sub (hx s)).sub hYh
  have hr0 : r 0 = 0 := by simp [r, h0, hY0]
  have hbound : ∀ s ∈ Ico (0 : ℝ) t,
      ‖r' s‖ ≤ L * ‖r s‖ + K * ‖h‖ ^ 2 * Real.exp (2 * L * t) := by
    intro s hs
    have hsplit : r' s = (f (y s) - f (x s) - Df (x s) (y s - x s)) + Df (x s) (r s) := by
      simp only [r, r', map_sub]; abel
    have h1 := taylor_bound hK hfd hDfL (x s) (y s)
    have h2 : ‖y s - x s‖ ^ 2 ≤ ‖h‖ ^ 2 * Real.exp (2 * L * t) := by
      have hsq := hsep s (Ico_subset_Icc_self hs)
      have e2 : ‖h‖ ^ 2 * Real.exp (2 * L * s) = (‖h‖ * Real.exp (L * s)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      have e3 : Real.exp (2 * L * s) ≤ Real.exp (2 * L * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2.le])
      calc ‖y s - x s‖ ^ 2 ≤ (‖h‖ * Real.exp (L * s)) ^ 2 :=
            pow_le_pow_left (norm_nonneg _) hsq 2
        _ = ‖h‖ ^ 2 * Real.exp (2 * L * s) := e2.symm
        _ ≤ ‖h‖ ^ 2 * Real.exp (2 * L * t) := mul_le_mul_of_nonneg_left e3 (sq_nonneg _)
    rw [hsplit]
    calc ‖f (y s) - f (x s) - Df (x s) (y s - x s) + Df (x s) (r s)‖
        ≤ ‖f (y s) - f (x s) - Df (x s) (y s - x s)‖ + ‖Df (x s) (r s)‖ := norm_add_le _ _
      _ ≤ K * ‖y s - x s‖ ^ 2 + L * ‖r s‖ :=
          add_le_add h1 (((Df (x s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hDfb _) (norm_nonneg _)))
      _ ≤ K * (‖h‖ ^ 2 * Real.exp (2 * L * t)) + L * ‖r s‖ := by gcongr
      _ = L * ‖r s‖ + K * ‖h‖ ^ 2 * Real.exp (2 * L * t) := by ring
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := r) (f' := r') (δ := 0)
    (fun s _ => (hr s).continuousAt.continuousWithinAt)
    (fun s _ => (hr s).hasDerivWithinAt) (by simp [hr0]) hbound t ⟨ht, le_rfl⟩
  simpa [r] using this

lemma gronwall_scale (L c h t : ℝ) :
    gronwallBound 0 L (c * h ^ 2) t = h ^ 2 * gronwallBound 0 L c t := by
  by_cases hL : L = 0
  · simp only [hL, gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hL]; ring

/-- **The flow is Fréchet differentiable in its initial point**, with derivative the solution
of the variational equation. -/
theorem flow_differentiable (hL : 0 ≤ L) (hK : 0 ≤ K) (hfd : ∀ z, HasFDerivAt f (Df z) z)
    (hDfb : ∀ z, ‖Df z‖ ≤ L) (hDfL : ∀ a b, ‖Df a - Df b‖ ≤ K * ‖a - b‖)
    (Φ : ℝ → E → E) (hΦ : ∀ ξ t, HasDerivAt (fun s => Φ s ξ) (f (Φ t ξ)) t)
    (hΦ0 : ∀ ξ, Φ 0 ξ = ξ) (ξ₀ : E) (Y : ℝ → E →L[ℝ] E)
    (hY : ∀ t, HasDerivAt Y ((Df (Φ t ξ₀)).comp (Y t)) t)
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ E) (t : ℝ) (ht : 0 ≤ t) :
    HasFDerivAt (fun ξ => Φ t ξ) (Y t) ξ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set G := gronwallBound 0 L (K * Real.exp (2 * L * t)) t
  have hO : (fun h => Φ t (ξ₀ + h) - Φ t ξ₀ - Y t h) =O[𝓝 0] fun h : E => ‖h‖ ^ 2 := by
    apply IsBigO.of_bound G
    filter_upwards with h
    have := first_order hL hK hfd hDfb hDfL (fun s => Φ s ξ₀) (fun s => Φ s (ξ₀ + h)) Y
      (hΦ ξ₀) (hΦ (ξ₀ + h)) hY h (by simp [hΦ0]) hY0 t ht
    rw [show K * ‖h‖ ^ 2 * Real.exp (2 * L * t) = K * Real.exp (2 * L * t) * ‖h‖ ^ 2 by ring,
      gronwall_scale] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith
  have h1 : (fun h : E => ‖h‖ ^ 2) =o[𝓝 0] fun h : E => ‖h‖ :=
    (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto
      (tendsto_norm_zero (E := E))
  exact hO.trans_isLittleO (isLittleO_norm_right.1 h1)

end FormalPhys.SmoothDependenceND
