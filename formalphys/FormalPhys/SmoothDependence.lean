import FormalPhys.FlowDependence

/-!
# Differentiable dependence on initial data

For a scalar autonomous ODE `ẋ = f(x)` whose field has a bounded, Lipschitz derivative
(`|f'| ≤ L`, `|f'(a) − f'(b)| ≤ K|a − b|`), let `x` and `y` be solutions with
`y(0) = x(0) + h`, and let `Y` solve the **variational equation** `Y' = f'(x(t)) Y`, `Y(0) = 1`.

* `taylor_bound`: `|f(b) − f(a) − f'(a)(b − a)| ≤ K (b − a)²`;
* `first_order`: for `t ≥ 0`,
  `|y(t) − x(t) − h Y(t)| ≤ h² · G(t)`, where `G(t) = gronwallBound 0 L (K e^{2Lt}) t`
  (via `FlowDependence.dependence` and Grönwall's inequality);
* `flow_differentiable`: hence a flow `Φ(t, ξ)` is differentiable in the initial point, with
  `∂Φ(t, ξ)/∂ξ = Y(t)`: solutions depend differentiably on their initial data, and the
  derivative is the solution of the variational equation.

Together with `FlowDependence.variational` (which assumes a `C²` flow) this gives the
derivative of the flow from the field alone. Existence of the flow itself is Picard–Lindelöf.
-/

open Set Filter Topology Asymptotics

namespace FormalPhys.SmoothDependence

variable {f f' : ℝ → ℝ} {L K : ℝ}

/-- First-order Taylor bound for a field with `K`-Lipschitz derivative. -/
theorem taylor_bound (hfd : ∀ z, HasDerivAt f (f' z) z)
    (hf'L : ∀ a b, |f' a - f' b| ≤ K * |a - b|) (a b : ℝ) :
    |f b - f a - f' a * (b - a)| ≤ K * (b - a) ^ 2 := by
  set g := fun z => f z - f' a * z
  have hg : ∀ z ∈ uIcc a b, HasDerivWithinAt g (f' z - f' a) (uIcc a b) z := by
    intro z _
    have := ((hfd z).sub ((hasDerivAt_id z).const_mul (f' a)))
    simpa [g] using this.hasDerivWithinAt
  have hbound : ∀ z ∈ uIcc a b, ‖f' z - f' a‖ ≤ K * |b - a| := by
    intro z hz
    rw [Real.norm_eq_abs]
    calc |f' z - f' a| ≤ K * |z - a| := hf'L z a
      _ ≤ K * |b - a| := by
        have hK : 0 ≤ K := le_trans (abs_nonneg _) (by simpa using hf'L a (a + 1))
        exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hK
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound (convex_uIcc a b)
    left_mem_uIcc right_mem_uIcc
  simp only [g, Real.norm_eq_abs] at this
  calc |f b - f a - f' a * (b - a)| = |f b - f' a * b - (f a - f' a * a)| := by ring_nf
    _ ≤ K * |b - a| * |b - a| := this
    _ = K * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **First-order expansion of the flow in the initial data.** -/
theorem first_order (hL : 0 ≤ L) (hfd : ∀ z, HasDerivAt f (f' z) z)
    (hf'b : ∀ z, |f' z| ≤ L) (hf'L : ∀ a b, |f' a - f' b| ≤ K * |a - b|)
    (x y Y : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (f (x t)) t) (hy : ∀ t, HasDerivAt y (f (y t)) t)
    (hY : ∀ t, HasDerivAt Y (f' (x t) * Y t) t) (h : ℝ) (h0 : y 0 = x 0 + h) (hY0 : Y 0 = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    |y t - x t - h * Y t| ≤ gronwallBound 0 L (K * h ^ 2 * Real.exp (2 * L * t)) t := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (by simpa using hf'L 0 1)
  -- `f` is `L`-Lipschitz
  have hlip : LipschitzWith (Real.toNNReal L) f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun z => (hfd z).differentiableAt)
    intro z
    rw [(hfd z).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hL]
    exact hf'b z
  -- exponential separation
  have hsep : ∀ s ∈ Icc (0 : ℝ) t, |y s - x s| ≤ |h| * Real.exp (L * s) := by
    intro s hs
    have := FlowDependence.dependence (v := fun _ => f) (fun _ => hlip) hy hx s hs
    rw [Real.dist_eq, Real.dist_eq, h0, Real.coe_toNNReal _ hL] at this
    simpa using this
  set r := fun s => y s - x s - h * Y s
  set r' := fun s => f (y s) - f (x s) - h * (f' (x s) * Y s)
  have hr : ∀ s, HasDerivAt r (r' s) s := fun s => ((hy s).sub (hx s)).sub ((hY s).const_mul h)
  have hr0 : r 0 = 0 := by simp [r, h0, hY0]
  have hbound : ∀ s ∈ Ico (0 : ℝ) t, ‖r' s‖ ≤ L * ‖r s‖ + K * h ^ 2 * Real.exp (2 * L * t) := by
    intro s hs
    have hsplit : r' s = (f (y s) - f (x s) - f' (x s) * (y s - x s)) + f' (x s) * r s := by
      simp only [r, r']; ring
    have h1 := taylor_bound hfd hf'L (x s) (y s)
    have h2 : (y s - x s) ^ 2 ≤ h ^ 2 * Real.exp (2 * L * t) := by
      have hsq := hsep s (Ico_subset_Icc_self hs)
      have e1 : (y s - x s) ^ 2 = |y s - x s| ^ 2 := (sq_abs _).symm
      have e2 : h ^ 2 * Real.exp (2 * L * s) = (|h| * Real.exp (L * s)) ^ 2 := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; push_cast; ring_nf
      have e3 : Real.exp (2 * L * s) ≤ Real.exp (2 * L * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2.le])
      calc (y s - x s) ^ 2 = |y s - x s| ^ 2 := e1
        _ ≤ (|h| * Real.exp (L * s)) ^ 2 := pow_le_pow_left (abs_nonneg _) hsq 2
        _ = h ^ 2 * Real.exp (2 * L * s) := e2.symm
        _ ≤ h ^ 2 * Real.exp (2 * L * t) := mul_le_mul_of_nonneg_left e3 (sq_nonneg h)
    rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |f (y s) - f (x s) - f' (x s) * (y s - x s) + f' (x s) * r s|
        ≤ |f (y s) - f (x s) - f' (x s) * (y s - x s)| + |f' (x s) * r s| := abs_add _ _
      _ ≤ K * (y s - x s) ^ 2 + L * |r s| := by
        rw [abs_mul]
        exact add_le_add h1 (mul_le_mul_of_nonneg_right (hf'b _) (abs_nonneg _))
      _ ≤ K * (h ^ 2 * Real.exp (2 * L * t)) + L * |r s| := by
        gcongr
      _ = L * |r s| + K * h ^ 2 * Real.exp (2 * L * t) := by ring
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := r) (f' := r') (δ := 0)
    (fun s _ => (hr s).continuousAt.continuousWithinAt)
    (fun s _ => (hr s).hasDerivWithinAt) (by simp [hr0]) hbound t ⟨ht, le_rfl⟩
  simpa [r, Real.norm_eq_abs] using this

lemma gronwall_scale (L c h t : ℝ) :
    gronwallBound 0 L (c * h ^ 2) t = h ^ 2 * gronwallBound 0 L c t := by
  by_cases hL : L = 0
  · simp only [hL, gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hL]; ring

/-- **The flow is differentiable in its initial point**, with derivative the solution of the
variational equation. -/
theorem flow_differentiable (hL : 0 ≤ L) (hfd : ∀ z, HasDerivAt f (f' z) z)
    (hf'b : ∀ z, |f' z| ≤ L) (hf'L : ∀ a b, |f' a - f' b| ≤ K * |a - b|)
    (Φ : ℝ → ℝ → ℝ) (hΦ : ∀ ξ t, HasDerivAt (fun s => Φ s ξ) (f (Φ t ξ)) t)
    (hΦ0 : ∀ ξ, Φ 0 ξ = ξ) (ξ₀ : ℝ) (Y : ℝ → ℝ)
    (hY : ∀ t, HasDerivAt Y (f' (Φ t ξ₀) * Y t) t) (hY0 : Y 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun ξ => Φ t ξ) (Y t) ξ₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set G := gronwallBound 0 L (K * Real.exp (2 * L * t)) t
  have hO : (fun h => Φ t (ξ₀ + h) - Φ t ξ₀ - h • Y t) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    apply IsBigO.of_bound G
    filter_upwards with h
    have := first_order hL hfd hf'b hf'L (fun s => Φ s ξ₀) (fun s => Φ s (ξ₀ + h)) Y
      (hΦ ξ₀) (hΦ (ξ₀ + h)) hY h (by simp [hΦ0]) hY0 t ht
    rw [show K * h ^ 2 * Real.exp (2 * L * t) = K * Real.exp (2 * L * t) * h ^ 2 by ring,
      gronwall_scale] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sq_nonneg h)]
    linarith
  exact hO.trans_isLittleO (isLittleO_pow_id (by norm_num))

end FormalPhys.SmoothDependence
