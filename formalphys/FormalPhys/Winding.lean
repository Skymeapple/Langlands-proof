import Mathlib

/-!
# The SSH winding number as a contour integral

For the Su–Schrieffer–Heeger chain the chiral off-diagonal Bloch block is
`h(k) = v + w e^{ik}`. Its bulk topological invariant is the winding number

  `W = (1/2πi) ∫₀^{2π} h'(k)/h(k) dk`.

We compute this integral by Cauchy's theorem: it is a circle integral of `(z - c)⁻¹`
with `c = -v/w`, so `W = 1` in the topological phase `|v| < |w|` and `W = 0` in the
trivial phase `|v| > |w|`. Together with `SSH.lean` (edge states exist iff `|v| < |w|`)
this is the bulk–boundary correspondence of the SSH chain, with the bulk invariant
defined by the actual integral.
-/

namespace FormalPhys.Winding

open Complex Real Metric

/-- The SSH off-diagonal Bloch function. -/
noncomputable def h (v w : ℂ) (k : ℝ) : ℂ := v + w * exp (k * I)

/-- The winding number `(1/2πi) ∮ h'/h`. -/
noncomputable def winding (v w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ k in (0 : ℝ)..2 * π, I * w * exp (k * I) / h v w k

/-- `h'(k) = i w e^{ik}`: the integrand is the logarithmic derivative of `h`. -/
theorem hasDerivAt_h (v w : ℂ) (k : ℝ) :
    HasDerivAt (h v w) (I * w * exp (k * I)) k := by
  have h1 : HasDerivAt (fun k : ℝ => (k : ℂ) * I) I k := by
    simpa using (hasDerivAt_id (k : ℂ)).comp_ofReal.mul_const I
  have h2 := (h1.cexp).const_mul w
  have h3 := h2.const_add v
  convert h3 using 1; ring

/-- The winding integral is the Cauchy integral of `(z + v/w)⁻¹` over the unit circle. -/
theorem integral_eq_circle (v w : ℂ) (hw : w ≠ 0) :
    (∫ k in (0 : ℝ)..2 * π, I * w * exp (k * I) / h v w k) =
      ∮ z in C(0, 1), (z - (-v / w))⁻¹ := by
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [deriv_circleMap, circleMap_zero, h, smul_eq_mul]
  have : (1 : ℝ) * exp (θ * I) - -v / w = (v + w * exp (θ * I)) / w := by
    field_simp; ring
  push_cast at this ⊢
  rw [this, inv_div]
  ring

/-- **Topological phase**: `|v| < |w|` gives winding number one. -/
theorem winding_topological (v w : ℂ) (h : abs v < abs w) : winding v w = 1 := by
  have hw : w ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact absurd h (not_lt.2 (by positivity))
  unfold winding
  rw [integral_eq_circle v w hw, circleIntegral.integral_sub_inv_of_mem_ball]
  · exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero])
  · rw [mem_ball, dist_zero_right, norm_div, norm_neg]
    have : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [div_lt_one this]; exact h

/-- **Trivial phase**: `|v| > |w|` gives winding number zero. -/
theorem winding_trivial (v w : ℂ) (h : abs w < abs v) : winding v w = 0 := by
  by_cases hw : w = 0
  · simp [winding, hw]
  unfold winding
  rw [integral_eq_circle v w hw]
  set c := -v / w
  have hc : 1 < ‖c‖ := by
    simp only [c, norm_div, norm_neg]
    have : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [one_lt_div this]; exact h
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, z - c ≠ 0 := by
    intro z hz hzc
    rw [sub_eq_zero] at hzc
    rw [mem_closedBall, dist_zero_right, hzc] at hz
    linarith
  rw [circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
    Set.countable_empty, mul_zero]
  · exact (continuousOn_id.sub continuousOn_const).inv₀ hne
  · intro z hz
    exact (differentiableAt_id.sub_const c).inv (hne z (ball_subset_closedBall hz.1))

/-- The winding number is quantized off the transition `|v| = |w|`. -/
theorem winding_quantized (v w : ℂ) (h : abs v ≠ abs w) :
    winding v w = 0 ∨ winding v w = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inr (winding_topological v w h)
  · exact Or.inl (winding_trivial v w h)

end FormalPhys.Winding
