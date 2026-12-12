import Mathlib

/-!
# The Poincaré lemma for 1-forms (closed ⇒ exact)

On a finite-dimensional real normed space `E`, a `C¹` 1-form `ω : E → E →L[ℝ] ℝ` is **closed**
when its derivative is symmetric, `Dω(x)(v)(w) = Dω(x)(w)(v)` (for `E = ℝ³` and `ω = E·dx`
this is `curl E = 0`). This module proves it is **exact**: the potential
`φ(x) = ∫₀¹ ω(t x)(x) dt` satisfies `Dφ = ω` (`exact`), so every curl-free static field is a
gradient (`curl_free_is_gradient`), with uniqueness of the potential up to a constant
(`potential_unique`).
-/

open MeasureTheory Metric Set

namespace FormalPhys.PoincareLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Closedness of a 1-form. -/
def Closed (ω : E → E →L[ℝ] ℝ) : Prop := ∀ x v w, fderiv ℝ ω x v w = fderiv ℝ ω x w v

/-- The radial potential. -/
noncomputable def potential (ω : E → E →L[ℝ] ℝ) (x : E) : ℝ := ∫ t in (0 : ℝ)..1, ω (t • x) x

/-- The `x`-derivative of the integrand. -/
noncomputable def F' (ω : E → E →L[ℝ] ℝ) (x : E) (t : ℝ) : E →L[ℝ] ℝ :=
  ω (t • x) + t • (fderiv ℝ ω (t • x)).flip x

variable {ω : E → E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_integrand (hω : ContDiff ℝ 1 ω) (t : ℝ) (x : E) :
    HasFDerivAt (fun y => ω (t • y) y) (F' ω x t) x := by
  have hd : HasFDerivAt (fun y => ω (t • y))
      ((fderiv ℝ ω (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x := by
    have h1 : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul t
    exact ((hω.differentiable le_rfl (t • x)).hasFDerivAt).comp x h1
  have := hd.clm_apply (hasFDerivAt_id x)
  convert this using 1
  ext h
  simp [F', add_comm]

omit [FiniteDimensional ℝ E] in
theorem continuous_F' (hω : ContDiff ℝ 1 ω) :
    Continuous (fun p : ℝ × E => F' ω p.2 p.1) := by
  have h1 : Continuous (fun p : ℝ × E => p.1 • p.2) := continuous_fst.smul continuous_snd
  have hc : Continuous (fderiv ℝ ω) := hω.continuous_fderiv le_rfl
  unfold F'
  refine (hω.continuous.comp h1).add (continuous_fst.smul ?_)
  exact ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp (hc.comp h1)).clm_apply
    continuous_snd

/-- **Poincaré lemma**: a closed `C¹` 1-form is the derivative of its radial potential. -/
theorem exact (hω : ContDiff ℝ 1 ω) (hc : Closed ω) (x₀ : E) :
    HasFDerivAt (potential ω) (ω x₀) x₀ := by
  -- a uniform bound for the derivative of the integrand
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) (‖x₀‖ + 1))).exists_bound_of_continuousOn
    (continuous_F' hω).continuousOn
  have hcont : ∀ x : E, Continuous (fun t : ℝ => ω (t • x) x) := fun x =>
    (hω.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hD := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := 0) (b := 1) (F := fun x t => ω (t • x) x) (F' := F' ω) (x₀ := x₀)
    (bound := fun _ => C) zero_lt_one
    (Filter.Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont x₀).intervalIntegrable 0 1)
    ((continuous_F' hω).comp (continuous_id.prod_mk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht x hx => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      have hx' : x ∈ closedBall (0 : E) (‖x₀‖ + 1) := by
        rw [mem_closedBall, dist_zero_right]
        have := norm_le_norm_add_norm_sub' x x₀
        rw [mem_ball, dist_eq_norm] at hx
        linarith [norm_sub_rev x x₀]
      exact hC (t, x) ⟨ht', hx'⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => hasFDerivAt_integrand hω t x)
  convert hD using 1
  -- evaluate the integral of the derivative
  have hint : IntervalIntegrable (F' ω x₀) volume 0 1 :=
    ((continuous_F' hω).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
  ext h
  rw [ContinuousLinearMap.intervalIntegral_apply hint]
  -- `g t = t · ω(t x₀)(h)` is an antiderivative
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s * ω (s • x₀) h) (F' ω x₀ t h) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => ω (s • x₀)) (fderiv ℝ ω (t • x₀) ((1 : ℝ) • x₀)) t :=
      ((hω.differentiable le_rfl (t • x₀)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const x₀)
    have h2 : HasDerivAt (fun s : ℝ => ω (s • x₀) h) (fderiv ℝ ω (t • x₀) ((1 : ℝ) • x₀) h) t :=
      (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt t h1
    convert (hasDerivAt_id t).mul h2 using 1
    simp [F', hc (t • x₀) h x₀]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_F' hω).comp (continuous_id.prod_mk continuous_const)).clm_apply
      continuous_const |>.intervalIntegrable 0 1)]
  simp

/-- **Curl-free fields are gradients**: there is a potential with `Dφ = ω` everywhere. -/
theorem curl_free_is_gradient (hω : ContDiff ℝ 1 ω) (hc : Closed ω) :
    ∃ φ : E → ℝ, ∀ x, HasFDerivAt φ (ω x) x :=
  ⟨potential ω, exact hω hc⟩

omit [FiniteDimensional ℝ E] in
/-- The potential is unique up to an additive constant. -/
theorem potential_unique {φ ψ : E → ℝ} (hφ : ∀ x, HasFDerivAt φ (ω x) x)
    (hψ : ∀ x, HasFDerivAt ψ (ω x) x) : ∃ c, ∀ x, φ x = ψ x + c := by
  refine ⟨φ 0 - ψ 0, fun x => ?_⟩
  have hd : ∀ y, HasFDerivAt (fun z => φ z - ψ z) (0 : E →L[ℝ] ℝ) y := fun y => by
    simpa using (hφ y).sub (hψ y)
  have := is_const_of_fderiv_eq_zero (f := fun z => φ z - ψ z)
    (fun y => (hd y).differentiableAt) (fun y => (hd y).fderiv) x 0
  simp only at this; linarith

omit [FiniteDimensional ℝ E] in
/-- Conversely, every gradient of a `C²` function is closed (symmetry of second derivatives). -/
theorem gradient_closed {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) : Closed (fderiv ℝ φ) := by
  intro x v w
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  exact second_derivative_symmetric (f := φ)
    (fun y => (hφ.differentiable (by norm_num) y).hasFDerivAt)
    ((hd.differentiable le_rfl x).hasFDerivAt) v w
