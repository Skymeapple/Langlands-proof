import Mathlib

/-!
# Determinism, continuous dependence on initial data, and the variational equation

For `ẋ = v(t, x)` with `v` Lipschitz in `x` (constant `K`), on any normed space:

* **Determinism:** two solutions with the same initial state coincide (`determinism`), from
  Mathlib's Grönwall uniqueness theorem.
* **Continuous dependence:** `‖x(t) − y(t)‖ ≤ ‖x(a) − y(a)‖ e^{K(t−a)}` (`dependence`).
  Trajectories separate at most exponentially, and `K` bounds the Lyapunov exponent.
* **Variational equation:** if a flow `Φ(t, x)` of the autonomous field `f` is `C²`, then its
  derivative in the initial data obeys `∂ₜ(D_xΦ · w) = Df(Φ) (D_xΦ · w)` (`variational`). This
  is the equation `Φ' = A(t)Φ`, `A(t) = Df(x(t))`, that `LiouvilleDet.volume_preserved` takes as
  hypothesis. So together with `LiouvilleFlow.hamiltonian_divergence_free` it gives Liouville's
  theorem for every `C²` Hamiltonian flow.
-/

open Set

namespace FormalPhys.FlowDependence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Laplacian determinism.** -/
theorem determinism {v : ℝ → E → E} {K : NNReal} (hv : ∀ t, LipschitzWith K (v t))
    {x y : ℝ → E} {a b : ℝ}
    (hx : ∀ t, HasDerivAt x (v t (x t)) t) (hy : ∀ t, HasDerivAt y (v t (y t)) t)
    (h0 : x a = y a) : EqOn x y (Icc a b) :=
  ODE_solution_unique hv (fun t _ => (hx t).continuousAt.continuousWithinAt)
    (fun t _ => (hx t).hasDerivWithinAt) (fun t _ => (hy t).continuousAt.continuousWithinAt)
    (fun t _ => (hy t).hasDerivWithinAt) h0

/-- **Continuous dependence on initial data** with exponential rate `K`. -/
theorem dependence {v : ℝ → E → E} {K : NNReal} (hv : ∀ t, LipschitzWith K (v t))
    {x y : ℝ → E} {a b : ℝ}
    (hx : ∀ t, HasDerivAt x (v t (x t)) t) (hy : ∀ t, HasDerivAt y (v t (y t)) t) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ dist (x a) (y a) * Real.exp (K * (t - a)) :=
  dist_le_of_trajectories_ODE hv (fun t _ => (hx t).continuousAt.continuousWithinAt)
    (fun t _ => (hx t).hasDerivWithinAt) (fun t _ => (hy t).continuousAt.continuousWithinAt)
    (fun t _ => (hy t).hasDerivWithinAt) le_rfl

/-- **The variational equation** for a `C²` flow `Φ(t, x)` of `ẋ = f(x)`. -/
theorem variational (Φ : ℝ × E → E) (f : E → E) (hΦ : ContDiff ℝ 2 Φ)
    (hf : Differentiable ℝ f)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ (s, x)) (f (Φ (t, x))) t) (t : ℝ) (x w : E) :
    HasDerivAt (fun s => fderiv ℝ Φ (s, x) (0, w))
      (fderiv ℝ f (Φ (t, x)) (fderiv ℝ Φ (t, x) (0, w))) t := by
  set D := fderiv ℝ Φ
  have hD1 : ContDiff ℝ 1 D := hΦ.fderiv_right (by norm_num)
  have hDd : Differentiable ℝ D := hD1.differentiable le_rfl
  have hΦd : ∀ p, HasFDerivAt Φ (D p) p := fun p =>
    ((hΦ.differentiable (by norm_num)) p).hasFDerivAt
  have hD2 : ∀ p, HasFDerivAt D (fderiv ℝ D p) p := fun p => (hDd p).hasFDerivAt
  -- the curve `s ↦ (s, x)`
  have hc : ∀ s, HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) ((1 : ℝ), (0 : E)) s := fun s =>
    (hasDerivAt_id s).prod (hasDerivAt_const s x)
  -- (a) time derivative of `D (s,x) (0,w)`
  have ha : HasDerivAt (fun s => D (s, x) (0, w)) (fderiv ℝ D (t, x) (1, 0) (0, w)) t := by
    have := ((hD2 (t, x)).comp_hasDerivAt t (hc t))
    simpa using this.clm_apply (hasDerivAt_const t ((0 : ℝ), w))
  -- (b) symmetry of second derivatives
  have hb : fderiv ℝ D (t, x) (1, 0) (0, w) = fderiv ℝ D (t, x) (0, w) (1, 0) :=
    second_derivative_symmetric hΦd (hD2 (t, x)) _ _
  -- (c) `D p (1,0) = f (Φ p)` everywhere
  have hcfun : (fun p => D p (1, 0)) = fun p => f (Φ p) := by
    funext p
    obtain ⟨s, y⟩ := p
    have h1 := (hΦd (s, y)).comp_hasDerivAt s
      ((hasDerivAt_id s).prod (hasDerivAt_const s y))
    exact h1.unique (hflow s y)
  -- differentiate (c) in the direction `(0, w)`
  have hl : HasFDerivAt (fun p => D p (1, 0)) ((fderiv ℝ D (t, x)).flip (1, 0)) (t, x) := by
    simpa using (hD2 (t, x)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (t, x))
  have hr : HasFDerivAt (fun p => f (Φ p)) ((fderiv ℝ f (Φ (t, x))).comp (D (t, x))) (t, x) :=
    (hf (Φ (t, x))).hasFDerivAt.comp (t, x) (hΦd (t, x))
  rw [hcfun] at hl
  have heq := congrArg (fun L => L ((0 : ℝ), w)) (hl.unique hr)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] at heq
  rw [hb, heq] at ha
  exact ha

end FormalPhys.FlowDependence
