import Mathlib

/-!
# `Cᵏ` smooth dependence on initial data for scalar autonomous flows

Let `f : ℝ → ℝ` be `Cᵏ` and nowhere zero, and let `φ t x` be the flow of `ẋ = f(x)`
(`∂ₜφ = f(φ)`, `φ 0 x = x`), differentiable in the initial point (first-order smooth
dependence, `SmoothDependenceND.flow_differentiable`).

* `G_identity`: with `G = ∫₀ 1/f` (time along the orbit), `G(φ t x) = G(x) + t`;
* `deriv_flow`: **the variational derivative in closed form**,
  `∂ₓφ(t, x) = f(φ(t, x)) / f(x)`;
* `flow_contDiff`: **`φ t` is `C^{k+1}` in the initial point for every `k`-times
  continuously differentiable field** — by bootstrapping: `∂ₓφ = (f ∘ φ)/f` is `Cⁿ`
  whenever `φ` is, so `φ` is `C^{n+1}`.
* `flow_smooth`: in particular a `C^∞` field has a `C^∞` flow.
-/

open intervalIntegral

namespace FormalPhys.SmoothFlow1D

variable {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

/-- The time-along-the-orbit function `G(y) = ∫₀^y ds / f(s)`. -/
noncomputable def G (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, 1 / f s

lemma hasDerivAt_G (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) (y : ℝ) :
    HasDerivAt (G f) (1 / f y) y := by
  have hc : Continuous fun s => 1 / f s := continuous_const.div hf hf0
  exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt

/-- `G` advances by exactly the elapsed time along every orbit. -/
theorem G_identity (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
    (hflow : ∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) (h0 : ∀ x, φ 0 x = x)
    (t x : ℝ) : G f (φ t x) = G f x + t := by
  have hd : ∀ s, HasDerivAt (fun s => G f (φ s x) - s) 0 s := fun s => by
    have := ((hasDerivAt_G hf hf0 (φ s x)).comp s (hflow s x)).sub (hasDerivAt_id s)
    convert this using 1
    field_simp [hf0 (φ s x)]
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [h0, sub_zero] at this
  linarith

/-- **The variational derivative in closed form.** -/
theorem deriv_flow (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
    (hflow : ∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) (h0 : ∀ x, φ 0 x = x)
    (hdiff : ∀ t, Differentiable ℝ (φ t)) (t x : ℝ) :
    deriv (φ t) x = f (φ t x) / f x := by
  have h1 : HasDerivAt (fun y => G f (φ t y)) (1 / f (φ t x) * deriv (φ t) x) x :=
    (hasDerivAt_G hf hf0 (φ t x)).comp x (hdiff t x).hasDerivAt
  have h2 : HasDerivAt (fun y => G f (φ t y)) (1 / f x) x := by
    have := (hasDerivAt_G hf hf0 x).add_const t
    convert this using 1
    funext y; exact G_identity hf hf0 hflow h0 t y
  have := h1.unique h2
  have hfφ := hf0 (φ t x)
  field_simp at this ⊢
  linarith

/-- **`Cᵏ` smooth dependence**: a `Cᵏ` nowhere-vanishing field has a `C^{k+1}` flow map. -/
theorem flow_contDiff {k : ℕ} (hfk : ContDiff ℝ k f) (hf0 : ∀ x, f x ≠ 0)
    (hflow : ∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) (h0 : ∀ x, φ 0 x = x)
    (hdiff : ∀ t, Differentiable ℝ (φ t)) (t : ℝ) : ContDiff ℝ (k + 1 : ℕ) (φ t) := by
  have hf : Continuous f := hfk.continuous
  have hderiv : deriv (φ t) = fun x => f (φ t x) / f x :=
    funext (deriv_flow hf hf0 hflow h0 hdiff t)
  have key : ∀ n : ℕ, n ≤ k + 1 → ContDiff ℝ n (φ t) := by
    intro n
    induction n with
    | zero => intro _; exact contDiff_zero.2 (hdiff t).continuous
    | succ n ih =>
      intro hn
      have hφn := ih (by omega)
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff t, ?_⟩
      rw [hderiv]
      have hfn : ContDiff ℝ n f := hfk.of_le (by exact_mod_cast (by omega : n ≤ k))
      exact (hfn.comp hφn).div hfn hf0
  exact key (k + 1) le_rfl

/-- A smooth field has a smooth flow. -/
theorem flow_smooth (hf : ContDiff ℝ ⊤ f) (hf0 : ∀ x, f x ≠ 0)
    (hflow : ∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) (h0 : ∀ x, φ 0 x = x)
    (hdiff : ∀ t, Differentiable ℝ (φ t)) (t : ℝ) : ContDiff ℝ ⊤ (φ t) :=
  contDiff_top.2 fun n => (flow_contDiff (hf.of_le le_top) hf0 hflow h0 hdiff t).of_le
    (by exact_mod_cast Nat.le_succ n)

end FormalPhys.SmoothFlow1D
