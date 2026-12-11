import Mathlib

/-!
# Linear systems: unique solutions and a `C^∞` flow

For a bounded linear vector field `x' = A x` on a Banach space `E`
(`A : E →L[ℝ] E`; finite systems of ODEs are the case `E = ℝⁿ`):

* `flow_solves`: `φ(t) = exp(tA) x₀` solves it with `φ(0) = x₀`;
* `unique`: **every solution is `exp(tA) x₀`**: `exp(−tA) x(t)` has zero derivative;
* `flow_contDiff`: **the flow `x₀ ↦ exp(tA) x₀` is `Cᵏ` for every `k` (indeed `C^∞`)** in the
  initial data, with derivative the variational solution `exp(tA)` (`flow_fderiv`);
* `flow_group`: `exp((s + t)A) = exp(sA) exp(tA)`.
-/

open NormedSpace

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace FormalPhys.LinearFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The flow of `x' = A x`. -/
noncomputable def flow (A : E →L[ℝ] E) (t : ℝ) (x₀ : E) : E := exp ℝ (t • A) x₀

omit [CompleteSpace E] in
theorem flow_zero (A : E →L[ℝ] E) (x₀ : E) : flow A 0 x₀ = x₀ := by simp [flow]

theorem flow_solves (A : E →L[ℝ] E) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s => flow A s x₀) (A (flow A t x₀)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t x₀)
  simpa [flow] using h

theorem flow_group (A : E →L[ℝ] E) (s t : ℝ) :
    exp ℝ ((s + t) • A) = exp ℝ (s • A) * exp ℝ (t • A) := by
  rw [add_smul, exp_add_of_commute ((Commute.refl A).smul_left s |>.smul_right t)]

/-- **Uniqueness**: every solution of `x' = A x` is the flow of its initial value. -/
theorem unique (A : E →L[ℝ] E) {x : ℝ → E} (hx : ∀ t, HasDerivAt x (A (x t)) t) (t : ℝ) :
    x t = flow A t (x 0) := by
  set g : ℝ → E := fun s => exp ℝ (s • -A) (x s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s).clm_apply (hx s)
    convert h using 1
    simp [ContinuousLinearMap.mul_apply]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have h0 : g 0 = x 0 := by simp [g]
  have hinv : exp ℝ (t • A) * exp ℝ (t • -A) = 1 := by
    have hc : Commute (t • A) (t • -A) := ((Commute.refl A).neg_right.smul_left t).smul_right t
    rw [← exp_add_of_commute hc, ← smul_add, add_neg_cancel, smul_zero, exp_zero]
  calc x t = (exp ℝ (t • A) * exp ℝ (t • -A)) (x t) := by rw [hinv]; rfl
    _ = exp ℝ (t • A) (g t) := rfl
    _ = flow A t (x 0) := by rw [hconst, h0]; rfl

omit [CompleteSpace E] in
/-- **The flow is `C^∞` in the initial data.** -/
theorem flow_contDiff (A : E →L[ℝ] E) (t : ℝ) {n : ℕ∞} : ContDiff ℝ n (flow A t) :=
  (exp ℝ (t • A)).contDiff

omit [CompleteSpace E] in
/-- Its derivative is the variational solution `exp(tA)`. -/
theorem flow_fderiv (A : E →L[ℝ] E) (t : ℝ) (x₀ : E) :
    HasFDerivAt (flow A t) (exp ℝ (t • A)) x₀ :=
  (exp ℝ (t • A)).hasFDerivAt

end FormalPhys.LinearFlow
