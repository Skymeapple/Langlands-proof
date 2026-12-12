import Mathlib

/-!
# Liouville's formula: phase-space volume under a linear flow

For a linear flow `Φ' = A Φ` the Jacobian determinant obeys Liouville's (Jacobi's) formula
`d/dt det Φ = tr A · det Φ`. So a divergence-free (traceless) linear vector field preserves
phase-space volume exactly. The same holds for the Jacobian of a nonlinear flow, whose
variational equation is `Φ' = A(t) Φ` with time-dependent `A(t) = Df(x(t))`. In general `det Φ(t) = e^{t tr A} det Φ(0)`.

The derivative of `det` is computed from its multilinearity in the rows
(`ContinuousMultilinearMap.hasFDerivAt`). The row-replacement lemma `det_updateRow_sum` then
contracts the resulting sum to the trace.
-/

namespace FormalPhys.LiouvilleDet

open Matrix

variable {n : ℕ}

/-- The determinant as a continuous multilinear map of the rows. -/
noncomputable def D (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
  { (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap with
    cont := by
      show Continuous fun M : Fin n → Fin n → ℝ => Matrix.det (M : Matrix (Fin n) (Fin n) ℝ)
      exact continuous_id.matrix_det }

/-- The matrix product `A X`, on the row-vector representation used for the flow. -/
def mulL (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => ∑ k, A i k * X k j

theorem D_apply (M : Fin n → Fin n → ℝ) : D n M = Matrix.det (M : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- **Liouville / Jacobi formula.** Along a solution of `Φ' = A Φ`,
`d/dt det Φ = tr A · det Φ`. -/
theorem hasDerivAt_det (A : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Fin n → Fin n → ℝ) (t : ℝ)
    (hΦ : HasDerivAt Φ (mulL A (Φ t)) t) :
    HasDerivAt (fun s => Matrix.det (Φ s : Matrix (Fin n) (Fin n) ℝ))
      (A.trace * Matrix.det (Φ t : Matrix (Fin n) (Fin n) ℝ)) t := by
  have h := (D n).hasFDerivAt (Φ t) |>.comp_hasDerivAt t hΦ
  convert h using 1
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  simp only [D_apply]
  have key : ∀ i, Matrix.det (Function.update (Φ t) i ((mulL A (Φ t)) i)
      : Matrix (Fin n) (Fin n) ℝ) = A i i * Matrix.det (Φ t : Matrix (Fin n) (Fin n) ℝ) := by
    intro i
    have hrow : (mulL A (Φ t)) i = ∑ k, A i k • (Φ t) k := by
      ext j; simp [mulL, Finset.sum_apply]
    rw [hrow]
    exact det_updateRow_sum (Φ t : Matrix (Fin n) (Fin n) ℝ) i (A i)
  simp only [key, ← Finset.sum_mul, Matrix.trace, Matrix.diag]

/-- **Liouville's theorem:** if the Jacobian `Φ` of a flow solves its variational equation
`Φ' = A(t) Φ` with a divergence-free (traceless) `A(t)` for every `t`, then `det Φ` is constant,
so phase-space volume is preserved. For a nonlinear flow `ẋ = f(x)`, `A(t) = Df(x(t))`; for a
Hamiltonian flow, `tr Df = 0` is `LiouvilleFlow.hamiltonian_divergence_free`. -/
theorem volume_preserved (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ t, (A t).trace = 0)
    (Φ : ℝ → Fin n → Fin n → ℝ)
    (hΦ : ∀ t, HasDerivAt Φ (mulL (A t) (Φ t)) t) (t : ℝ) :
    Matrix.det (Φ t : Matrix (Fin n) (Fin n) ℝ) = Matrix.det (Φ 0 : Matrix (Fin n) (Fin n) ℝ) := by
  have hd : ∀ s, HasDerivAt (fun s => Matrix.det (Φ s : Matrix (Fin n) (Fin n) ℝ)) 0 s := by
    intro s; simpa [hA s] using hasDerivAt_det (A s) Φ s (hΦ s)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Exponential growth of phase-space volume:** `det Φ(t) = e^{t·tr A} det Φ(0)`
(compression for dissipative flows with `tr A < 0`). -/
theorem det_eq_exp (A : Matrix (Fin n) (Fin n) ℝ) (Φ : ℝ → Fin n → Fin n → ℝ)
    (hΦ : ∀ t, HasDerivAt Φ (mulL A (Φ t)) t) (t : ℝ) :
    Matrix.det (Φ t : Matrix (Fin n) (Fin n) ℝ) =
      Real.exp (t * A.trace) * Matrix.det (Φ 0 : Matrix (Fin n) (Fin n) ℝ) := by
  set f := fun s => Matrix.det (Φ s : Matrix (Fin n) (Fin n) ℝ)
  have hg : ∀ s, HasDerivAt (fun s => Real.exp (-(s * A.trace)) * f s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (-(s * A.trace)))
        (Real.exp (-(s * A.trace)) * (-(1 * A.trace))) s :=
      ((hasDerivAt_id s).mul_const A.trace).neg.exp
    convert h1.mul (hasDerivAt_det A Φ s (hΦ s)) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at hc
  show f t = _
  have : f t = Real.exp (t * A.trace) * (Real.exp (-(t * A.trace)) * f t) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [this, hc]

end FormalPhys.LiouvilleDet
