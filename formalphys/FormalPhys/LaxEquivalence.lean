import Mathlib

/-!
# The Lax equivalence theorem (operator-norm form)

A linear one-step scheme on a Banach space `X` advances the state by a bounded operator `S`.

* **Error identity.** If `u` is the exact solution sampled at the time steps, with local
  defects `dⱼ = u(j+1) − S u(j)`, then
  `u(N) − Sᴺ u(0) = Σ_{j<N} S^{N−1−j} dⱼ` (`error_identity`).
* **Stability + consistency ⇒ convergence.** If `‖Sⁿ‖ ≤ K` for `n ≤ N` (stability), the global
  error is at most `N K δ` (`error_bound`). So when the total truncation error `N δ → 0` along a
  refinement, the scheme converges (`convergence`).
* **Convergence ⇒ stability.** If the scheme converges for every initial datum, the operators
  are uniformly bounded (`stability_of_convergence`), by the uniform boundedness principle
  (Banach–Steinhaus).
-/

namespace FormalPhys.LaxEquivalence

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pow_succ_apply (S : X →L[ℝ] X) (n : ℕ) (x : X) : (S ^ (n + 1)) x = S ((S ^ n) x) := by
  rw [pow_succ', ContinuousLinearMap.mul_apply]

/-- **Error identity (discrete Duhamel formula).** -/
theorem error_identity (S : X →L[ℝ] X) (u : ℕ → X) (N : ℕ) :
    u N - (S ^ N) (u 0) = ∑ j in Finset.range N, (S ^ (N - 1 - j)) (u (j + 1) - S (u j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show N + 1 - 1 - N = 0 by omega, pow_zero,
      ContinuousLinearMap.one_apply]
    have : ∑ j in Finset.range N, (S ^ (N + 1 - 1 - j)) (u (j + 1) - S (u j)) =
        S (u N - (S ^ N) (u 0)) := by
      rw [ih, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < N := Finset.mem_range.mp hj
      rw [show N + 1 - 1 - j = (N - 1 - j) + 1 by omega, pow_succ_apply]
    rw [this, map_sub, ← pow_succ_apply]
    abel

/-- **Stability and consistency bound the global error:** `‖u(N) − Sᴺu(0)‖ ≤ N K δ`. -/
theorem error_bound (S : X →L[ℝ] X) (u : ℕ → X) (N : ℕ) (K δ : ℝ)
    (hS : ∀ n < N, ‖S ^ n‖ ≤ K) (hd : ∀ j < N, ‖u (j + 1) - S (u j)‖ ≤ δ) :
    ‖u N - (S ^ N) (u 0)‖ ≤ N * K * δ := by
  rw [error_identity]
  calc ‖∑ j in Finset.range N, (S ^ (N - 1 - j)) (u (j + 1) - S (u j))‖
      ≤ ∑ j in Finset.range N, ‖(S ^ (N - 1 - j)) (u (j + 1) - S (u j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j in Finset.range N, K * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j < N := Finset.mem_range.mp hj
        calc ‖(S ^ (N - 1 - j)) (u (j + 1) - S (u j))‖
            ≤ ‖S ^ (N - 1 - j)‖ * ‖u (j + 1) - S (u j)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * δ := mul_le_mul (hS (N - 1 - j) (by omega)) (hd j hj') (norm_nonneg _)
              ((norm_nonneg _).trans (hS (N - 1 - j) (by omega)))
    _ = N * K * δ := by simp; ring

/-- **Lax: stability + consistency ⇒ convergence.** Along a refinement `k → ∞` with schemes
`S k`, step counts `N k`, uniformly stable (`‖(S k)ⁿ‖ ≤ K`) and with total truncation error
`N k · δ k → 0`, the computed solution converges to the exact one. -/
theorem convergence (S : ℕ → X →L[ℝ] X) (N : ℕ → ℕ) (u : ℕ → ℕ → X) (K : ℝ) (δ : ℕ → ℝ)
    (hS : ∀ k, ∀ n < N k, ‖S k ^ n‖ ≤ K)
    (hd : ∀ k, ∀ j < N k, ‖u k (j + 1) - S k (u k j)‖ ≤ δ k)
    (hcons : Tendsto (fun k => (N k : ℝ) * δ k) atTop (𝓝 0)) :
    Tendsto (fun k => ‖u k (N k) - (S k ^ N k) (u k 0)‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => K * ((N k : ℝ) * δ k)) atTop (𝓝 0) := by
    simpa using hcons.const_mul K
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
  have := error_bound (S k) (u k) (N k) K (δ k) (hS k) (hd k)
  linarith [show (N k : ℝ) * K * δ k = K * ((N k : ℝ) * δ k) by ring]

/-- **Lax: convergence ⇒ stability.** If the scheme converges for every initial datum, the
operators `(S k)^{N k}` are uniformly bounded (uniform boundedness principle). -/
theorem stability_of_convergence [CompleteSpace X] (T : ℕ → X →L[ℝ] X)
    (hconv : ∀ x, ∃ y, Tendsto (fun k => T k x) atTop (𝓝 y)) :
    ∃ C, ∀ k, ‖T k‖ ≤ C := by
  apply banach_steinhaus
  intro x
  obtain ⟨y, hy⟩ := hconv x
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hy)
  exact ⟨C, fun k => hC _ ⟨k, rfl⟩⟩

end FormalPhys.LaxEquivalence
