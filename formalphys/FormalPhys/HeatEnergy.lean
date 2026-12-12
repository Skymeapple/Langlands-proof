import Mathlib

/-!
# Energy method for the discrete heat equation

On a periodic lattice `ZMod L`, the discrete Laplacian `Δu_i = u_{i+1} − 2u_i + u_{i−1}`
satisfies the summation-by-parts identity

  `Σ u_i Δu_i = −Σ (u_{i+1} − u_i)²`,

so `Δ` is negative semidefinite. Consequently the explicit scheme `u ↦ u + rΔu` is
`ℓ²`-**energy-stable** exactly in the CFL range `0 ≤ r ≤ 1/2`: `Σ u'² ≤ Σ u²`
(complementing the max-principle stability already in `Heat`).
-/

open BigOperators

namespace FormalPhys.HeatEnergy

variable {L : ℕ} [NeZero L]

def lap (u : ZMod L → ℝ) (i : ZMod L) : ℝ := u (i + 1) - 2 * u i + u (i - 1)

def grad (u : ZMod L → ℝ) (i : ZMod L) : ℝ := u (i + 1) - u i

theorem shift_sum (f : ZMod L → ℝ) (c : ZMod L) : ∑ i, f (i + c) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight c) f

/-- **Summation by parts**: `Σ u Δu = −Σ (∇u)²`. -/
theorem sum_by_parts (u : ZMod L → ℝ) : ∑ i, u i * lap u i = -∑ i, grad u i ^ 2 := by
  have h1 : ∑ i, u i * u (i - 1) = ∑ i, u (i + 1) * u i := by
    rw [← shift_sum (fun i => u i * u (i - 1)) 1]; simp
  have h2 : ∑ i, u (i + 1) ^ 2 = ∑ i, u i ^ 2 := shift_sum (fun i => u i ^ 2) 1
  have e1 : ∑ i, u i * lap u i =
      ∑ i, u (i + 1) * u i - 2 * ∑ i, u i ^ 2 + ∑ i, u i * u (i - 1) := by
    simp only [lap, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; funext i; ring
  have e2 : ∑ i, grad u i ^ 2 = ∑ i, u (i + 1) ^ 2 - 2 * ∑ i, u (i + 1) * u i + ∑ i, u i ^ 2 := by
    simp only [grad, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; funext i; ring
  rw [e1, e2, h1, h2]; ring

/-- The Laplacian is controlled by the gradient: `Σ (Δu)² ≤ 4 Σ (∇u)²`. -/
theorem lap_sq_le (u : ZMod L → ℝ) : ∑ i, lap u i ^ 2 ≤ 4 * ∑ i, grad u i ^ 2 := by
  have hl : ∀ i, lap u i = grad u i - grad u (i - 1) := by
    intro i; simp [lap, grad]; ring
  have hs : ∑ i, grad u (i - 1) ^ 2 = ∑ i, grad u i ^ 2 := by
    rw [← shift_sum (fun i => grad u (i - 1) ^ 2) 1]; simp
  calc ∑ i, lap u i ^ 2 ≤ ∑ i, (2 * grad u i ^ 2 + 2 * grad u (i - 1) ^ 2) := by
        apply Finset.sum_le_sum; intro i _; rw [hl]
        nlinarith [sq_nonneg (grad u i + grad u (i - 1))]
    _ = 4 * ∑ i, grad u i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]; ring

/-- **Energy stability**: for `0 ≤ r ≤ 1/2`, one explicit step does not increase `Σ u²`. -/
theorem energy_decay (u : ZMod L → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑ i, (u i + r * lap u i) ^ 2 ≤ ∑ i, u i ^ 2 := by
  have expand : ∑ i, (u i + r * lap u i) ^ 2 =
      ∑ i, u i ^ 2 + 2 * r * ∑ i, u i * lap u i + r ^ 2 * ∑ i, lap u i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; funext i; ring
  rw [expand, sum_by_parts]
  have hL := lap_sq_le u
  have hD : 0 ≤ ∑ i, grad u i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg r), mul_nonneg hr0 hD,
    mul_nonneg (mul_nonneg hr0 hD) (by linarith : (0:ℝ) ≤ 1 - 2 * r)]

end FormalPhys.HeatEnergy
