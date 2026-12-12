import Mathlib
import FormalPhys.Gibbs

/-!
# Information theory: subadditivity of Shannon entropy

For a joint distribution `p(a, b)` with positive marginals `pA`, `pB`, the mutual
information `I = Σ p log(p/(pA pB))` is nonnegative (Gibbs' inequality), hence
`H(A, B) ≤ H(A) + H(B)`: entropy is subadditive. (The quantum analogue, strong
subadditivity of von Neumann entropy, is listed in `FRONTIERS.md`.)
-/

open BigOperators Real

noncomputable section

namespace FormalPhys.Shannon

variable {α β : Type*} [Fintype α] [Fintype β]

def H {γ : Type*} [Fintype γ] (p : γ → ℝ) : ℝ := -∑ i, p i * log (p i)

def margA (p : α × β → ℝ) (a : α) : ℝ := ∑ b, p (a, b)
def margB (p : α × β → ℝ) (b : β) : ℝ := ∑ a, p (a, b)

/-- **Subadditivity**: `H(A,B) ≤ H(A) + H(B)`. -/
theorem subadditivity (p : α × β → ℝ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hA : ∀ a, 0 < margA p a) (hB : ∀ b, 0 < margB p b) :
    H p ≤ H (margA p) + H (margB p) := by
  have hprod1 : ∑ z : α × β, margA p z.1 * margB p z.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hb : ∑ b, margB p b = 1 := by
      simp only [margB]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hp1
    simp_rw [hb, mul_one]
    simp only [margA]; rw [← Fintype.sum_prod_type]; exact hp1
  have g := FormalPhys.Gibbs.gibbs_inequality p (fun z => margA p z.1 * margB p z.2) hp
    (fun z => mul_pos (hA z.1) (hB z.2)) hp1 hprod1
  simp only [log_mul (hA _).ne' (hB _).ne'] at g
  have eA : ∑ z : α × β, p z * log (margA p z.1) = ∑ a, margA p a * log (margA p a) := by
    rw [Fintype.sum_prod_type]; simp only [margA, Finset.sum_mul]
  have eB : ∑ z : α × β, p z * log (margB p z.2) = ∑ b, margB p b * log (margB p b) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [margB, Finset.sum_mul]
  have expand : ∑ z, p z * (log (p z) - (log (margA p z.1) + log (margB p z.2))) =
      ∑ z, p z * log (p z) - ∑ z : α × β, p z * log (margA p z.1) -
        ∑ z : α × β, p z * log (margB p z.2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1; funext z; ring
  rw [expand, eA, eB] at g
  unfold H
  linarith

end FormalPhys.Shannon
