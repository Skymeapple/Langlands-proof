import FormalPhys.Shannon

/-!
# Strong subadditivity of entropy (classical / commuting case)

For a joint distribution `p(a, b, c)` with positive marginals,

  `H(ABC) + H(B) ≤ H(AB) + H(BC)`,

i.e. the conditional mutual information `I(A : C | B)` is non-negative (`strong_subadditivity`).
The proof is Gibbs' inequality applied to the reference distribution
`q(a,b,c) = p(a,b) p(b,c) / p(b)`, which sums to `1` (`q_sum`).

This is exactly quantum strong subadditivity (Lieb–Ruskai) restricted to states that are
diagonal in a product basis, i.e. commuting density matrices. The general non-commuting case
needs Lieb's concavity theorem (`FRONTIERS.md`).
-/

open Real

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalPhys.StrongSubadditivity

open FormalPhys.Shannon

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def pAB (p : α × β × γ → ℝ) (x : α × β) : ℝ := ∑ c, p (x.1, x.2, c)
def pBC (p : α × β × γ → ℝ) (y : β × γ) : ℝ := ∑ a, p (a, y)
def pB (p : α × β × γ → ℝ) (b : β) : ℝ := ∑ a, ∑ c, p (a, b, c)

theorem sum_pAB_eq (p : α × β × γ → ℝ) (b : β) : ∑ a, pAB p (a, b) = pB p b := rfl
theorem sum_pBC_eq (p : α × β × γ → ℝ) (b : β) : ∑ c, pBC p (b, c) = pB p b := by
  simp only [pBC, pB]; rw [Finset.sum_comm]

theorem q_sum (p : α × β × γ → ℝ) (hB : ∀ b, 0 < pB p b) (hp1 : ∑ z, p z = 1) :
    ∑ z : α × β × γ, pAB p (z.1, z.2.1) * pBC p z.2 / pB p z.2.1 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hb : ∀ b, ∑ a, ∑ c, pAB p (a, b) * pBC p (b, c) / pB p b = pB p b := by
    intro b
    have : ∑ a, ∑ c, pAB p (a, b) * pBC p (b, c) / pB p b =
        (∑ a, pAB p (a, b)) * (∑ c, pBC p (b, c)) / pB p b := by
      rw [Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
    rw [this, sum_pAB_eq, sum_pBC_eq]
    field_simp [(hB b).ne']
  simp_rw [hb]
  simp only [pB]
  rw [← hp1, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type]

/-- **Strong subadditivity:** `H(ABC) + H(B) ≤ H(AB) + H(BC)`. -/
theorem strong_subadditivity (p : α × β × γ → ℝ) (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hAB : ∀ x, 0 < pAB p x) (hBC : ∀ y, 0 < pBC p y) (hB : ∀ b, 0 < pB p b) :
    H p + H (pB p) ≤ H (pAB p) + H (pBC p) := by
  have g := FormalPhys.Gibbs.gibbs_inequality p
    (fun z => pAB p (z.1, z.2.1) * pBC p z.2 / pB p z.2.1) hp
    (fun z => div_pos (mul_pos (hAB _) (hBC _)) (hB _)) hp1 (q_sum p hB hp1)
  simp only [log_div (mul_pos (hAB _) (hBC _)).ne' (hB _).ne',
    log_mul (hAB _).ne' (hBC _).ne'] at g
  have eAB : ∑ z : α × β × γ, p z * log (pAB p (z.1, z.2.1)) =
      ∑ x, pAB p x * log (pAB p x) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pAB, Finset.sum_mul]
  have eBC : ∑ z : α × β × γ, p z * log (pBC p z.2) = ∑ y, pBC p y * log (pBC p y) := by
    rw [Fintype.sum_prod_type (f := fun z : α × β × γ => p z * log (pBC p z.2)), Finset.sum_comm]
    simp only [pBC, Finset.sum_mul]
  have eB : ∑ z : α × β × γ, p z * log (pB p z.2.1) = ∑ b, pB p b * log (pB p b) := by
    rw [Fintype.sum_prod_type (f := fun z : α × β × γ => p z * log (pB p z.2.1))]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pB, Finset.sum_mul]
  have expand : ∑ z : α × β × γ, p z * (log (p z) - (log (pAB p (z.1, z.2.1)) + log (pBC p z.2)
      - log (pB p z.2.1))) =
      ∑ z, p z * log (p z) - ∑ z : α × β × γ, p z * log (pAB p (z.1, z.2.1))
        - ∑ z : α × β × γ, p z * log (pBC p z.2) + ∑ z : α × β × γ, p z * log (pB p z.2.1) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; funext z; ring
  rw [expand, eAB, eBC, eB] at g
  unfold H
  linarith

end FormalPhys.StrongSubadditivity
