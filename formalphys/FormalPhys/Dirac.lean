import Mathlib

/-!
# Relativistic quantum mechanics: the Dirac algebra

Dirac representation of the gamma matrices (`4 × 4`, complex). We verify the
**Clifford algebra** `γ^μ γ^ν + γ^ν γ^μ = 2 η^{μν} 1` for all 16 index pairs, and derive
from it, for any four-momentum `p`, that the Dirac operator squares to the Klein–Gordon
operator: `(p̸)² = (p·p) 1` with `p̸ = Σ η_{μμ} p_μ γ^μ`. Hence every solution of the Dirac
equation `(p̸ − m)ψ = 0` satisfies the mass shell `p·p = m²` (if `ψ ≠ 0`).
-/

open BigOperators Matrix Complex

noncomputable section

namespace FormalPhys.Dirac

def η (μ : Fin 4) : ℂ := if μ = 0 then 1 else -1

def γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

set_option maxHeartbeats 4000000 in
/-- **Clifford algebra** `{γ^μ, γ^ν} = 2 η^{μν}`. -/
theorem clifford (μ ν : Fin 4) :
    γ μ * γ ν + γ ν * γ μ = if μ = ν then (2 * η μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0 := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [γ, η, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.vecHead,
      Matrix.vecTail] <;> ring_nf

/-- Feynman slash `p̸ = Σ_μ η_μμ p_μ γ^μ`. -/
def slash (p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ, (η μ * p μ) • γ μ

/-- Minkowski square. -/
def msq (p : Fin 4 → ℂ) : ℂ := ∑ μ, η μ * p μ * p μ

theorem η_sq (μ : Fin 4) : η μ * η μ = 1 := by unfold η; split_ifs <;> norm_num

/-- From the Clifford algebra alone: `(Σ c_μ γ^μ)² = (Σ η_μμ c_μ²) 1`. -/
theorem sq_sum (c : Fin 4 → ℂ) :
    (∑ μ, c μ • γ μ) * (∑ μ, c μ • γ μ) = (∑ μ, η μ * c μ * c μ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hS : (∑ μ, c μ • γ μ) * (∑ μ, c μ • γ μ) = ∑ μ, ∑ ν, (c μ * c ν) • (γ μ * γ ν) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
  have hswap : ∑ μ, ∑ ν, (c μ * c ν) • (γ μ * γ ν) = ∑ μ, ∑ ν, (c μ * c ν) • (γ ν * γ μ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (c b) (c a)]
  have h2 : (2 : ℂ) • ((∑ μ, c μ • γ μ) * (∑ μ, c μ • γ μ)) =
      ∑ μ, ∑ ν, (c μ * c ν) • (γ μ * γ ν + γ ν * γ μ) := by
    rw [two_smul, hS]; nth_rewrite 2 [hswap]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_add]
  simp_rw [clifford] at h2
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  simp only at h2 ⊢
  rw [h2]
  ext i j
  simp [Fin.sum_univ_four, η, Matrix.one_apply]
  split_ifs <;> ring

/-- **Dirac squares to Klein–Gordon**: `p̸ p̸ = (p·p) 1`. -/
theorem slash_sq (p : Fin 4 → ℂ) : slash p * slash p = msq p • 1 := by
  rw [slash, sq_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  linear_combination (p μ * p μ * η μ) * η_sq μ

/-- **Mass shell**: a nonzero solution of `p̸ ψ = m ψ` forces `p·p = m²`. -/
theorem mass_shell (p : Fin 4 → ℂ) (m : ℂ) (ψ : Fin 4 → ℂ) (hψ : ψ ≠ 0)
    (h : slash p *ᵥ ψ = m • ψ) : msq p = m ^ 2 := by
  have h2 : (slash p * slash p) *ᵥ ψ = (m ^ 2) • ψ := by
    rw [← mulVec_mulVec, h, mulVec_smul, h, smul_smul, sq]
  rw [slash_sq, smul_mulVec_assoc, one_mulVec] at h2
  by_contra hne
  apply hψ
  have : (msq p - m ^ 2) • ψ = 0 := by rw [sub_smul, h2, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

end FormalPhys.Dirac
