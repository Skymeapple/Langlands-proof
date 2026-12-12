import Mathlib

/-!
# Foundations of quantum mechanics: Bell's theorem (CHSH form)

* **Local hidden variables**: if each run has predetermined outcomes `a, a', b, b' ∈ {±1}`
  and the runs are drawn from any probability distribution `μ` on a finite set of hidden
  states, the CHSH combination `S = E(a,b) + E(a,b') + E(a',b) − E(a',b')` obeys `|S| ≤ 2`.
* **Quantum mechanics**: for the singlet `(|01⟩ − |10⟩)/√2` and spin measurements
  `σ_θ = cos θ σ_z + sin θ σ_x`, the correlation computed from the matrices is
  `⟨σ_α ⊗ σ_β⟩ = −cos(α − β)`; at angles `0, π/2, π/4, −π/4` this gives `|S| = 2√2 > 2`.

So no local hidden-variable theory reproduces quantum mechanics. (What a measurement *is*
remains the open measurement problem — see `FRONTIERS.md`.)
-/

open BigOperators Real Matrix

noncomputable section

namespace FormalPhys.Bell

/-- Local deterministic CHSH bound for a single run. -/
theorem chsh_pointwise (a a' b b' : ℝ) (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> norm_num

/-- **Bell–CHSH inequality** for any local hidden-variable model. -/
theorem chsh_local {Λ : Type*} [Fintype Λ] (μ : Λ → ℝ) (hμ : ∀ l, 0 ≤ μ l) (h1 : ∑ l, μ l = 1)
    (A A' B B' : Λ → ℝ) (hA : ∀ l, A l = 1 ∨ A l = -1) (hA' : ∀ l, A' l = 1 ∨ A' l = -1)
    (hB : ∀ l, B l = 1 ∨ B l = -1) (hB' : ∀ l, B' l = 1 ∨ B' l = -1) :
    |∑ l, μ l * (A l * B l) + ∑ l, μ l * (A l * B' l) + ∑ l, μ l * (A' l * B l)
      - ∑ l, μ l * (A' l * B' l)| ≤ 2 := by
  have e : ∑ l, μ l * (A l * B l) + ∑ l, μ l * (A l * B' l) + ∑ l, μ l * (A' l * B l)
      - ∑ l, μ l * (A' l * B' l) =
      ∑ l, μ l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; funext l; ring
  rw [e]
  calc _ ≤ ∑ l, |μ l * (A l * B l + A l * B' l + A' l * B l - A' l * B' l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, μ l * 2 := by
        apply Finset.sum_le_sum; intro l _
        rw [abs_mul, abs_of_nonneg (hμ l)]
        exact mul_le_mul_of_nonneg_left (chsh_pointwise _ _ _ _ (hA l) (hA' l) (hB l) (hB' l)) (hμ l)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- Spin measurement along angle `θ` in the x–z plane. -/
def σ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, sin θ; sin θ, -cos θ]

/-- The singlet state `(|01⟩ − |10⟩)/√2`. -/
def singlet : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 1 / √2], ![-(1 / √2), 0]] p.1 p.2

/-- Quantum correlation `⟨ψ| σ_α ⊗ σ_β |ψ⟩`. -/
def corr (α β : ℝ) : ℝ :=
  ∑ p, ∑ q, singlet p * (kroneckerMap (· * ·) (σ α) (σ β)) p q * singlet q

/-- **Singlet correlation** `E(α, β) = −cos(α − β)`, computed from the matrices. -/
theorem singlet_correlation (α β : ℝ) : corr α β = -cos (α - β) := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hX : ∀ X : ℝ, (√2)⁻¹ * X * (√2)⁻¹ = X / 2 := fun X => by
    rw [mul_comm, ← mul_assoc, h2]; ring
  simp only [corr, Fintype.sum_prod_type, Fin.sum_univ_two, singlet, kroneckerMap_apply, σ]
  simp
  simp only [hX]
  rw [cos_sub]; ring

/-- **Quantum violation**: the CHSH value reaches `2√2 > 2` (Tsirelson's value). -/
theorem chsh_quantum :
    |corr 0 (π / 4) + corr 0 (-(π / 4)) + corr (π / 2) (π / 4) - corr (π / 2) (-(π / 4))|
      = 2 * √2 := by
  simp only [singlet_correlation]
  have e1 : (0:ℝ) - π / 4 = -(π / 4) := by ring
  have e2 : (0:ℝ) - -(π / 4) = π / 4 := by ring
  have e3 : π / 2 - π / 4 = π / 4 := by ring
  have e4 : π / 2 - -(π / 4) = π - π / 4 := by ring
  rw [e1, e2, e3, e4, cos_neg, cos_pi_sub, cos_pi_div_four]
  have : -(√2 / 2) + -(√2 / 2) + -(√2 / 2) - -(-(√2 / 2)) = -(2 * √2) := by ring
  rw [this, abs_neg, abs_of_pos (by positivity)]

theorem quantum_exceeds_local : (2 : ℝ) < 2 * √2 := by
  have : (1 : ℝ) < √2 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end FormalPhys.Bell
