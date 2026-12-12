import Mathlib

/-!
# Exact solution of the one-dimensional Ising chain

An open chain of `n + 1` spins with coupling `K = βJ` has Boltzmann weight
`∏ᵢ exp(K sᵢ sᵢ₊₁)`. We define the weight recursively (first spin `b`, then the rest),
which is the transfer-matrix construction, and prove by summing out spins one at a time:

* `Z_{n+1} = 2 (2 cosh K)ⁿ` exactly;
* the free energy per spin `log Z / (n+1)` converges to `log(2 cosh K)`, a real-analytic
  function of `K`: the 1-D Ising chain has **no phase transition at any temperature**
  (Ising 1925);
* nearest-neighbour correlation for two spins `⟨s₀ s₁⟩ = tanh K`.
-/

open BigOperators Filter Topology

noncomputable section

namespace FormalPhys.IsingChain

def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Boltzmann weight of a chain whose first spin is `b`, followed by spins `σ`. -/
def w (K : ℝ) : (n : ℕ) → Bool → (Fin n → Bool) → ℝ
  | 0, _, _ => 1
  | n + 1, b, σ => Real.exp (K * spin b * spin (σ 0)) * w K n (σ 0) (Fin.tail σ)

/-- Sum over `n + 1` spins splits into first spin and the rest. -/
theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ σ, F σ = ∑ c, ∑ τ : Fin n → Bool, F (Fin.cons c τ) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- One spin summed out: `Σ_c exp(K s_b s_c) = 2 cosh K` for either `b`. -/
theorem bond_sum (K : ℝ) (b : Bool) :
    ∑ c, Real.exp (K * spin b * spin c) = 2 * Real.cosh K := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  cases b <;> simp [spin] <;> ring

/-- Partition function with the first spin fixed: `(2 cosh K)ⁿ`. -/
theorem Zfix (K : ℝ) (n : ℕ) (b : Bool) : ∑ σ, w K n b σ = (2 * Real.cosh K) ^ n := by
  induction n generalizing b with
  | zero => simp [w]
  | succ n ih =>
    rw [sum_cons]
    simp only [w, Fin.cons_zero, Fin.tail_cons]
    simp_rw [← Finset.mul_sum, ih, ← Finset.sum_mul, bond_sum, pow_succ]
    ring

/-- **Exact partition function** of the open chain of `n + 1` spins. -/
theorem partition_function (K : ℝ) (n : ℕ) :
    ∑ σ : Fin (n + 1) → Bool, w K n (σ 0) (Fin.tail σ) = 2 * (2 * Real.cosh K) ^ n := by
  rw [sum_cons]
  simp only [Fin.cons_zero, Fin.tail_cons, Zfix, Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, nsmul_eq_mul]
  norm_num

/-- **No phase transition**: the free energy per spin converges to the analytic
function `log(2 cosh K)`. -/
theorem free_energy_limit (K : ℝ) :
    Tendsto (fun n : ℕ => Real.log (2 * (2 * Real.cosh K) ^ n) / (n + 1)) atTop
      (𝓝 (Real.log (2 * Real.cosh K))) := by
  have hc : 0 < 2 * Real.cosh K := by positivity
  set L := Real.log (2 * Real.cosh K)
  have key : ∀ n : ℕ, Real.log (2 * (2 * Real.cosh K) ^ n) / (n + 1) =
      L + (Real.log 2 - L) * (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hc.ne'), Real.log_pow]
    field_simp; ring
  simp_rw [key]
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (h0.const_mul (Real.log 2 - L)).const_add L

/-- Two-spin correlation `⟨s₀ s₁⟩ = tanh K`. -/
theorem two_spin_correlation (K : ℝ) :
    (∑ b, ∑ c, spin b * spin c * Real.exp (K * spin b * spin c)) /
      (∑ b, ∑ c, Real.exp (K * spin b * spin c)) = Real.tanh K := by
  simp only [Fintype.sum_bool, spin]
  norm_num
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have : 0 < Real.exp K + Real.exp (-K) := by positivity
  field_simp
  ring

end FormalPhys.IsingChain
