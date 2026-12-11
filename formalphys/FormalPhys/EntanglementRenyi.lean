import Mathlib

/-!
# Entanglement of pure bipartite states: Rényi entropies

A pure state of `ℂᵐ ⊗ ℂⁿ` is a coefficient matrix `Ψ` (`m × n`). Its reduced density matrices
are `ρ_A = ΨΨ†` and (up to transposition, which does not change traces) `ρ_B = Ψ†Ψ`.

* `moments_equal`: `Tr ρ_Aᵏ = Tr ρ_Bᵏ` for every `k ≥ 1`, by cyclicity of the trace,
  for **any** `m, n`;
* `renyi_equal`: hence every integer Rényi entropy `S_k = log(Tr ρᵏ)/(1 − k)` (`k ≥ 2`) is the
  same for the two halves: entanglement is a property of the pair;
* `purity_hermitian`: for Hermitian `ρ`, `Tr ρ² = Σ |ρᵢⱼ|²`;
* `purity_lower_bound`: `Tr ρ² ≥ (Tr ρ)²/m`, so for a normalized state `S₂ ≤ log m`
  (`renyi2_le_log`): at most `log m` of entanglement in an `m`-dimensional subsystem.

The von Neumann entropy (the `k → 1` limit) and strong subadditivity for non-commuting
states are not formalized here.
-/

open Matrix BigOperators

namespace FormalPhys.EntanglementRenyi

variable {m n : ℕ}

/-- **Equal moments:** `Tr (ΨΨ†)ᵏ = Tr (Ψ†Ψ)ᵏ` for `k ≥ 1`. -/
theorem moments_equal (Ψ : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    trace ((Ψ * Ψᴴ) ^ (k + 1)) = trace ((Ψᴴ * Ψ) ^ (k + 1)) := by
  have key : ∀ k : ℕ, (Ψ * Ψᴴ) ^ (k + 1) = Ψ * (Ψᴴ * Ψ) ^ k * Ψᴴ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- The integer Rényi entropy `S_k(ρ) = log(Tr ρᵏ)/(1 − k)`. -/
noncomputable def renyi (k : ℕ) (t : ℝ) : ℝ := Real.log t / (1 - k)

/-- **Rényi entanglement entropies of the two halves agree.** -/
theorem renyi_equal (Ψ : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    renyi (k + 1) (trace ((Ψ * Ψᴴ) ^ (k + 1))).re =
      renyi (k + 1) (trace ((Ψᴴ * Ψ) ^ (k + 1))).re := by
  rw [moments_equal]

/-- For Hermitian `ρ`, `Tr ρ² = Σᵢⱼ |ρᵢⱼ|²`. -/
theorem purity_hermitian (ρ : Matrix (Fin m) (Fin m) ℂ) (hρ : ρ.IsHermitian) :
    (trace (ρ * ρ)).re = ∑ i, ∑ j, Complex.normSq (ρ i j) := by
  simp only [trace, diag, mul_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  have h : ρ j i = star (ρ i j) := by
    have := congrFun (congrFun hρ.eq j) i
    simpa [conjTranspose_apply] using this.symm
  rw [h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- **Purity lower bound** `Tr ρ² ≥ (Tr ρ)²/m` for Hermitian `ρ`. -/
theorem purity_lower_bound (ρ : Matrix (Fin m) (Fin m) ℂ) (hρ : ρ.IsHermitian) :
    (trace ρ).re ^ 2 ≤ m * (trace (ρ * ρ)).re := by
  rw [purity_hermitian ρ hρ]
  have hdiag : ∀ i, Complex.normSq (ρ i i) = (ρ i i).re ^ 2 := by
    intro i
    have : (ρ i i).im = 0 := by
      have := congrFun (congrFun hρ.eq i) i
      simp only [conjTranspose_apply] at this
      have h2 := congrArg Complex.im this
      simp at h2; linarith
    rw [Complex.normSq_apply, this]; ring
  have h1 : (trace ρ).re = ∑ i, (ρ i i).re := by simp [trace, Complex.re_sum]
  have h2 : ∑ i, (ρ i i).re ^ 2 ≤ ∑ i, ∑ j, Complex.normSq (ρ i j) := by
    apply Finset.sum_le_sum; intro i _
    rw [← hdiag]
    exact Finset.single_le_sum (f := fun j => Complex.normSq (ρ i j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have h3 : (∑ i, (ρ i i).re) ^ 2 ≤ m * ∑ i, (ρ i i).re ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin m => (ρ i i).re)
    simpa using this
  rw [h1]
  calc (∑ i, (ρ i i).re) ^ 2 ≤ m * ∑ i, (ρ i i).re ^ 2 := h3
    _ ≤ m * ∑ i, ∑ j, Complex.normSq (ρ i j) := by
      apply mul_le_mul_of_nonneg_left h2; positivity

/-- **Maximal entanglement bound:** for a normalized Hermitian `ρ` (`Tr ρ = 1`) on `ℂᵐ`
with positive purity, `S₂ = −log Tr ρ² ≤ log m`. -/
theorem renyi2_le_log (ρ : Matrix (Fin m) (Fin m) ℂ) (hρ : ρ.IsHermitian) (hm : 0 < m)
    (htr : (trace ρ).re = 1) :
    -Real.log (trace (ρ * ρ)).re ≤ Real.log m := by
  have h := purity_lower_bound ρ hρ
  rw [htr, one_pow] at h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (trace (ρ * ρ)).re := by
    by_contra hc; push_neg at hc; nlinarith
  rw [neg_le_iff_add_nonneg', ← Real.log_mul hp.ne' hmpos.ne']
  exact Real.log_nonneg (by linarith)

end FormalPhys.EntanglementRenyi
