import Mathlib

/-!
# Von Neumann entanglement entropy of pure bipartite states

A pure state of `ℂ^m ⊗ ℂ^n` is a coefficient matrix `M : m × n`. Its reduced density
matrices are `ρ_A = M Mᴴ` (`m × m`) and `ρ_B = Mᴴ M` (`n × n`, up to transposition).
The von Neumann entropy `S(ρ) = −Σ λ log λ` is taken over the roots of the characteristic
polynomial, which are the eigenvalues of `ρ` with multiplicity (they are real and
nonnegative for a density matrix; `η(λ) = −Re λ · log Re λ` and `η(0) = 0`).

* `eval_charpoly`: `charpoly M (t) = det(t − M)`.
* `charpoly_mul_comm'`: `X^n · χ_{AB} = X^m · χ_{BA}` for `A : m × n`, `B : n × m`
  (from the Weinstein–Aronszajn identity `det(1 + AB) = det(1 + BA)`).
* `roots_mul_comm`: so `AB` and `BA` have the same nonzero eigenvalues with multiplicity.
* `entropy_mul_comm`: `S(AB) = S(BA)`.
* `entanglement_symmetric`: **`S(ρ_A) = S(ρ_B)` for every pure bipartite state**, in any
  dimensions, the basis of the entanglement entropy as a property of the state.
-/

noncomputable section

open Matrix Polynomial

namespace FormalPhys.VonNeumannEntropy

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem eval_charpoly (M : Matrix m m ℂ) (t : ℂ) :
    (charpoly M).eval t = det (scalar m t - M) := by
  rw [charpoly, eval_det, matPolyEquiv_charmatrix]
  simp

omit [DecidableEq n] in
lemma det_sub_scalar (A : Matrix m n ℂ) (B : Matrix n m ℂ) {t : ℂ} (ht : t ≠ 0) :
    det (scalar m t - A * B) = t ^ Fintype.card m * det (1 + (-t⁻¹ • A) * B) := by
  have : scalar m t - A * B = t • (1 + (-t⁻¹ • A) * B) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_neg, mul_inv_cancel₀ ht, neg_smul, one_smul,
      ← sub_eq_add_neg, scalar_apply, smul_one_eq_diagonal]
  rw [this, det_smul]

/-- `X^n χ_{AB} = X^m χ_{BA}`. -/
theorem charpoly_mul_comm' (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    (X : ℂ[X]) ^ Fintype.card n * charpoly (A * B) =
      X ^ Fintype.card m * charpoly (B * A) := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := {t : ℂ | t ≠ 0})
  · intro t ht
    simp only [Set.mem_setOf_eq, eval_mul, eval_pow, eval_X, eval_charpoly]
    rw [det_sub_scalar A B ht, det_sub_scalar B A ht, det_one_add_mul_comm,
      show B * (-t⁻¹ • A) = (-t⁻¹ • B) * A by rw [Matrix.mul_smul, Matrix.smul_mul]]
    ring
  · have : {t : ℂ | t ≠ 0} = ({0} : Set ℂ)ᶜ := by ext; simp
    rw [this]
    exact (Set.finite_singleton (0 : ℂ)).infinite_compl

/-- The roots of `X^k p` are `k` zeros together with the roots of `p`. -/
lemma roots_X_pow_mul (k : ℕ) (M : Matrix m m ℂ) :
    ((X : ℂ[X]) ^ k * charpoly M).roots = k • ({0} : Multiset ℂ) + (charpoly M).roots := by
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic M).ne_zero), roots_X_pow]

/-- `AB` and `BA` have the same eigenvalues with multiplicity, up to zeros. -/
theorem roots_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    Fintype.card n • ({0} : Multiset ℂ) + (charpoly (A * B)).roots =
      Fintype.card m • ({0} : Multiset ℂ) + (charpoly (B * A)).roots := by
  rw [← roots_X_pow_mul, ← roots_X_pow_mul, charpoly_mul_comm']

/-- The entropy density `η(λ) = −Re λ · log Re λ`, with `η(0) = 0`. -/
def η (z : ℂ) : ℝ := -(z.re * Real.log z.re)

lemma η_zero : η 0 = 0 := by simp [η]

/-- The von Neumann entropy, summed over the eigenvalues with multiplicity. -/
def entropy (ρ : Matrix m m ℂ) : ℝ := ((charpoly ρ).roots.map η).sum

/-- `S(AB) = S(BA)`. -/
theorem entropy_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    entropy (A * B) = entropy (B * A) := by
  have h := congrArg (fun s : Multiset ℂ => (s.map η).sum) (roots_mul_comm A B)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, η_zero, smul_zero, zero_add] at h
  exact h

/-- **Entanglement entropy is symmetric:** for every pure state `M` of `ℂ^m ⊗ ℂ^n`,
`S(M Mᴴ) = S(Mᴴ M)`. -/
theorem entanglement_symmetric (M : Matrix m n ℂ) :
    entropy (M * Mᴴ) = entropy (Mᴴ * M) :=
  entropy_mul_comm M Mᴴ

lemma charpoly_unit (N : Matrix Unit Unit ℂ) : charpoly N = X - C (N () ()) := by
  rw [charpoly, det_unique, charmatrix_apply_eq]

lemma entropy_unit (N : Matrix Unit Unit ℂ) : entropy N = η (N () ()) := by
  rw [entropy, charpoly_unit, roots_X_sub_C]; simp

omit [DecidableEq n] in
/-- **Product states are unentangled:** for `M = u vᵀ` with `‖u‖² ‖v‖² = 1`,
`S(ρ_A) = 0`. -/
theorem product_state (u : m → ℂ) (v : n → ℂ) (hnorm : (v ⬝ᵥ star v) * (star u ⬝ᵥ u) = 1) :
    entropy (vecMulVec u v * (vecMulVec u v)ᴴ) = 0 := by
  rw [vecMulVec_eq Unit, conjTranspose_mul, conjTranspose_row, conjTranspose_col]
  have e : col Unit u * row Unit v * (col Unit (star v) * row Unit (star u)) =
      col Unit u * ((row Unit v * col Unit (star v)) * row Unit (star u)) := by
    simp only [Matrix.mul_assoc]
  rw [e, entropy_mul_comm, entropy_unit]
  simp only [Matrix.mul_apply, row_mul_col_apply, Finset.univ_unique, Finset.sum_singleton]
  simp only [row, col, of_apply]
  have : ∑ x : m, (∑ y : n, v y * star v y) * star u x * u x = 1 := by
    rw [← hnorm]; simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [this]; simp [η]

end FormalPhys.VonNeumannEntropy
