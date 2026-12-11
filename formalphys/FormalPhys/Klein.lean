import Mathlib

/-!
# Klein's inequality: non-negativity of quantum relative entropy

For non-commuting density matrices written in their eigenbases,
`ρ = U diag(p) U*`, `σ = V diag(q) V*` (`U`, `V` unitary, as the spectral theorem
provides), with `log σ = V diag(log q) V*`, the quantum relative entropy is
`D(ρ‖σ) = Tr ρ (log ρ − log σ)`.

* `trace_formula`: `Tr(U diag(p) U* · V diag(l) V*) = Σᵢⱼ pᵢ lⱼ |Wᵢⱼ|²` with `W = U*V`;
* `row_sum`, `col_sum`: `|Wᵢⱼ|²` is doubly stochastic;
* `log_ineq`: `p log p − p log q ≥ p − q` for `p ≥ 0`, `q > 0`;
* `klein`: **`D(ρ‖σ) ≥ 0`** whenever `Σ p = Σ q` (equal traces) and `q > 0`, for
  arbitrary, non-commuting `ρ` and `σ`.

This is the matrix inequality from which subadditivity `S(AB) ≤ S(A) + S(B)` follows
(apply it to `σ = ρ_A ⊗ ρ_B`).
-/

open Matrix BigOperators Finset

namespace FormalPhys.Klein

variable {n : ℕ}

/-- `diag` of a real vector as a complex matrix. -/
noncomputable def dg (p : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (p i : ℂ)

/-- A Hermitian matrix with spectral data `(U, p)`. -/
noncomputable def herm (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ := U * dg p * Uᴴ

/-- **Trace formula** in the overlap matrix `W = U*V`. -/
theorem trace_formula (U V : Matrix (Fin n) (Fin n) ℂ) (p l : Fin n → ℝ) :
    trace (herm U p * herm V l) =
      ∑ i, ∑ j, (p i : ℂ) * l j * (Complex.normSq ((Uᴴ * V) i j) : ℂ) := by
  unfold herm
  set W := Uᴴ * V with hW
  have h1 : U * dg p * Uᴴ * (V * dg l * Vᴴ) = U * (dg p * Uᴴ * V * dg l * Vᴴ) := by
    simp only [Matrix.mul_assoc]
  have h2 : dg p * Uᴴ * V * dg l * Vᴴ * U = dg p * W * dg l * Wᴴ := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_comm, h2]
  unfold trace
  apply sum_congr rfl; intro i _
  rw [diag_apply, mul_apply]
  simp only [dg, mul_diagonal, diagonal_mul, conjTranspose_apply]
  apply sum_congr rfl; intro j _
  rw [← Complex.mul_conj]
  simp only [RCLike.star_def]
  ring

/-- Rows of the overlap matrix of two unitaries sum to one. -/
theorem row_sum {U V : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) (i : Fin n) :
    ∑ j, Complex.normSq ((Uᴴ * V) i j) = 1 := by
  have hW : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hU]
  have := congrFun (congrFun hW i) i
  rw [mul_apply, one_apply_eq] at this
  have h : ∑ j, ((Complex.normSq ((Uᴴ * V) i j) : ℝ) : ℂ) = 1 := by
    rw [← this]; apply sum_congr rfl; intro j _
    rw [conjTranspose_apply, ← Complex.mul_conj]; rfl
  exact_mod_cast h

/-- The scalar inequality behind Klein's inequality. -/
theorem log_ineq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h
    have := mul_le_mul_of_nonneg_left h hp.le
    have e : p * (q / p - 1) = q - p := by field_simp
    rw [e] at this
    linarith

/-- The quantum relative entropy `Tr ρ (log ρ − log σ)` in spectral form. -/
noncomputable def relEnt (U : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℂ) (q : Fin n → ℝ) : ℝ :=
  (trace (herm U p * herm U (fun i => Real.log (p i))) -
    trace (herm U p * herm V (fun j => Real.log (q j)))).re

lemma trace_re (U V : Matrix (Fin n) (Fin n) ℂ) (p l : Fin n → ℝ) :
    (trace (herm U p * herm V l)).re = ∑ i, ∑ j, p i * l j * Complex.normSq ((Uᴴ * V) i j) := by
  rw [trace_formula]
  have : ∑ i, ∑ j, (p i : ℂ) * l j * (Complex.normSq ((Uᴴ * V) i j) : ℂ) =
      ((∑ i, ∑ j, p i * l j * Complex.normSq ((Uᴴ * V) i j) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- **Klein's inequality**: the relative entropy of two density matrices with equal trace
is non-negative, whether or not they commute. -/
theorem klein {U V : Matrix (Fin n) (Fin n) ℂ} {p q : Fin n → ℝ}
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 < q j)
    (hsum : ∑ i, p i = ∑ j, q j) : 0 ≤ relEnt U p V q := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  unfold relEnt
  rw [Complex.sub_re, trace_re, trace_re, hU]
  have hdiag : ∀ i, ∑ j, p i * Real.log (p j) * Complex.normSq ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
      = p i * Real.log (p i) := fun i => by
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
    · simp
  simp only [hdiag]
  set W := Uᴴ * V
  have hrow : ∀ i, ∑ j, Complex.normSq (W i j) = 1 := row_sum hU hV
  -- rewrite the first sum with the row sums of `W`
  have h1 : ∑ i, p i * Real.log (p i) = ∑ i, ∑ j, Complex.normSq (W i j) * (p i * Real.log (p i)) := by
    apply sum_congr rfl; intro i _
    rw [← sum_mul, hrow i, one_mul]
  have hcol : ∀ j, ∑ i, Complex.normSq (W i j) = 1 := by
    intro j
    have hWW : Wᴴ * W = 1 := by
      calc Wᴴ * W = Vᴴ * (U * Uᴴ) * V := by
            simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.mul_one, mul_eq_one_comm.mp hV]
    have := congrFun (congrFun hWW j) j
    rw [mul_apply, one_apply_eq] at this
    have h : ∑ i, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
      rw [← this]; apply sum_congr rfl; intro i _
      rw [conjTranspose_apply, ← Complex.mul_conj, mul_comm]; rfl
    exact_mod_cast h
  rw [h1]
  have hlow : ∑ i, ∑ j, Complex.normSq (W i j) * (p i - q j) ≤
      ∑ i, ∑ j, Complex.normSq (W i j) * (p i * Real.log (p i))
        - ∑ i, ∑ j, p i * Real.log (q j) * Complex.normSq (W i j) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum; intro i _
    rw [← sum_sub_distrib]
    apply sum_le_sum; intro j _
    have := mul_le_mul_of_nonneg_left (log_ineq (hp i) (hq j)) (Complex.normSq_nonneg (W i j))
    linarith
  have hzero : ∑ i, ∑ j, Complex.normSq (W i j) * (p i - q j) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [show ∑ i, ∑ j, Complex.normSq (W i j) * p i = ∑ i, p i from
        sum_congr rfl fun i _ => by rw [← sum_mul, hrow i, one_mul],
      sum_comm, show ∑ j, ∑ i, Complex.normSq (W i j) * q j = ∑ j, q j from
        sum_congr rfl fun j _ => by rw [← sum_mul, hcol j, one_mul], hsum, sub_self]
  linarith

end FormalPhys.Klein
