import Mathlib

/-!
# The Cayley transform of a self-adjoint operator

Von Neumann's route to the spectral theorem for unbounded self-adjoint operators goes
through the Cayley transform `U = (A − i)(A + i)⁻¹`, which turns a self-adjoint `A` into a
unitary `U` with `1 − U` injective, and back by `A = i(1 + U)(1 − U)⁻¹`. The spectral theorem
for `A` is then read off from that of the unitary `U`. This module proves that algebra
for Hermitian matrices, where every operator is bounded and the identities are exact:

* `quad_real`: `⟨v, A v⟩` is real for Hermitian `A`;
* `isUnit_add_I`, `isUnit_sub_I`: `A ± i` is invertible (`‖(A ± i)v‖² = ‖Av‖² + ‖v‖²`
  in spirit: `(A ± i) v = 0` forces `‖v‖² = 0`);
* `cayley_mul`: `U (A + i) = A − i`;
* `cayley_unitary`: **`U* U = 1`**;
* `one_sub_cayley`: `1 − U = 2i (A + i)⁻¹`, so `1 − U` is invertible (`isUnit_one_sub`);
* `inverse_cayley`: **`A = i(1 + U)(1 − U)⁻¹`**: the transform is invertible, and a
  self-adjoint operator is determined by its Cayley transform.
-/

open Matrix Complex
open scoped ComplexOrder

namespace FormalPhys.Cayley

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem quad_real {A : Matrix n n ℂ} (hA : Aᴴ = A) (v : n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h : (starRingEnd ℂ) (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, mulVec, map_sum, _root_.map_mul, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    have hij : (starRingEnd ℂ) (A j i) = A i j := by
      conv_rhs => rw [← hA]
      rw [conjTranspose_apply]; rfl
    rw [hij]; ring
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

omit [DecidableEq n] in
lemma dot_self_im (v : n → ℂ) : (star v ⬝ᵥ v).im = 0 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.im_sum]
  apply Finset.sum_eq_zero; intro i _
  simp [Complex.mul_im]; ring

lemma isUnit_add_smul {A : Matrix n n ℂ} (hA : Aᴴ = A) {c : ℂ} (hc : c.im ≠ 0) :
    IsUnit (A + c • (1 : Matrix n n ℂ)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hAv⟩ := (exists_mulVec_eq_zero_iff (M := A + c • 1)).2 hdet
  have h0 : star v ⬝ᵥ ((A + c • 1) *ᵥ v) = 0 := by rw [hAv, dotProduct_zero]
  rw [add_mulVec, smul_mulVec_assoc, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at h0
  have him := congrArg Complex.im h0
  rw [Complex.add_im, Complex.mul_im, quad_real hA, dot_self_im, mul_zero] at him
  simp only [zero_add, Complex.zero_im] at him
  have hre : (star v ⬝ᵥ v).re = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · exact absurd h hc
    · exact h
  have hs : star v ⬝ᵥ v = 0 := Complex.ext hre (dot_self_im v)
  exact hv (dotProduct_star_self_eq_zero.1 hs)

theorem isUnit_add_I {A : Matrix n n ℂ} (hA : Aᴴ = A) : IsUnit (A + I • (1 : Matrix n n ℂ)) :=
  isUnit_add_smul hA (by simp)

theorem isUnit_sub_I {A : Matrix n n ℂ} (hA : Aᴴ = A) : IsUnit (A - I • (1 : Matrix n n ℂ)) := by
  rw [sub_eq_add_neg, ← neg_smul]; exact isUnit_add_smul hA (by simp)

/-- The Cayley transform. -/
noncomputable def cayley (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (A - I • (1 : Matrix n n ℂ)) * (A + I • (1 : Matrix n n ℂ))⁻¹

theorem cayley_mul {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    cayley A * (A + I • (1 : Matrix n n ℂ)) = A - I • 1 := by
  rw [cayley, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_add_I hA).map detMonoidHom),
    Matrix.mul_one]

omit [Fintype n] in
lemma conj_add_I {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    (A + I • (1 : Matrix n n ℂ))ᴴ = A - I • 1 := by
  rw [conjTranspose_add, hA, conjTranspose_smul, conjTranspose_one, star_def, conj_I,
    neg_smul, ← sub_eq_add_neg]

/-- **The Cayley transform is unitary.** -/
theorem cayley_unitary {A : Matrix n n ℂ} (hA : Aᴴ = A) : (cayley A)ᴴ * cayley A = 1 := by
  set P := A + I • (1 : Matrix n n ℂ)
  set Q := A - I • (1 : Matrix n n ℂ)
  have hPQ : Q * P = P * Q := by
    simp only [P, Q, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; module
  have hU := cayley_mul hA
  -- `Pᴴ (U*U) P = (UP)ᴴ (UP) = Qᴴ Q = P Q = Q P = Pᴴ P`
  have key : Pᴴ * ((cayley A)ᴴ * cayley A) * P = Pᴴ * 1 * P := by
    calc Pᴴ * ((cayley A)ᴴ * cayley A) * P = (cayley A * P)ᴴ * (cayley A * P) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Qᴴ * Q := by rw [hU]
      _ = Pᴴ * 1 * P := by
          rw [Matrix.mul_one, conj_add_I hA]
          have : Qᴴ = P := by
            rw [← conjTranspose_conjTranspose P, conj_add_I hA]
          rw [this, hPQ]
  have hPu := isUnit_add_I hA
  have hPh : IsUnit Pᴴ := by rw [conj_add_I hA]; exact isUnit_sub_I hA
  have := (hPh.mul_left_cancel (by simpa only [Matrix.mul_assoc] using key))
  exact hPu.mul_left_injective (by simpa only [Matrix.mul_assoc] using this)

/-- `1 − U = 2i (A + i)⁻¹`. -/
theorem one_sub_cayley {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    1 - cayley A = (2 * I) • (A + I • (1 : Matrix n n ℂ))⁻¹ := by
  have hP := (isUnit_add_I hA).map detMonoidHom
  have e : ((A + I • (1 : Matrix n n ℂ)) - (A - I • 1)) * (A + I • 1)⁻¹ = 1 - cayley A := by
    rw [Matrix.sub_mul, mul_nonsing_inv _ hP, cayley]
  rw [← e, show A + I • (1 : Matrix n n ℂ) - (A - I • 1) = (2 * I) • 1 by module,
    Matrix.smul_mul, Matrix.one_mul]

theorem isUnit_one_sub {A : Matrix n n ℂ} (hA : Aᴴ = A) : IsUnit (1 - cayley A) := by
  have hP := (isUnit_add_I hA).map detMonoidHom
  have h2 : (2 * I : ℂ) ≠ 0 := by simp [Complex.ext_iff]
  rw [one_sub_cayley hA, isUnit_iff_isUnit_det]
  apply Matrix.isUnit_det_of_right_inverse (B := (2 * I)⁻¹ • (A + I • (1 : Matrix n n ℂ)))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hP,
    mul_inv_cancel₀ h2, one_smul]

/-- `1 + U = 2A (A + i)⁻¹`. -/
theorem one_add_cayley {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    1 + cayley A = (2 : ℂ) • (A * (A + I • (1 : Matrix n n ℂ))⁻¹) := by
  have hP := (isUnit_add_I hA).map detMonoidHom
  have e : ((A + I • (1 : Matrix n n ℂ)) + (A - I • 1)) * (A + I • 1)⁻¹ = 1 + cayley A := by
    rw [Matrix.add_mul, mul_nonsing_inv _ hP, cayley]
  rw [← e, show A + I • (1 : Matrix n n ℂ) + (A - I • 1) = (2 : ℂ) • A by module,
    Matrix.smul_mul]

/-- **The inverse Cayley transform** `A = i(1 + U)(1 − U)⁻¹`. -/
theorem inverse_cayley {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    A = I • ((1 + cayley A) * (1 - cayley A)⁻¹) := by
  have hu := (isUnit_one_sub hA).map detMonoidHom
  have e : 1 + cayley A = (-I • A) * (1 - cayley A) := by
    rw [one_add_cayley hA, one_sub_cayley hA, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show (2 * I) * -I = (2 : ℂ) by ring_nf; rw [I_sq]; ring]
  rw [e, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, smul_smul,
    show I * -I = (1 : ℂ) by ring_nf; rw [I_sq]; ring, one_smul]

end FormalPhys.Cayley
