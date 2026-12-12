import FormalPhys.WeylSU3

/-!
# The Weyl character formula for every SU(3) irreducible representation

The irreducible representation of SU(3) with Dynkin labels `(p, q)` has highest weight
`λ = (p + q, q, 0)`, so `λ + ρ = (p + q + 2, q + 1, 0)`. Its character is given by the
Jacobi–Trudi determinant `s_λ = h_{p+q} h_q − h_{p+q+1} h_{q−1}` in the complete homogeneous
polynomials `hₙ = WeylSU3.h₃`. This module proves Weyl's character formula
`a_{λ+ρ} = s_λ · a_ρ` for every `(p, q)`, as a polynomial identity valid in any commutative
ring, and the Weyl dimension formula.

* `alt`: the alternant `a_{(A,B,0)} = det[x_i^{μ_j}]` (`alt_det`).
* `weyl_sq`: `a_ρ · (a_ρ s_λ − a_{λ+ρ}) = 0`, by four uses of the `Symⁿ` formula.
* `weyl_mv`: the formula in `ℤ[X₀, X₁, X₂]`, which is a domain with `a_ρ ≠ 0`.
* `weyl_pq`: the formula in any commutative ring, by evaluation (`h₃_map`).
* `weyl_q0`: the case `q = 0` is the `Symᵖ` formula.
* `dim_pq`: `s_λ(1,1,1) = (p+1)(q+1)(p+q+2)/2`, the Weyl dimension of `(p, q)`.
-/

open Finset

namespace FormalPhys.WeylSU3General

open FormalPhys.WeylSU3

variable {R : Type*} [CommRing R]

/-- The alternant `a_{(A, B, 0)}(x, y, z)`. -/
def alt (A B : ℕ) (x y z : R) : R :=
  x ^ A * (y ^ B - z ^ B) - y ^ A * (x ^ B - z ^ B) + z ^ A * (x ^ B - y ^ B)

/-- The Vandermonde `a_ρ`. -/
def vdm (x y z : R) : R := (x - y) * (x - z) * (y - z)

/-- The Jacobi–Trudi character of `(p, k+1)`: `h_{p+k+1} h_{k+1} − h_{p+k+2} h_k`. -/
def schur (p k : ℕ) (x y z : R) : R :=
  h₃ x y z (p + k + 1) * h₃ x y z (k + 1) - h₃ x y z (p + k + 2) * h₃ x y z k

theorem alt_det (A B : ℕ) (x y z : R) :
    Matrix.det !![x ^ A, x ^ B, 1; y ^ A, y ^ B, 1; z ^ A, z ^ B, 1] = alt A B x y z := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vecHead, Matrix.vecTail, alt]; ring

/-- The squared form of the Weyl formula, valid in every commutative ring. -/
theorem weyl_sq (p k : ℕ) (x y z : R) :
    vdm x y z * (vdm x y z * schur p k x y z - alt (p + k + 3) (k + 2) x y z) = 0 := by
  have h1 := weyl_symn (p + k + 1) x y z
  have h2 := weyl_symn (k + 1) x y z
  have h3 := weyl_symn (p + k + 2) x y z
  have h4 := weyl_symn k x y z
  unfold vdm schur alt
  set Δ := (x - y) * (x - z) * (y - z)
  set a := h₃ x y z (p + k + 1)
  set b := h₃ x y z (k + 1)
  set c := h₃ x y z (p + k + 2)
  set d := h₃ x y z k
  have : Δ * (Δ * (a * b - c * d)) = (a * Δ) * (b * Δ) - (c * Δ) * (d * Δ) := by ring
  rw [mul_sub, this, ← h1, ← h2, ← h3, ← h4]
  simp only [Δ]
  ring

open MvPolynomial in
lemma X_sub_X_ne_zero {i j : Fin 3} (hij : i ≠ j) :
    (X i - X j : MvPolynomial (Fin 3) ℤ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun l => if l = i then (1 : ℤ) else 0)) h
  simp [hij.symm] at this

open MvPolynomial in
/-- Weyl's formula in the polynomial ring `ℤ[X₀, X₁, X₂]`. -/
theorem weyl_mv (p k : ℕ) :
    alt (p + k + 3) (k + 2) (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2) =
      schur p k (X 0) (X 1) (X 2) * vdm (X 0) (X 1) (X 2) := by
  have hv : vdm (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2) ≠ 0 := by
    unfold vdm
    exact mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero (by decide))
      (X_sub_X_ne_zero (by decide))) (X_sub_X_ne_zero (by decide))
  have := weyl_sq p k (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hv
  · rw [mul_comm]; exact (sub_eq_zero.1 h).symm

/-- Ring homomorphisms commute with `h₃`. -/
theorem h₃_map {S : Type*} [CommRing S] (f : R →+* S) (x y z : R) (n : ℕ) :
    f (h₃ x y z n) = h₃ (f x) (f y) (f z) n := by
  induction n with
  | zero => simp [h₃]
  | succ n ih => simp [h₃, h₂, ih, map_sum]

/-- **Weyl's character formula for SU(3), highest weight `(p, q)` with `q ≥ 1`:**
`a_{(p+q+2, q+1, 0)} = (h_{p+q} h_q − h_{p+q+1} h_{q−1}) · a_ρ`, in any commutative ring. -/
theorem weyl_pq (p k : ℕ) (x y z : R) :
    alt (p + k + 3) (k + 2) x y z = schur p k x y z * vdm x y z := by
  let f : MvPolynomial (Fin 3) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y, z]
  have h := congrArg f (weyl_mv p k)
  have hx : f (MvPolynomial.X 0) = x := by simp [f]
  have hy : f (MvPolynomial.X 1) = y := by simp [f]
  have hz : f (MvPolynomial.X 2) = z := by simp [f]
  simp only [alt, schur, vdm, map_add, map_sub, map_mul, map_pow, h₃_map, hx, hy, hz] at h
  simpa [alt, schur, vdm] using h

/-- The case `q = 0` is the `Symᵖ` formula of `WeylSU3`. -/
theorem weyl_q0 (p : ℕ) (x y z : R) :
    alt (p + 2) 1 x y z = h₃ x y z p * vdm x y z := by
  have := weyl_symn p x y z
  unfold alt vdm; simp only [pow_one]; linear_combination this

/-- **Weyl's dimension formula for SU(3):** `dim (p, q) = (p+1)(q+1)(p+q+2)/2`
(here `q = k + 1`). -/
theorem dim_pq (p k : ℕ) :
    2 * schur p k (1 : ℤ) 1 1 = (p + 1) * (k + 2) * (p + k + 3) := by
  have e1 := dim_symn (p + k + 1)
  have e2 := dim_symn (k + 1)
  have e3 := dim_symn (p + k + 2)
  have e4 := dim_symn k
  unfold schur
  push_cast at e1 e2 e3 e4 ⊢
  apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
  linear_combination (2 * h₃ (1 : ℤ) 1 1 (k + 1)) * e1 + ((p + k + 2 : ℤ) * (p + k + 3)) * e2
    - (2 * h₃ (1 : ℤ) 1 1 k) * e3 - ((p + k + 3 : ℤ) * (p + k + 4)) * e4

/-- Example: the adjoint `(1, 1)` of SU(3) has dimension 8. -/
example : schur 1 0 (1 : ℤ) 1 1 = 8 := by
  have := dim_pq 1 0; norm_num at this; linarith

end FormalPhys.WeylSU3General
