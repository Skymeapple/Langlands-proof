import Mathlib

/-!
# The Weyl character formula for the SU(3) representations `Symⁿ(ℂ³)`

On the maximal torus `diag(x, y, z)` of `U(3)`, the character of `Symⁿ(ℂ³)` (highest weight
`(n, 0, 0)`) is the complete homogeneous polynomial `hₙ(x, y, z)`, the sum of all monomials
of degree `n`. Here `h₂` and `h₃` are defined by the recursions
`h₂(m) = Σ_{j ≤ m} y^j z^{m−j}`, `h₃(0) = 1`, `h₃(n+1) = x h₃(n) + h₂(n+1)`, which enumerate
those monomials by the power of `x`.

* `two_var`: `(y − z) h₂(m) = y^{m+1} − z^{m+1}` (the SU(2) Weyl formula);
* `weyl_symn`: **Weyl's character formula** for highest weight `λ = (n, 0, 0)`:
  `a_{λ+ρ} = hₙ · a_ρ`, where `a_μ = det[x_i^{μ_j}]` is the alternant and `ρ = (2, 1, 0)`:
  `x^{n+2}(y−z) − y^{n+2}(x−z) + z^{n+2}(x−y) = hₙ(x,y,z) (x−y)(x−z)(y−z)`;
* `alternant_det`: the left side is the `3×3` determinant `det[x_i^{μ_j}]`;
* `dim_symn`: `hₙ(1,1,1) = (n+1)(n+2)/2`, the Weyl dimension of `(n, 0)`.
-/

open Finset

namespace FormalPhys.WeylSU3

variable {R : Type*} [CommRing R]

/-- Two-variable complete homogeneous polynomial. -/
def h₂ (m : ℕ) (y z : R) : R := ∑ j in range (m + 1), y ^ j * z ^ (m - j)

/-- Three-variable complete homogeneous polynomial. -/
def h₃ (x y z : R) : ℕ → R
  | 0 => 1
  | n + 1 => x * h₃ x y z n + h₂ (n + 1) y z

/-- `(y − z) h₂(m) = y^{m+1} − z^{m+1}`. -/
theorem two_var (m : ℕ) (y z : R) : (y - z) * h₂ m y z = y ^ (m + 1) - z ^ (m + 1) := by
  induction m with
  | zero => simp [h₂]
  | succ m ih =>
    have hs : h₂ (m + 1) y z = z * h₂ m y z + y ^ (m + 1) := by
      simp only [h₂]
      rw [sum_range_succ, mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      have : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]; ring
      simp
    rw [hs, mul_add, ← mul_assoc, mul_comm (y - z) z, mul_assoc, ih]
    ring

/-- **Weyl's character formula for `Symⁿ(ℂ³)`.** -/
theorem weyl_symn (n : ℕ) (x y z : R) :
    x ^ (n + 2) * (y - z) - y ^ (n + 2) * (x - z) + z ^ (n + 2) * (x - y) =
      h₃ x y z n * ((x - y) * (x - z) * (y - z)) := by
  induction n with
  | zero => simp [h₃]; ring
  | succ n ih =>
    have h2 := two_var (n + 1) y z
    simp only [h₃]
    linear_combination x * ih - (x - y) * (x - z) * h2

/-- The left side is the alternant `det[x_i^{μ_j}]` with `μ = λ + ρ = (n+2, 1, 0)`. -/
theorem alternant_det (n : ℕ) (x y z : R) :
    Matrix.det !![x ^ (n + 2), x, 1; y ^ (n + 2), y, 1; z ^ (n + 2), z, 1] =
      x ^ (n + 2) * (y - z) - y ^ (n + 2) * (x - z) + z ^ (n + 2) * (x - y) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vecHead, Matrix.vecTail]; ring

/-- The Weyl denominator `a_ρ` is the Vandermonde determinant. -/
theorem denominator_det (x y z : R) :
    Matrix.det !![x ^ 2, x, 1; y ^ 2, y, 1; z ^ 2, z, 1] = (x - y) * (x - z) * (y - z) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vecHead, Matrix.vecTail]; ring

lemma h₂_one (m : ℕ) : h₂ m (1 : ℤ) 1 = m + 1 := by simp [h₂]

/-- **Dimension:** `hₙ(1,1,1) = (n+1)(n+2)/2`. -/
theorem dim_symn (n : ℕ) : 2 * h₃ (1 : ℤ) 1 1 n = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [h₃]
  | succ n ih =>
    simp only [h₃, h₂_one]
    push_cast
    linear_combination ih

end FormalPhys.WeylSU3
