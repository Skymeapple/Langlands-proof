import Mathlib

/-!
# Weyl character formula for SU(2) and Weyl dimension formula for SU(3)

The spin-`n/2` representation of SU(2) has weights `n, n−2, …, −n` (in units of `x = θ/2`). Its
character on a rotation by `θ` is `χₙ = Σ_{k=0}^{n} cos((n−2k)x)`. The **Weyl character formula**
says

  `sin x · χₙ(x) = sin((n+1)x)`,  i.e.  `χₙ = sin((n+1)θ/2)/sin(θ/2)`

(`weyl_character`). At the identity it gives the dimension `n + 1` (`dimension`). The first
characters give the familiar decomposition `½ ⊗ ½ = 0 ⊕ 1` (`clebsch_gordan_half`).

For SU(3), the **Weyl dimension formula** `dim(p,q) = (p+1)(q+1)(p+q+2)/2` gives the
representations of `SU3.lean` and `SU3Reps.lean`: `3, 3̄, 6, 8, 10` (`su3_dims`).
-/

namespace FormalPhys.WeylCharacter

open Real Finset

/-- Character of the spin-`n/2` representation, as a function of `x = θ/2`. -/
noncomputable def χ (n : ℕ) (x : ℝ) : ℝ := ∑ k in range (n + 1), cos (((n : ℝ) - 2 * k) * x)

/-- **Weyl character formula for SU(2).** -/
theorem weyl_character (n : ℕ) (x : ℝ) : sin x * χ n x = sin ((n + 1) * x) := by
  let f : ℕ → ℝ := fun k => sin (((n : ℝ) - 2 * k + 1) * x)
  have hterm : ∀ k : ℕ, 2 * (sin x * cos (((n : ℝ) - 2 * (k : ℝ)) * x)) = f k - f (k + 1) := by
    intro k
    simp only [f]
    push_cast
    rw [show ((n : ℝ) - 2 * (k : ℝ) + 1) * x = ((n : ℝ) - 2 * k) * x + x by ring,
      show ((n : ℝ) - 2 * ((k : ℝ) + 1) + 1) * x = ((n : ℝ) - 2 * k) * x - x by ring,
      sin_add, sin_sub]
    ring
  have hsum : 2 * (sin x * χ n x) = f 0 - f (n + 1) := by
    rw [χ, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_range_sub' f (n + 1)]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have h0 : f 0 = sin ((n + 1) * x) := by simp only [f]; push_cast; ring_nf
  have h1 : f (n + 1) = -sin ((n + 1) * x) := by
    simp only [f]; push_cast
    rw [show ((n : ℝ) - 2 * (n + 1) + 1) * x = -((n + 1) * x) by ring, sin_neg]
  linarith

/-- At the identity the character is the dimension `n + 1`. -/
theorem dimension (n : ℕ) : χ n 0 = n + 1 := by
  simp [χ]

/-- `χ₁² = χ₀ + χ₂`: two spin-½ combine to spin 0 plus spin 1. -/
theorem clebsch_gordan_half (x : ℝ) : χ 1 x * χ 1 x = χ 0 x + χ 2 x := by
  simp only [χ, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  have c2 : cos (((2 : ℝ) - 2 * 0) * x) = 2 * cos x ^ 2 - 1 := by
    rw [show ((2 : ℝ) - 2 * 0) * x = 2 * x by ring, cos_two_mul]
  have cm2 : cos (((2 : ℝ) - 2 * 2) * x) = 2 * cos x ^ 2 - 1 := by
    rw [show ((2 : ℝ) - 2 * 2) * x = -(2 * x) by ring, cos_neg, cos_two_mul]
  have cm1 : cos (((1 : ℝ) - 2 * 1) * x) = cos x := by
    rw [show ((1 : ℝ) - 2 * 1) * x = -x by ring, cos_neg]
  rw [c2, cm2, cm1]
  simp
  ring

/-- **Weyl dimension formula for SU(3).** -/
def dim3 (p q : ℕ) : ℕ := (p + 1) * (q + 1) * (p + q + 2) / 2

theorem su3_dims :
    dim3 1 0 = 3 ∧ dim3 0 1 = 3 ∧ dim3 2 0 = 6 ∧ dim3 1 1 = 8 ∧ dim3 3 0 = 10 ∧ dim3 0 0 = 1 := by
  decide

end FormalPhys.WeylCharacter
