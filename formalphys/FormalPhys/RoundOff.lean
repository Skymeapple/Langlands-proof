import Mathlib

/-!
# Floating-point error analysis: recursive summation

Standard model of floating-point arithmetic: every addition is exact up to a relative
error, `fl(a + b) = (a + b)(1 + δ)` with `|δ| ≤ u` (unit round-off). The recursively
computed sum `s₀ = 0`, `s_{k+1} = (s_k + x_k)(1 + δ_k)` satisfies the classical bound
(Wilkinson / Higham, *Accuracy and Stability*, §4.2)

  `|s_n − Σ x_k| ≤ ((1 + u)^n − 1) Σ |x_k|`,

for **any** admissible rounding errors `δ_k`. This makes the reliability of the
simulations in `Simulate` a theorem about the machine model, not just the real numbers.
-/

open BigOperators Finset

namespace FormalPhys.RoundOff

/-- Floating-point recursive summation with rounding errors `δ`. -/
def fsum (x δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (fsum x δ n + x n) * (1 + δ n)

/-- **Recursive summation error bound.** -/
theorem summation_error (x δ : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u) (hδ : ∀ k, |δ k| ≤ u) (n : ℕ) :
    |fsum x δ n - ∑ k in range n, x k| ≤ ((1 + u) ^ n - 1) * ∑ k in range n, |x k| := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
    set e := fsum x δ n - ∑ k in range n, x k
    set A := ∑ k in range n, |x k|
    have hpow : 1 ≤ (1 + u) ^ n := one_le_pow_of_one_le (by linarith) n
    have hS : |∑ k in range n, x k| ≤ A := abs_sum_le_sum_abs _ _
    have key : fsum x δ (n + 1) - ∑ k in range (n + 1), x k =
        e + δ n * (e + ∑ k in range n, x k + x n) := by
      simp only [fsum, sum_range_succ, e]; ring
    rw [key, sum_range_succ]
    have h1 : |e + ∑ k in range n, x k + x n| ≤ |e| + A + |x n| := by
      calc _ ≤ |e + ∑ k in range n, x k| + |x n| := abs_add _ _
        _ ≤ |e| + |∑ k in range n, x k| + |x n| := by gcongr; exact abs_add _ _
        _ ≤ |e| + A + |x n| := by gcongr
    have h2 : |δ n * (e + ∑ k in range n, x k + x n)| ≤ u * (|e| + A + |x n|) := by
      rw [abs_mul]; exact mul_le_mul (hδ n) h1 (abs_nonneg _) hu
    calc |e + δ n * (e + ∑ k in range n, x k + x n)|
        ≤ |e| + u * (|e| + A + |x n|) := (abs_add _ _).trans (by linarith)
      _ = (1 + u) * |e| + u * (A + |x n|) := by ring
      _ ≤ (1 + u) * (((1 + u) ^ n - 1) * A) + u * (A + |x n|) := by gcongr
      _ ≤ ((1 + u) ^ (n + 1) - 1) * (A + |x n|) := by
        have hx := abs_nonneg (x n)
        have : 0 ≤ ((1 + u) ^ n - 1) * |x n| * (1 + u) := by
          apply mul_nonneg (mul_nonneg (by linarith) hx); linarith
        have hid : ((1 + u) ^ (n + 1) - 1) * (A + |x n|) -
            ((1 + u) * (((1 + u) ^ n - 1) * A) + u * (A + |x n|)) =
            ((1 + u) ^ n - 1) * |x n| * (1 + u) := by ring
        linarith

/-- The error constant `(1 + u)^n − 1` is at least `n u` (Bernoulli): the guaranteed
accuracy degrades at least linearly in the number of summands. -/
theorem bound_at_least_linear (u : ℝ) (hu : 0 ≤ u) (n : ℕ) : (n : ℝ) * u ≤ (1 + u) ^ n - 1 := by
  have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u) n
  linarith

end FormalPhys.RoundOff
