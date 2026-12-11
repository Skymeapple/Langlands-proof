import Mathlib
import FormalPhys.Convergence

/-!
# Lax equivalence principle: consistency + stability ⇒ convergence

A one-step linear scheme multiplies the solution by an amplification factor `G` per step;
the exact flow multiplies by `e^{λh}`. If the scheme is

* **stable**: `|G| ≤ e^{Ch}`, with `|e^{λh}| ≤ e^{Ch}` (i.e. `λ ≤ C`), and
* **consistent**: `|G − e^{λh}| ≤ K h²`,

then after `n` steps the global error is at most `n K h² e^{Ch(n−1)}`, i.e.
`≤ K T h e^{CT}` at time `T = nh`: first-order convergence. The key is the telescoping
estimate `|aⁿ − bⁿ| ≤ n Mⁿ⁻¹ |a − b|`.

Instance: forward Euler for `y' = −ky` has global error at most `k²T²/n`.
-/

open Filter Topology

namespace FormalPhys

/-- Telescoping estimate: `|aⁿ − bⁿ| ≤ n Mⁿ⁻¹ |a − b|` when `|a|, |b| ≤ M`. -/
theorem pow_sub_pow_le (a b M : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) (n : ℕ) :
    |a ^ n - b ^ n| ≤ n * M ^ (n - 1) * |a - b| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  rw [← geom_sum₂_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)|
      ≤ ∑ i ∈ Finset.range n, |a ^ i * b ^ (n - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, M ^ (n - 1) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [abs_mul, abs_pow, abs_pow]
        have hi' : i + (n - 1 - i) = n - 1 := by
          have := Finset.mem_range.mp hi; omega
        calc |a| ^ i * |b| ^ (n - 1 - i) ≤ M ^ i * M ^ (n - 1 - i) :=
              mul_le_mul (pow_le_pow_left (abs_nonneg _) ha _)
                (pow_le_pow_left (abs_nonneg _) hb _) (by positivity) (by positivity)
          _ = M ^ (n - 1) := by rw [← pow_add, hi']
    _ = n * M ^ (n - 1) := by simp

/-- **Lax-type convergence bound** for a scalar one-step scheme. -/
theorem lax_bound (G lam C K h : ℝ) (n : ℕ) (hh : 0 ≤ h)
    (stab : |G| ≤ Real.exp (C * h)) (hlam : lam ≤ C)
    (cons : |G - Real.exp (lam * h)| ≤ K * h ^ 2) :
    |G ^ n - Real.exp (lam * (n * h))| ≤ n * K * h ^ 2 * Real.exp (C * h * (n - 1 : ℕ)) := by
  have he : |Real.exp (lam * h)| ≤ Real.exp (C * h) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam hh)
  have key := pow_sub_pow_le G (Real.exp (lam * h)) (Real.exp (C * h)) stab he n
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at key
  have e1 : lam * (n * h) = n * (lam * h) := by ring
  rw [e1]
  calc |G ^ n - Real.exp (n * (lam * h))|
      ≤ n * Real.exp ((n - 1 : ℕ) * (C * h)) * |G - Real.exp (lam * h)| := key
    _ ≤ n * Real.exp ((n - 1 : ℕ) * (C * h)) * (K * h ^ 2) :=
        mul_le_mul_of_nonneg_left cons (by positivity)
    _ = n * K * h ^ 2 * Real.exp (C * h * (n - 1 : ℕ)) := by ring_nf

/-- **Forward Euler global error**: for `y' = −ky` on `[0, T]` with `n` steps
(`0 ≤ kT/n ≤ 1`), `|(1 − kT/n)ⁿ − e^{−kT}| ≤ k²T²/n`. -/
theorem euler_global_error (k T : ℝ) (n : ℕ) (hn : 0 < n) (hT : 0 ≤ T)
    (h0 : 0 ≤ k * (T / n)) (h1 : k * (T / n) ≤ 1) :
    |(1 - k * (T / n)) ^ n - Real.exp (-k * T)| ≤ k ^ 2 * T ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hT with hT0 | hTp
  · subst hT0; simp
  have hh : 0 ≤ T / n := div_nonneg hT hn'.le
  have stab : |1 - k * (T / n)| ≤ Real.exp (0 * (T / n)) := by
    rw [zero_mul, Real.exp_zero]; rw [abs_le]; constructor <;> linarith
  have cons : |(1 - k * (T / n)) - Real.exp (-k * (T / n))| ≤ k ^ 2 * (T / n) ^ 2 := by
    have := euler_consistent k (T / n) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_sub_comm]
    calc |Real.exp (-k * (T / n)) - (1 - k * (T / n))|
        = |Real.exp (-(k * (T / n))) - (1 - k * (T / n))| := by ring_nf
      _ ≤ (k * (T / n)) ^ 2 := this
      _ = k ^ 2 * (T / n) ^ 2 := by ring
  have hlam : -k ≤ 0 := by
    have : 0 ≤ k := by
      by_contra hk; push_neg at hk
      have : k * (T / n) < 0 := mul_neg_of_neg_of_pos hk (div_pos hTp hn')
      linarith
    linarith
  have := lax_bound (1 - k * (T / n)) (-k) 0 (k ^ 2) (T / n) n hh stab hlam cons
  have e2 : -k * (n * (T / n)) = -k * T := by field_simp
  rw [e2, zero_mul, zero_mul, Real.exp_zero, mul_one] at this
  calc _ ≤ n * k ^ 2 * (T / n) ^ 2 := this
    _ = k ^ 2 * T ^ 2 / n := by field_simp; ring

end FormalPhys
