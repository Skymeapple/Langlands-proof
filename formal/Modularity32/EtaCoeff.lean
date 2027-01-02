import Modularity32.Challenge
import Modularity32.QSeries

/-!
# The coefficients of the eta product

`a (4M+1)` is the coefficient of `q^M` in `(Σ (−1)^m (2m+1) q^{T_m}) (Σ q^{T_m})`, and `a n = 0`
when `n` is not `1` modulo `4`.
-/

namespace Modularity32

open Polynomial

local notation "q" => (X : ℤ[X])

/-- `∏_{k=1}^{m} (1 − q^k)² (1 − q^{2k})²`. -/
noncomputable def Gpoly (m : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.range m, ((1 - q ^ (k + 1)) ^ 2 * (1 - q ^ (2 * (k + 1))) ^ 2)

/-- The eta product as a polynomial. -/
noncomputable def etaPoly (m : ℕ) : ℤ[X] :=
  q * ∏ k ∈ Finset.Icc 1 m, ((1 - q ^ (4 * k)) ^ 2 * (1 - q ^ (8 * k)) ^ 2)

theorem etaProduct_eq_coe (m : ℕ) : etaProduct m = ((etaPoly m : ℤ[X]) : PowerSeries ℤ) := by
  have h : ((etaPoly m : ℤ[X]) : PowerSeries ℤ) =
      Polynomial.coeToPowerSeries.ringHom (etaPoly m) := rfl
  rw [h]
  unfold etaProduct etaPoly
  rw [map_mul, map_prod]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

theorem a_eq_coeff (n : ℕ) : a n = (etaPoly n).coeff n := by
  unfold a
  rw [etaProduct_eq_coe, Polynomial.coeff_coe]

theorem etaPoly_eq (m : ℕ) : etaPoly m = q * expand ℤ 4 (Gpoly m) := by
  unfold etaPoly Gpoly
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
    simp only [map_mul, map_pow, map_sub, map_one, expand_X]
    ring

theorem Gpoly_eq (m : ℕ) : Gpoly m = Pi m ^ 3 * (Pi m * Qi m ^ 2) := by
  induction m with
  | zero => simp [Gpoly, Pi, Qi]
  | succ m ih =>
    have h1 : Gpoly (m + 1) =
        Gpoly m * ((1 - q ^ (m + 1)) ^ 2 * (1 - q ^ (2 * (m + 1))) ^ 2) := by
      unfold Gpoly; rw [Finset.prod_range_succ]
    have h2 : Qi (m + 1) = Qi m * (1 + q ^ (m + 1)) := by
      unfold Qi; rw [Finset.prod_range_succ]
    rw [h1, ih, Pi_succ, h2, show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by ring]
    ring

theorem sum_antidiagonal_indicator (M a b : ℕ) :
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal M,
      (if x.1 = a then (1 : ℤ) else 0) * (if x.2 = b then 1 else 0)) =
      if a + b = M then 1 else 0 := by
  by_cases h : a + b = M
  · rw [if_pos h, Finset.sum_eq_single (a, b)]
    · simp
    · intro x _ hx
      by_cases h1 : x.1 = a
      · have h2 : x.2 ≠ b := fun h2 => hx (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr h) hn
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : x.1 = a
    · have h2 : x.2 ≠ b := fun h2 => h (by rw [← h1, ← h2]; exact hx)
      simp [h2]
    · simp [h1]

/-- The coefficient of `q^M` in `∏_{k ≤ n} (1 − q^k)² (1 − q^{2k})²`, for `M ≤ n`. -/
theorem Gpoly_coeff {n M : ℕ} (h : M ≤ n) : (Gpoly n).coeff M = A n M := by
  rw [Gpoly_eq, coeff_mul]
  have step : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal M,
      (Pi n ^ 3).coeff x.1 * (Pi n * Qi n ^ 2).coeff x.2 =
        ∑ m ∈ Finset.range (n + 1), ∑ m' ∈ Finset.range (n + 1),
          (-1) ^ m * (2 * (m : ℤ) + 1) *
            ((if x.1 = tri m then 1 else 0) * (if x.2 = tri m' then 1 else 0)) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [jacobi_coeff (by omega), gauss_coeff (by omega), Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro m' _
    ring
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  unfold A
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m' _
  rw [← Finset.mul_sum, sum_antidiagonal_indicator]
  split_ifs <;> simp

/-- The coefficient formula at indices `1` modulo `4`. -/
theorem a_eq_A (M : ℕ) : a (4 * M + 1) = A (4 * M + 1) M := by
  rw [a_eq_coeff, etaPoly_eq, coeff_X_mul, mul_comm 4 M, coeff_expand_mul (by norm_num),
    Gpoly_coeff (by omega)]

/-- The coefficients vanish at indices not `1` modulo `4`. -/
theorem a_eq_zero {n : ℕ} (h : n % 4 ≠ 1) : a n = 0 := by
  rw [a_eq_coeff, etaPoly_eq]
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_expand (by norm_num), if_neg]
    omega

end Modularity32
