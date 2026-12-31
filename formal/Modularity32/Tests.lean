import Modularity32.CuspForm

/-!
# Tests of the statement in `Modularity32/Challenge.lean`

These check, independently of the proof of `main`, that the definitions mean what they say.
-/

namespace Modularity32

open PowerSeries

/-! ## The coefficients are those of the infinite product -/

theorem coeff_mul_one_sub_X_pow (F : ℤ⟦X⟧) (k n : ℕ) :
    coeff n (F * (1 - X ^ k)) = coeff n F - if k ≤ n then coeff (n - k) F else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

/-- The product without the leading `q`. -/
noncomputable def prodSeries (m : ℕ) : ℤ⟦X⟧ :=
  ∏ k ∈ Finset.Icc 1 m, ((1 - X ^ (4 * k)) ^ 2 * (1 - X ^ (8 * k)) ^ 2)

theorem prodSeries_succ (m : ℕ) :
    prodSeries (m + 1) =
      prodSeries m * (1 - X ^ (4 * (m + 1))) * (1 - X ^ (4 * (m + 1))) *
        (1 - X ^ (8 * (m + 1))) * (1 - X ^ (8 * (m + 1))) := by
  unfold prodSeries
  rw [Finset.prod_Icc_succ_top (by omega)]
  ring

theorem coeff_prodSeries_of_le {n m : ℕ} (h : n ≤ m) :
    coeff n (prodSeries m) = coeff n (prodSeries n) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prodSeries_succ]
    simp only [coeff_mul_one_sub_X_pow]
    have h1 : ¬ (4 * (m + 1) ≤ n) := by omega
    have h2 : ¬ (8 * (m + 1) ≤ n) := by omega
    simp [h1, h2, ih]

/-- Any cut-off `m ≥ n` gives the same coefficient of `qⁿ`: `a n` is the coefficient of the
infinite product, not an artefact of where it is truncated. -/
theorem a_eq_coeff_of_le {n m : ℕ} (h : n ≤ m) : coeff n (etaProduct m) = a n := by
  cases n with
  | zero => simp [a, etaProduct]
  | succ k =>
    unfold a etaProduct
    rw [coeff_succ_X_mul, coeff_succ_X_mul]
    change coeff k (prodSeries m) = coeff k (prodSeries (k + 1))
    rw [coeff_prodSeries_of_le (show k ≤ m by omega),
      coeff_prodSeries_of_le (show k ≤ k + 1 by omega)]

/-! ## Known values: `f = q − 2q⁵ − 3q⁹ + 6q¹³ + 2q¹⁷ − …` (LMFDB newform 32.2.a.a) -/

example : a 1 = 1 := by rw [show (1 : ℕ) = 4 * 0 + 1 from rfl, a_eq_A]; decide +kernel
example : a 5 = -2 := by rw [show (5 : ℕ) = 4 * 1 + 1 from rfl, a_eq_A]; decide +kernel
example : a 9 = -3 := by rw [show (9 : ℕ) = 4 * 2 + 1 from rfl, a_eq_A]; decide +kernel
example : a 13 = 6 := by rw [show (13 : ℕ) = 4 * 3 + 1 from rfl, a_eq_A]; decide +kernel
example : a 17 = 2 := by rw [show (17 : ℕ) = 4 * 4 + 1 from rfl, a_eq_A]; decide +kernel
example : a 3 = 0 := a_eq_zero (by norm_num)

/-! ## Point counts evaluated by the kernel directly from the definition -/

example : pointCount 3 = 4 := by rw [pointCount, Nat.card_eq_fintype_card]; decide +kernel
example : pointCount 5 = 8 := by rw [pointCount, Nat.card_eq_fintype_card]; decide +kernel
example : pointCount 13 = 8 := by rw [pointCount, Nat.card_eq_fintype_card]; decide +kernel
example : pointCount 17 = 16 := by rw [pointCount, Nat.card_eq_fintype_card]; decide +kernel

/-! ## Primality is needed -/

/-- At `p = 9` the count over `ZMod 9` is 10, so `9 + 1 − 10 = 0 ≠ −3 = a 9`. -/
theorem fails_at_9 : ¬ ((9 : ℕ) : ℤ) + 1 - (pointCount 9 : ℤ) = a 9 := by
  rw [show (9 : ℕ) = 4 * 2 + 1 from rfl, a_eq_A, pointCount, Nat.card_eq_fintype_card]
  decide +kernel

theorem primality_needed : ¬ ∀ p : ℕ, (p : ℤ) + 1 - (pointCount p : ℤ) = a p :=
  fun h => fails_at_9 (h 9)

/-! ## Not vacuous -/

example : ∃ p : ℕ, p.Prime ∧ (p : ℤ) + 1 - (pointCount p : ℤ) = a p :=
  ⟨5, by norm_num, main 5 (by norm_num)⟩

end Modularity32
