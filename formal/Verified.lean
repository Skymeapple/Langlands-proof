import Challenge
import Mathlib.Tactic

/-!
# Machine-checked part: `StatementUpTo 100`

The Fourier coefficients are computed on coefficient lists and the computation is proved
correct against the power series definition in `Challenge.lean`.  The point counts are
evaluated by the kernel directly on the definition.  Nothing here uses `native_decide`.
-/

namespace Modularity11a

open PowerSeries

/-- Multiplying by `1 − q^k`, coefficient by coefficient. -/
theorem coeff_mul_one_sub_X_pow (F : ℤ⟦X⟧) (k n : ℕ) :
    coeff n (F * (1 - X ^ k)) = coeff n F - if k ≤ n then coeff (n - k) F else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

/-- The four linear factors that make up the `k`-th factor of the product. -/
theorem factor_eq (k : ℕ) :
    ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2 : ℤ⟦X⟧) =
      (1 - X ^ k) * (1 - X ^ k) * (1 - X ^ (11 * k)) * (1 - X ^ (11 * k)) := by
  ring

/-- The product without the leading `q`. -/
noncomputable def prodSeries (m : ℕ) : ℤ⟦X⟧ :=
  ∏ k ∈ Finset.Icc 1 m, ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2)

theorem prodSeries_succ (m : ℕ) :
    prodSeries (m + 1) =
      prodSeries m * (1 - X ^ (m + 1)) * (1 - X ^ (m + 1)) *
        (1 - X ^ (11 * (m + 1))) * (1 - X ^ (11 * (m + 1))) := by
  unfold prodSeries
  rw [Finset.prod_Icc_succ_top (by omega), factor_eq]
  ring

/-- Factors with index above `n` do not change the coefficient of `qⁿ`. -/
theorem coeff_prodSeries_of_le {n m : ℕ} (h : n ≤ m) :
    coeff n (prodSeries m) = coeff n (prodSeries n) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prodSeries_succ]
    simp only [coeff_mul_one_sub_X_pow]
    have h1 : ¬ (m + 1 ≤ n) := by omega
    have h2 : ¬ (11 * (m + 1) ≤ n) := by omega
    simp [h1, h2, ih]

theorem a_succ (n : ℕ) : a (n + 1) = coeff n (prodSeries (n + 1)) := by
  unfold a etaProduct
  rw [coeff_succ_X_mul]
  rfl

/-! ## Computation on lists -/

/-- `step k l` is the coefficient list of `F · (1 − q^k)` when `l` is that of `F`. -/
def step (k : ℕ) (l : List ℤ) : List ℤ :=
  List.zipWith (· - ·) l (List.replicate k 0 ++ l)

/-- `l` holds the first `N` coefficients of `F`. -/
def Rep (N : ℕ) (l : List ℤ) (F : ℤ⟦X⟧) : Prop :=
  l.length = N ∧ ∀ n < N, coeff n F = l.getD n 0

theorem step_rep {N : ℕ} {l : List ℤ} {F : ℤ⟦X⟧} (k : ℕ) (h : Rep N l F) :
    Rep N (step k l) (F * (1 - X ^ k)) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨by simp [step, hl], fun n hn => ?_⟩
  rw [coeff_mul_one_sub_X_pow, hc n hn]
  have hn' : n < l.length := by omega
  simp only [step, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases hk : k ≤ n
  · have hnk : n - k < N := by omega
    rw [if_pos hk, hc _ hnk]
    have h1 : (List.replicate k (0 : ℤ) ++ l)[n]? = l[n - k]? := by
      rw [List.getElem?_append_right (by simp [hk])]; simp
    have h2 : n - k < l.length := by omega
    simp [h1, List.getElem?_eq_getElem hn', List.getElem?_eq_getElem h2]
  · have h1 : (List.replicate k (0 : ℤ) ++ l)[n]? = some 0 := by
      have hlt : n < k := by omega
      rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hlt),
        List.getElem?_replicate, if_pos hlt]
    simp [h1, hk, List.getElem?_eq_getElem hn']

/-- Coefficient list of `1`. -/
def oneList (N : ℕ) : List ℤ := (List.range N).map fun n => if n = 0 then 1 else 0

theorem oneList_rep (N : ℕ) : Rep N (oneList N) 1 := by
  refine ⟨by simp [oneList], fun n hn => ?_⟩
  simp [oneList, List.getD_eq_getElem?_getD, hn, coeff_one]

/-- First `N` coefficients of `prodSeries m`. -/
def prodList (N : ℕ) : ℕ → List ℤ
  | 0 => oneList N
  | m + 1 => step (11 * (m + 1)) (step (11 * (m + 1)) (step (m + 1) (step (m + 1) (prodList N m))))

theorem prodList_rep (N m : ℕ) : Rep N (prodList N m) (prodSeries m) := by
  induction m with
  | zero => simpa [prodList, prodSeries] using oneList_rep N
  | succ m ih =>
    rw [prodSeries_succ]
    exact step_rep _ (step_rep _ (step_rep _ (step_rep _ ih)))

/-- The table: coefficients of `q⁰ … q⁹⁹` in `prodSeries 100`, i.e. `a 1 … a 100`. -/
def table : List ℤ := prodList 100 100

theorem a_eq_table (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ 100) : a p = table.getD (p - 1) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [a_succ, coeff_prodSeries_of_le (show n ≤ n + 1 by omega),
    ← coeff_prodSeries_of_le (show n ≤ 100 by omega), Nat.add_sub_cancel]
  exact (prodList_rep 100 100).2 n (by omega)

set_option maxHeartbeats 4000000 in
/-- **Eichler's theorem for 11a3, for every prime up to 100.** -/
theorem upTo_100 : StatementUpTo 100 := by
  intro p hp hprime
  interval_cases p
  all_goals first
    | (exfalso; revert hprime; decide +kernel)
    | (rw [a_eq_table _ (by decide) (by decide), pointCount, Nat.card_eq_fintype_card]
       decide +kernel)

end Modularity11a
