import Verified

/-!
# Tests of the statement in `Challenge.lean`

Each test is proved without `sorry`.  They check that the definitions mean what the comments
say, that every hypothesis is needed, and that the statement is not vacuous.
-/

namespace Modularity11a

open PowerSeries

/-! ## The coefficients are those of the infinite product -/

/-- Any cut-off `m ≥ n` gives the same coefficient of `qⁿ`: `a n` is the coefficient of the
infinite product, not an artefact of where it is truncated. -/
theorem a_eq_coeff_of_le {n m : ℕ} (h : n ≤ m) : coeff n (etaProduct m) = a n := by
  cases n with
  | zero => simp [a, etaProduct]
  | succ k =>
    rw [a_succ]
    unfold etaProduct
    rw [coeff_succ_X_mul]
    change coeff k (prodSeries m) = _
    rw [coeff_prodSeries_of_le (show k ≤ m by omega),
      coeff_prodSeries_of_le (show k ≤ k + 1 by omega)]

/-- The first coefficients agree with the published q-expansion
`f = q − 2q² − q³ + 2q⁴ + q⁵ + 2q⁶ − 2q⁷ − 2q⁹ − 2q¹⁰ + q¹¹ − 2q¹² + 4q¹³ + …`
(LMFDB newform 11.2.a.a). -/
example : (List.range 14).map (fun n => table.getD n 0) =
    [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4] := by decide +kernel

example : a 1 = 1 := by rw [a_eq_table _ (by decide) (by decide)]; decide +kernel
example : a 2 = -2 := by rw [a_eq_table _ (by decide) (by decide)]; decide +kernel
example : a 13 = 4 := by rw [a_eq_table _ (by decide) (by decide)]; decide +kernel
example : a 0 = 0 := by simp [a, etaProduct]

/-! ## The point count -/

/-- Over `𝔽₂` the curve has the four affine points (0,0), (0,1), (1,0), (1,1) and infinity. -/
example : pointCount 2 = 5 := by
  rw [pointCount, Nat.card_eq_fintype_card]; decide +kernel

/-- At the bad prime 11 the count is 11 (the singular point is counted once), giving
`11 + 1 − 11 = 1 = a 11`: the statement needs no exception at 11. -/
example : pointCount 11 = 11 := by
  rw [pointCount, Nat.card_eq_fintype_card]; decide +kernel

/-! ## Every hypothesis is needed -/

/-- Without primality the equation fails, e.g. at `p = 4`. -/
theorem fails_at_4 : ¬ ((4 : ℕ) : ℤ) + 1 - (pointCount 4 : ℤ) = a 4 := by
  rw [a_eq_table _ (by decide) (by decide), pointCount, Nat.card_eq_fintype_card]
  decide +kernel

theorem primality_needed : ¬ ∀ p : ℕ, (p : ℤ) + 1 - (pointCount p : ℤ) = a p :=
  fun h => fails_at_4 (h 4)

/-- A different curve does not satisfy the statement: for `y² = x³ − x` the count over `𝔽₃`
is 4, so `3 + 1 − 4 = 0 ≠ a 3 = −1`. The statement is specific to this curve. -/
example : ¬ ((3 : ℕ) : ℤ) + 1 -
    ((Nat.card {P : ZMod 3 × ZMod 3 // P.2 ^ 2 = P.1 ^ 3 - P.1} + 1 : ℕ) : ℤ) = a 3 := by
  rw [a_eq_table _ (by decide) (by decide), Nat.card_eq_fintype_card]
  decide +kernel

/-! ## Not vacuous, and how the finite and infinite parts fit together -/

/-- The hypotheses can be met, and the conclusion is then a concrete equation. -/
example : ∃ p : ℕ, p.Prime ∧ (p : ℤ) + 1 - (pointCount p : ℤ) = a p :=
  ⟨2, Nat.prime_two, upTo_100 2 (by decide) Nat.prime_two⟩

theorem statement_imp_upTo (N : ℕ) (h : Statement) : StatementUpTo N :=
  fun p _ hp => h p hp

/-- Splicing interface: a computation up to `N` plus a proof beyond `N` gives the theorem. -/
theorem splice (N : ℕ) (h₁ : StatementUpTo N)
    (h₂ : ∀ p : ℕ, N < p → p.Prime → (p : ℤ) + 1 - (pointCount p : ℤ) = a p) : Statement := by
  intro p hp
  by_cases h : p ≤ N
  · exact h₁ p h hp
  · exact h₂ p (by omega) hp

theorem statement_iff_all_upTo : Statement ↔ ∀ N, StatementUpTo N :=
  ⟨fun h N => statement_imp_upTo N h, fun h p hp => h p p le_rfl hp⟩

end Modularity11a
