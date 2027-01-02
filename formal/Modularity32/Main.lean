import Modularity32.Challenge
import Modularity32.EtaCoeff
import Modularity32.TwoSquares
import Modularity32.Curve

/-!
# Modularity of `y² = x³ − x`: the theorem

For every prime `p`, `p + 1 − #E(𝔽_p)` is the `p`-th coefficient of
`q ∏ (1 − q^{4k})² (1 − q^{8k})²`.
-/

namespace Modularity32

theorem main : Statement := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [pointCount_two, a_eq_zero (by norm_num)]; norm_num
  · have hp2 : p ≠ 2 := by rintro rfl; norm_num at hodd
    rw [pointCount_eq p hp2]
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · obtain ⟨M, rfl⟩ : ∃ M, p = 4 * M + 1 := ⟨p / 4, by omega⟩
      obtain ⟨D, hD⟩ := S_sq_add_sq (4 * M + 1) h1
      obtain ⟨B, hB⟩ := A_sq_add_sq (n := 4 * M + 1) hp rfl (by omega)
      have hA8 := A_mod_eight (n := 4 * M + 1) hp rfl (by omega)
      have hS8 := S_mod_eight (4 * M + 1) h1
      have ht : (-S (4 * M + 1)) ^ 2 + D ^ 2 = 4 * ((4 * M + 1 : ℕ) : ℤ) := by
        rw [neg_sq]; exact hD
      have ht8 : (8 : ℤ) ∣ -S (4 * M + 1) - (3 - ((4 * M + 1 : ℕ) : ℤ)) := by
        have : -S (4 * M + 1) - (3 - ((4 * M + 1 : ℕ) : ℤ)) =
            -(S (4 * M + 1) - (((4 * M + 1 : ℕ) : ℤ) - 3)) := by ring
        rw [this]; exact hS8.neg_right
      have key := eq_of_sq_add_sq hp h1 ht hB ht8 hA8
      rw [a_eq_A, ← key]
      ring
    · rw [S_eq_zero_of_three_mod_four p h3, a_eq_zero (by omega)]
      ring

end Modularity32
