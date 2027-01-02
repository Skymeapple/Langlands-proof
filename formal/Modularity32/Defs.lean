import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int

/-! Shared definitions for the proof. -/

namespace Modularity32

/-- The `m`-th triangular number. -/
def tri (m : ℕ) : ℕ := m * (m + 1) / 2

/-- The coefficient of `q^M` in `(Σ_m (−1)^m (2m+1) q^{T_m}) · (Σ_m q^{T_m})`, with both sums
cut off at `m ≤ n`. -/
def A (n M : ℕ) : ℤ :=
  ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => tri x.1 + tri x.2 = M),
    (-1) ^ x.1 * (2 * (x.1 : ℤ) + 1)

end Modularity32
