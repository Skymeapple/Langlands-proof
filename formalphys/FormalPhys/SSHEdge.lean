import Mathlib

/-!
# Bulk–boundary correspondence for the SSH chain

Semi-infinite SSH chain (cells `m = 0, 1, 2, …`, sublattices A and B, intra-cell hopping
`v`, inter-cell hopping `w ≠ 0`). A zero-energy state supported on sublattice A must
satisfy `v a_m + w a_{m+1} = 0` for every `m`. We prove:

* the zero modes are exactly `a_m = a₀ (−v/w)^m`;
* such a nonzero zero mode is **normalizable** (`Σ a_m² < ∞`) iff `|v| < |w|`.

So a localized edge state exists precisely in the topological phase `|v| < |w|`, the phase
separated from the trivial one by the bulk gap closing proved in `SSH.gap_closes_iff`.
-/

open BigOperators

noncomputable section

namespace FormalPhys.SSHEdge

/-- The zero-mode equations on sublattice A. -/
def ZeroMode (v w : ℝ) (a : ℕ → ℝ) : Prop := ∀ m, v * a m + w * a (m + 1) = 0

theorem zeroMode_iff (v w : ℝ) (hw : w ≠ 0) (a : ℕ → ℝ) :
    ZeroMode v w a ↔ ∀ m, a m = a 0 * (-v / w) ^ m := by
  constructor
  · intro h m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h m
      have e : a (m + 1) = -v / w * a m := by field_simp; linarith
      rw [e, ih, pow_succ]; ring
  · intro h m
    rw [h m, h (m + 1), pow_succ]; field_simp; ring

/-- **Edge state ⇔ topological phase.** -/
theorem edge_state_iff (v w : ℝ) (hw : w ≠ 0) (a : ℕ → ℝ) (ha : ZeroMode v w a) (h0 : a 0 ≠ 0) :
    Summable (fun m => a m ^ 2) ↔ |v| < |w| := by
  have e : (fun m => a m ^ 2) = fun m => a 0 ^ 2 * ((-v / w) ^ 2) ^ m := by
    funext m; rw [(zeroMode_iff v w hw a).mp ha m, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]
  rw [e, summable_mul_left_iff (pow_ne_zero 2 h0)]
  have hr : 0 ≤ (-v / w) ^ 2 := sq_nonneg _
  rw [summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg hr]
  rw [div_pow, neg_sq, div_lt_one (by positivity), sq_lt_sq]

end FormalPhys.SSHEdge
