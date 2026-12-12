import Mathlib

/-!
# Topological matter: the Su–Schrieffer–Heeger chain

Bloch Hamiltonian of the SSH model with intra-cell and inter-cell hoppings `v, w`:
`H(k) = [[0, h], [h̄, 0]]` with `h(k) = v + w e^{ik}`.

* **chiral (sublattice) symmetry** `σ_z H σ_z = −H`, so the spectrum is symmetric;
* `H(k)² = |h(k)|² 1`: the bands are `±|h(k)|`, with
  `|h(k)|² = v² + w² + 2vw cos k`;
* **gap**: `|h(k)|² ≥ (|v| − |w|)²` for every `k`;
* **gap closing**: the spectrum is gapless for some `k` iff `|v| = |w|` — the
  topological phase transition between the trivial (`|v| > |w|`) and topological
  (`|v| < |w|`) phases.
-/

open Real Matrix

noncomputable section

namespace FormalPhys.SSH

def h (v w k : ℝ) : ℂ := ⟨v + w * cos k, w * sin k⟩

def H (v w k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, h v w k; star (h v w k), 0]

def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem chiral (v w k : ℝ) : σz * H v w k * σz = -H v w k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, H, Matrix.mul_apply, Fin.sum_univ_two]

theorem normSq_h (v w k : ℝ) : Complex.normSq (h v w k) = v ^ 2 + w ^ 2 + 2 * v * w * cos k := by
  have := sin_sq_add_cos_sq k
  simp only [Complex.normSq_mk, h]; nlinarith [this]

/-- `H² = |h|² 1`: the two bands are `±|h(k)|`. -/
theorem H_sq (v w k : ℝ) : H v w k * H v w k = (Complex.normSq (h v w k) : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, mul_comm]

/-- **Gap bound** `|h(k)|² ≥ (|v| − |w|)²`. -/
theorem gap_bound (v w k : ℝ) : (|v| - |w|) ^ 2 ≤ v ^ 2 + w ^ 2 + 2 * v * w * cos k := by
  have h1 : -(|v| * |w|) ≤ v * w * cos k := by
    have := abs_le.mp (show |v * w * cos k| ≤ |v| * |w| by
      rw [abs_mul, abs_mul]; exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one k))
    linarith [this.1]
  nlinarith [sq_abs v, sq_abs w]

/-- **Topological transition**: the gap closes somewhere iff `|v| = |w|`. -/
theorem gap_closes_iff (v w : ℝ) :
    (∃ k, v ^ 2 + w ^ 2 + 2 * v * w * cos k = 0) ↔ |v| = |w| := by
  constructor
  · rintro ⟨k, hk⟩
    have := gap_bound v w k
    rw [hk] at this
    nlinarith [sq_nonneg (|v| - |w|)]
  · intro hvw
    rcases abs_eq_abs.mp hvw with h | h
    · exact ⟨π, by rw [cos_pi, h]; ring⟩
    · exact ⟨0, by rw [cos_zero, h]; ring⟩

end FormalPhys.SSH
