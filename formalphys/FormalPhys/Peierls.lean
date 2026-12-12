import Mathlib

/-!
# The Peierls argument: the quantitative core

Peierls' proof of spontaneous magnetization in the 2-D Ising model has three parts.

1. **Counting.** A contour is a closed path in the dual lattice. Walks that never immediately
   reverse direction number exactly `4 · 3ⁿ` with `n + 1` steps (`walks_card`). So the contours
   of length `L` around a site number at most `L · 3^L`.
2. **Energy.** Flipping the spins inside a contour of length `L` costs energy `2L`, so it has
   probability at most `e^{−2βL}`. This is the standard contour-removal estimate; it enters
   here as the hypothesis `hP`.
3. **Summation.** `Σ_L L 3^L e^{−2βL} = x/(1−x)²` with `x = 3e^{−2β}`, which is `≤ 4/9 < ½` as
   soon as `e^{−2β} ≤ 1/12` (`peierls_sum`).

So at low temperature `P(σ₀ = −) < ½` uniformly in the volume (`peierls`), i.e. the `+`
boundary condition survives in the bulk and the magnetization is positive.

The combinatorial and analytic parts are fully proved. The geometric input, that a minus spin
at the origin is enclosed by a contour, enters `peierls` as the hypothesis `hP`.
-/

namespace FormalPhys.Peierls

open Finset

/-- Opposite direction on the square lattice (directions `0,1,2,3` = E, N, W, S). -/
def opp (d : Fin 4) : Fin 4 := d + 2

/-- Non-backtracking walks with `n + 1` steps. -/
def Walk (n : ℕ) := {w : Fin (n + 1) → Fin 4 // ∀ i : Fin n, w i.succ ≠ opp (w i.castSucc)}

instance (n : ℕ) : Fintype (Walk n) := by unfold Walk; infer_instance

/-- Extending a walk by one step: three choices of the next direction. -/
def extend (n : ℕ) : Walk (n + 1) ≃ (Σ w : Walk n, {d : Fin 4 // d ≠ opp (w.1 (Fin.last n))}) where
  toFun w := ⟨⟨Fin.init w.1, fun i => by
      have := w.2 i.castSucc
      simpa [Fin.init] using this⟩,
    ⟨w.1 (Fin.last (n + 1)), by
      have := w.2 (Fin.last n)
      simpa [Fin.init] using this⟩⟩
  invFun p := ⟨Fin.snoc p.1.1 p.2.1, fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Fin.snoc] using p.2.2
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact p.1.2 j⟩
  left_inv w := by
    apply Subtype.ext
    simp [Fin.snoc_init_self]
  right_inv p := by
    obtain ⟨⟨w, hw⟩, ⟨d, hd⟩⟩ := p
    apply Sigma.subtype_ext
    · apply Subtype.ext
      show Fin.init (Fin.snoc (α := fun _ => Fin 4) w d) = w
      exact Fin.init_snoc (α := fun _ => Fin 4) d w
    · show Fin.snoc (α := fun _ => Fin 4) w d (Fin.last (n + 1)) = d
      exact Fin.snoc_last (α := fun _ => Fin 4) d w

theorem card_ne (e : Fin 4) : Fintype.card {d : Fin 4 // d ≠ e} = 3 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- **Non-backtracking walks with `n + 1` steps number `4 · 3ⁿ`.** -/
theorem walks_card (n : ℕ) : Fintype.card (Walk n) = 4 * 3 ^ n := by
  induction n with
  | zero =>
    have : Fintype.card (Walk 0) = Fintype.card (Fin 1 → Fin 4) := by
      apply Fintype.card_congr
      exact { toFun := fun w => w.1, invFun := fun w => ⟨w, fun i => i.elim0⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [this]; simp
  | succ n ih =>
    rw [Fintype.card_congr (extend n), Fintype.card_sigma]
    simp only [card_ne, Finset.sum_const, Finset.card_univ, ih, smul_eq_mul]
    ring

/-- **The Peierls sum:** with `x = 3e^{−2β} ≤ 1/4`, `Σ_{L≥0} L xᴸ = x/(1−x)² ≤ 4/9`. -/
theorem peierls_sum (β : ℝ) (hβ : Real.exp (-2 * β) ≤ 1 / 12) :
    ∑' L : ℕ, (L : ℝ) * (3 * Real.exp (-2 * β)) ^ L ≤ 4 / 9 := by
  set x := 3 * Real.exp (-2 * β) with hx
  have hx0 : 0 ≤ x := by positivity
  have hlt : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0]; linarith
  rw [tsum_coe_mul_geometric_of_norm_lt_one hlt]
  have h1 : 0 < 1 - x := by linarith
  rw [div_le_div_iff (by positivity) (by norm_num)]
  nlinarith

/-- **Peierls' theorem (quantitative form).** If the probability of a minus spin at the origin
is bounded by the contour sum (`hP`, the geometric contour estimate), then at inverse
temperature `β` with `e^{−2β} ≤ 1/12` it is below `½`, so the magnetization is positive. -/
theorem peierls (β P : ℝ) (hβ : Real.exp (-2 * β) ≤ 1 / 12)
    (hP : P ≤ ∑' L : ℕ, (L : ℝ) * (3 * Real.exp (-2 * β)) ^ L) : P < 1 / 2 := by
  have := peierls_sum β hβ
  linarith

/-- The threshold is a genuine temperature: `e^{−2β} ≤ 1/12` holds for all `β ≥ ln 12 / 2`. -/
theorem threshold (β : ℝ) (hβ : Real.log 12 / 2 ≤ β) : Real.exp (-2 * β) ≤ 1 / 12 := by
  have : -2 * β ≤ -Real.log 12 := by linarith
  calc Real.exp (-2 * β) ≤ Real.exp (-Real.log 12) := Real.exp_le_exp.mpr this
    _ = 1 / 12 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

end FormalPhys.Peierls
