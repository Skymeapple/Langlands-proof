/-
Heat conduction u_t = κ u_xx: an exact solution, and the explicit finite-difference
scheme (FTCS) on a periodic grid with its three classical properties proved:

* stability: for 0 ≤ r ≤ 1/2 (r = κ Δt / Δx²) the scheme obeys the discrete maximum
  principle, at every step and forever;
* conservation: on a periodic grid the total heat is exactly conserved;
* instability: for r > 1/2 the checkerboard mode grows by |1 − 4r| > 1 each step.
-/
import Mathlib

open Real

noncomputable section

namespace FormalPhys

/-! ## Exact solution -/

/-- u(x,t) = e^{−κ a² t} sin(a x) solves u_t = κ u_xx. -/
theorem heat_mode (κ a x t : ℝ) :
    HasDerivAt (fun t => exp (-κ * a ^ 2 * t) * sin (a * x))
        (κ * (-(a ^ 2) * (exp (-κ * a ^ 2 * t) * sin (a * x)))) t ∧
      HasDerivAt (fun x => exp (-κ * a ^ 2 * t) * (a * cos (a * x)))
        (-(a ^ 2) * (exp (-κ * a ^ 2 * t) * sin (a * x))) x ∧
      HasDerivAt (fun x => exp (-κ * a ^ 2 * t) * sin (a * x))
        (exp (-κ * a ^ 2 * t) * (a * cos (a * x))) x := by
  refine ⟨?_, ?_, ?_⟩
  · have := (((hasDerivAt_id t).const_mul (-κ * a ^ 2)).exp).mul_const (sin (a * x))
    convert this using 1
    simp; ring
  · have := ((((hasDerivAt_id x).const_mul a).cos).const_mul a).const_mul (exp (-κ * a ^ 2 * t))
    convert this using 1
    simp; ring
  · have := (((hasDerivAt_id x).const_mul a).sin).const_mul (exp (-κ * a ^ 2 * t))
    convert this using 1
    simp; ring

/-! ## The explicit scheme -/

/-- One FTCS step: u_i ← u_i + r (u_{i−1} − 2u_i + u_{i+1}). Generic over the index set
(periodic `ZMod n`, or `ℤ`) and the number type (`ℝ` for proofs, `Float` to run). -/
def heatStep {ι α : Type} [Add ι] [Sub ι] [One ι] [Add α] [Sub α] [Mul α]
    (r : α) (u : ι → α) (i : ι) : α :=
  u i + r * ((u (i - 1) - u i) + (u (i + 1) - u i))

section Real
variable {ι : Type} [AddCommGroup ι] [One ι]

/-- Discrete maximum principle: one step keeps the solution within its old bounds. -/
theorem heat_max_principle (r m M : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (u : ι → ℝ)
    (hb : ∀ i, m ≤ u i ∧ u i ≤ M) (i : ι) : m ≤ heatStep r u i ∧ heatStep r u i ≤ M := by
  obtain ⟨a1, a2⟩ := hb (i - 1)
  obtain ⟨b1, b2⟩ := hb i
  obtain ⟨c1, c2⟩ := hb (i + 1)
  have h12 : 0 ≤ 1 - 2 * r := by linarith
  simp only [heatStep]
  constructor
  · nlinarith [mul_nonneg hr0 (sub_nonneg.2 a1), mul_nonneg hr0 (sub_nonneg.2 c1),
      mul_nonneg h12 (sub_nonneg.2 b1)]
  · nlinarith [mul_nonneg hr0 (sub_nonneg.2 a2), mul_nonneg hr0 (sub_nonneg.2 c2),
      mul_nonneg h12 (sub_nonneg.2 b2)]

/-- ... and therefore at every later step. -/
theorem heat_max_principle_iter (r m M : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (u : ι → ℝ)
    (hb : ∀ i, m ≤ u i ∧ u i ≤ M) (n : ℕ) (i : ι) :
    m ≤ (heatStep r)^[n] u i ∧ (heatStep r)^[n] u i ≤ M := by
  induction n generalizing u with
  | zero => exact hb i
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (heat_max_principle r m M hr0 hr u hb)

end Real

/-- On a periodic grid of n cells the total heat is exactly conserved. -/
theorem heat_conserved (n : ℕ) [NeZero n] (r : ℝ) (u : ZMod n → ℝ) :
    ∑ i, heatStep r u i = ∑ i, u i := by
  have hl : ∑ i : ZMod n, u (i - 1) = ∑ i, u i := Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) u
  have hr : ∑ i : ZMod n, u (i + 1) = ∑ i, u i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) u
  simp only [heatStep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hl, hr]
  ring

theorem heat_conserved_iter (n : ℕ) [NeZero n] (r : ℝ) (u : ZMod n → ℝ) (k : ℕ) :
    ∑ i, (heatStep r)^[k] u i = ∑ i, u i := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, heat_conserved]

/-- For r > 1/2 the scheme is unstable: the checkerboard (−1)^i is multiplied by
1 − 4r, whose size exceeds 1. -/
theorem heat_checkerboard (r : ℝ) (i : ℤ) :
    heatStep r (fun j : ℤ => (-1 : ℝ) ^ j) i = (1 - 4 * r) * (-1 : ℝ) ^ i := by
  simp only [heatStep]
  rw [zpow_sub_one₀ (by norm_num), zpow_add_one₀ (by norm_num)]
  ring

theorem heat_unstable (r : ℝ) (hr : 1 / 2 < r) : 1 < |1 - 4 * r| := by
  rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith

end FormalPhys

end
