import FormalPhys.VariableSobolevAll

/-!
# Nonlinear diffusion schemes: total variation and `L²` stability

For nonlinear diffusion `u_t = (κ(u) u_x)_x` the conservative scheme uses face
coefficients computed from the current state, `a = A(u)` with `0 ≤ A(u)_j`, and steps
`u ↦ u − λ L_{A(u)} u`. Every estimate below holds for **arbitrary** state-dependent
coefficients, so it covers all nonlinear diffusion laws:

* `diff_step`: the differences `w = Du` evolve by
  `w'_j = (1 − 2λa_j) w_j + λa_{j+1} w_{j+1} + λa_{j−1} w_{j−1}`;
* `tvd`: **the scheme is total-variation diminishing** (Harten):
  `Σ |D u'| ≤ Σ |D u|` when `2λa_j ≤ 1` — the discrete `W^{1,1}` seminorm is stable;
* `nonlinear_l2`: `Σ u'² ≤ Σ u²` under `2λ max a ≤ 1`;
* `tvd_iter`, `nonlinear_l2_iter`: for every number of steps.
-/

open Finset

namespace FormalPhys.NonlinearTVD

open FormalPhys.VariableSobolev FormalPhys.VariableSobolevAll

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem diff_step (a : ZMod N → ℝ) (lam : ℝ) (u : ZMod N → ℝ) (j : ZMod N) :
    D (step a lam u) j = (1 - 2 * lam * a j) * D u j + lam * a (j + 1) * D u (j + 1)
      + lam * a (j - 1) * D u (j - 1) := by
  simp only [D, step, L, Dt, add_sub_cancel_right]
  ring

/-- **Total variation diminishing.** -/
theorem tvd {a : ZMod N → ℝ} {lam : ℝ} (ha : ∀ j, 0 ≤ a j) (hlam : 0 ≤ lam)
    (hcfl : ∀ j, 2 * lam * a j ≤ 1) (u : ZMod N → ℝ) :
    ∑ j, |D (step a lam u) j| ≤ ∑ j, |D u j| := by
  calc ∑ j, |D (step a lam u) j|
      ≤ ∑ j, ((1 - 2 * lam * a j) * |D u j| + lam * a (j + 1) * |D u (j + 1)|
          + lam * a (j - 1) * |D u (j - 1)|) := by
        apply sum_le_sum; intro j _
        rw [diff_step]
        have h0 : 0 ≤ 1 - 2 * lam * a j := sub_nonneg.2 (hcfl j)
        have h1 : 0 ≤ lam * a (j + 1) := mul_nonneg hlam (ha _)
        have h2 : 0 ≤ lam * a (j - 1) := mul_nonneg hlam (ha _)
        calc |(1 - 2 * lam * a j) * D u j + lam * a (j + 1) * D u (j + 1)
              + lam * a (j - 1) * D u (j - 1)|
            ≤ |(1 - 2 * lam * a j) * D u j| + |lam * a (j + 1) * D u (j + 1)|
              + |lam * a (j - 1) * D u (j - 1)| := abs_add_three _ _ _
          _ = _ := by
              rw [abs_mul (1 - 2 * lam * a j), abs_mul (lam * a (j + 1)),
                abs_mul (lam * a (j - 1)), abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
    _ = ∑ j, |D u j| := by
        rw [sum_add_distrib, sum_add_distrib,
          sum_shift' (fun j => lam * a j * |D u j|),
          sum_shift (fun j => lam * a j * |D u j|), ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring

/-- **`L²` stability for any state-dependent coefficients.** -/
theorem nonlinear_l2 {A lam : ℝ} (coef : (ZMod N → ℝ) → ZMod N → ℝ)
    (ha : ∀ u j, 0 ≤ coef u j) (hA : ∀ u j, coef u j ≤ A) (hlam : 0 ≤ lam)
    (hcfl : 2 * lam * A ≤ 1) (u : ZMod N → ℝ) :
    ∑ j, step (coef u) lam u j ^ 2 ≤ ∑ j, u j ^ 2 :=
  l2_stable (ha u) (hA u) hlam hcfl u

/-- The nonlinear step. -/
def nstep (coef : (ZMod N → ℝ) → ZMod N → ℝ) (lam : ℝ) (u : ZMod N → ℝ) : ZMod N → ℝ :=
  step (coef u) lam u

theorem tvd_iter {lam : ℝ} (coef : (ZMod N → ℝ) → ZMod N → ℝ) (ha : ∀ u j, 0 ≤ coef u j)
    (hlam : 0 ≤ lam) (hcfl : ∀ u j, 2 * lam * coef u j ≤ 1) (u : ZMod N → ℝ) (n : ℕ) :
    ∑ j, |D ((nstep coef lam)^[n] u) j| ≤ ∑ j, |D u j| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (tvd (ha _) hlam (hcfl _) _).trans ih

theorem nonlinear_l2_iter {A lam : ℝ} (coef : (ZMod N → ℝ) → ZMod N → ℝ)
    (ha : ∀ u j, 0 ≤ coef u j) (hA : ∀ u j, coef u j ≤ A) (hlam : 0 ≤ lam)
    (hcfl : 2 * lam * A ≤ 1) (u : ZMod N → ℝ) (n : ℕ) :
    ∑ j, (nstep coef lam)^[n] u j ^ 2 ≤ ∑ j, u j ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (nonlinear_l2 coef ha hA hlam hcfl _).trans ih

end FormalPhys.NonlinearTVD
