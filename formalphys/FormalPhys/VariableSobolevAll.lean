import FormalPhys.VariableSobolev

/-!
# Stability of the variable-coefficient diffusion scheme in every discrete Sobolev norm

Continuing `VariableSobolev.lean` (`u ↦ u − λLu`, `L = Dᵀ a D`, `0 ≤ a ≤ A`, CFL
`2λA ≤ 1`):

* `Dt_bound`: `Σ (Dᵀv)² ≤ 4 Σ v²`;
* `L_sq_bound`: `Σ (Lw)² ≤ 4A Σ w·Lw`;
* `l2_stable`: the scheme is `L²`-stable, `Σ (u − λLu)² ≤ Σ u²`;
* `L_comm`: the scheme commutes with `L`, hence with every power `Lᵏ` (`Lpow_comm`);
* `sobolev_stable`: **every seminorm `‖Lᵏ u‖` (the discrete `H^{2k}` seminorm of the
  variable-coefficient operator) is non-increasing**, and so is every
  `⟨Lᵏu, L^{k+1}u⟩` (the odd orders `H^{2k+1}`, `sobolev_stable_odd`);
* `sobolev_stable_iter`: for every number of steps.
-/

open Finset

namespace FormalPhys.VariableSobolevAll

open FormalPhys.VariableSobolev

variable {N : ℕ} [NeZero N]

theorem Dt_bound (v : ZMod N → ℝ) : ∑ j, Dt v j ^ 2 ≤ 4 * ∑ j, v j ^ 2 := by
  calc ∑ j, Dt v j ^ 2 ≤ ∑ j, (2 * v (j - 1) ^ 2 + 2 * v j ^ 2) := by
        apply sum_le_sum; intro j _
        unfold Dt; nlinarith [sq_nonneg (v (j - 1) + v j)]
    _ = 4 * ∑ j, v j ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_shift (fun j => v j ^ 2)]; ring

theorem L_sq_bound {a : ZMod N → ℝ} {A : ℝ} (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A)
    (w : ZMod N → ℝ) : ∑ j, L a w j ^ 2 ≤ 4 * A * ∑ j, w j * L a w j := by
  rw [pairing]
  calc ∑ j, L a w j ^ 2 ≤ 4 * ∑ j, (a j * D w j) ^ 2 := Dt_bound _
    _ ≤ 4 * ∑ j, A * (a j * D w j * D w j) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum; intro j _
        have h := mul_le_mul_of_nonneg_right (hA j) (mul_nonneg (ha j) (mul_self_nonneg (D w j)))
        nlinarith
    _ = 4 * A * ∑ j, a j * D w j * D w j := by rw [← mul_sum]; ring

lemma quad_nonneg {a : ZMod N → ℝ} (ha : ∀ j, 0 ≤ a j) (w : ZMod N → ℝ) :
    0 ≤ ∑ j, w j * L a w j := by
  rw [pairing]
  exact sum_nonneg fun j _ => by
    have := mul_nonneg (ha j) (mul_self_nonneg (D w j)); nlinarith

/-- **`L²` stability.** -/
theorem l2_stable {a : ZMod N → ℝ} {A lam : ℝ} (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A)
    (hlam : 0 ≤ lam) (hcfl : 2 * lam * A ≤ 1) (u : ZMod N → ℝ) :
    ∑ j, step a lam u j ^ 2 ≤ ∑ j, u j ^ 2 := by
  have hexp : ∑ j, step a lam u j ^ 2 =
      ∑ j, u j ^ 2 - 2 * lam * ∑ j, u j * L a u j + lam ^ 2 * ∑ j, L a u j ^ 2 := by
    have e : ∀ j, step a lam u j ^ 2 =
        u j ^ 2 - 2 * lam * (u j * L a u j) + lam ^ 2 * L a u j ^ 2 := by
      intro j; unfold step; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexp]
  have hS := quad_nonneg ha u
  have hL := L_sq_bound ha hA u
  have h2 : lam ^ 2 * ∑ j, L a u j ^ 2 ≤ lam ^ 2 * (4 * A * ∑ j, u j * L a u j) :=
    mul_le_mul_of_nonneg_left hL (sq_nonneg lam)
  nlinarith [mul_nonneg (mul_nonneg hlam hS) (sub_nonneg.2 hcfl)]

omit [NeZero N] in
/-- The scheme commutes with `L`. -/
theorem L_comm (a : ZMod N → ℝ) (lam : ℝ) (u : ZMod N → ℝ) :
    L a (step a lam u) = step a lam (L a u) := by
  funext j; rw [L_step]; rfl

omit [NeZero N] in
theorem Lpow_comm (a : ZMod N → ℝ) (lam : ℝ) (k : ℕ) (u : ZMod N → ℝ) :
    (L a)^[k] (step a lam u) = step a lam ((L a)^[k] u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, L_comm, ih]

/-- **Stability in every even-order seminorm `‖Lᵏ u‖`.** -/
theorem sobolev_stable {a : ZMod N → ℝ} {A lam : ℝ} (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A)
    (hlam : 0 ≤ lam) (hcfl : 2 * lam * A ≤ 1) (k : ℕ) (u : ZMod N → ℝ) :
    ∑ j, (L a)^[k] (step a lam u) j ^ 2 ≤ ∑ j, (L a)^[k] u j ^ 2 := by
  rw [Lpow_comm]; exact l2_stable ha hA hlam hcfl _

/-- **Stability in every odd-order energy `⟨Lᵏu, L^{k+1}u⟩`.** -/
theorem sobolev_stable_odd {a : ZMod N → ℝ} {A lam : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hA : ∀ j, a j ≤ A) (hlam : 0 ≤ lam) (hcfl : 2 * lam * A ≤ 1) (k : ℕ) (u : ZMod N → ℝ) :
    energy a ((L a)^[k] (step a lam u)) ≤ energy a ((L a)^[k] u) := by
  rw [Lpow_comm]; exact energy_decay ha hA hlam hcfl _

theorem sobolev_stable_iter {a : ZMod N → ℝ} {A lam : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hA : ∀ j, a j ≤ A) (hlam : 0 ≤ lam) (hcfl : 2 * lam * A ≤ 1) (k n : ℕ) (u : ZMod N → ℝ) :
    ∑ j, (L a)^[k] ((step a lam)^[n] u) j ^ 2 ≤ ∑ j, (L a)^[k] u j ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (sobolev_stable ha hA hlam hcfl k _).trans ih

end FormalPhys.VariableSobolevAll
