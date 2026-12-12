import Mathlib

/-!
# Discrete `H¹` stability of the variable-coefficient diffusion scheme

On the periodic grid `ZMod N`, with forward difference `(Du)_j = u_{j+1} − u_j` and
conductivities `a_j ≥ 0` on the cell faces, the conservative scheme for
`u_t = (a u_x)_x` is `u ↦ u − λ L u` with `L = Dᵀ a D`:
`(Lu)_j = a_{j−1}(u_j − u_{j−1}) − a_j(u_{j+1} − u_j)`.

* `sbp`: summation by parts `Σ f · Dᵀw = Σ Df · w` on the periodic grid;
* `pairing`, `L_symm`: `Σ f · Lg = Σ a · Df · Dg`, so `L` is symmetric and positive;
* `energy` `E(u) = Σ a_j (u_{j+1} − u_j)²` is the discrete `H¹` (Dirichlet) energy;
* `quad_bound`: `Σ v · Lv ≤ 4 A Σ v²` when `a ≤ A`;
* `energy_step`: the exact identity `E(u − λLu) = E(u) − 2λ‖Lu‖² + λ² ⟨Lu, L(Lu)⟩`;
* `energy_decay`: **the `H¹` energy is non-increasing** under the CFL condition
  `2λA ≤ 1`, the same condition as the maximum principle in `VariableScheme.lean`.
* `energy_decay_iter`: hence for every number of steps.
-/

open Finset

namespace FormalPhys.VariableSobolev

variable {N : ℕ} [NeZero N]

/-- Forward difference. -/
def D (u : ZMod N → ℝ) (j : ZMod N) : ℝ := u (j + 1) - u j

/-- Its transpose. -/
def Dt (w : ZMod N → ℝ) (j : ZMod N) : ℝ := w (j - 1) - w j

/-- The variable-coefficient diffusion operator `L = Dᵀ a D`. -/
def L (a u : ZMod N → ℝ) (j : ZMod N) : ℝ := Dt (fun i => a i * D u i) j

/-- One step of the scheme. -/
def step (a : ZMod N → ℝ) (lam : ℝ) (u : ZMod N → ℝ) (j : ZMod N) : ℝ := u j - lam * L a u j

/-- The discrete `H¹` energy. -/
def energy (a u : ZMod N → ℝ) : ℝ := ∑ j, a j * D u j ^ 2

lemma sum_shift (f : ZMod N → ℝ) : ∑ j, f (j - 1) = ∑ j, f j :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)

lemma sum_shift' (f : ZMod N → ℝ) : ∑ j, f (j + 1) = ∑ j, f j :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

/-- Summation by parts on the periodic grid. -/
theorem sbp (f w : ZMod N → ℝ) : ∑ j, f j * Dt w j = ∑ j, D f j * w j := by
  have h : ∑ j, f j * w (j - 1) = ∑ j, f (j + 1) * w j := by
    rw [← sum_shift' (fun j => f j * w (j - 1))]; simp
  simp only [Dt, D, mul_sub, sub_mul, sum_sub_distrib, h]

theorem pairing (a f g : ZMod N → ℝ) : ∑ j, f j * L a g j = ∑ j, a j * D f j * D g j := by
  unfold L; rw [sbp]; congr 1; funext j; ring

theorem L_symm (a f g : ZMod N → ℝ) : ∑ j, f j * L a g j = ∑ j, L a f j * g j := by
  rw [pairing]
  have := pairing a g f
  rw [show ∑ j, L a f j * g j = ∑ j, g j * L a f j by congr 1; funext j; ring, this]
  congr 1; funext j; ring

theorem energy_eq (a u : ZMod N → ℝ) : energy a u = ∑ j, u j * L a u j := by
  rw [pairing, energy]; congr 1; funext j; ring

omit [NeZero N] in
theorem L_step (a : ZMod N → ℝ) (lam : ℝ) (u : ZMod N → ℝ) (j : ZMod N) :
    L a (step a lam u) j = L a u j - lam * L a (L a u) j := by
  simp only [L, Dt, D, step]; ring

/-- `Σ v · Lv ≤ 4A Σ v²`. -/
theorem quad_bound {a : ZMod N → ℝ} {A : ℝ} (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A)
    (v : ZMod N → ℝ) : ∑ j, v j * L a v j ≤ 4 * A * ∑ j, v j ^ 2 := by
  rw [pairing]
  calc ∑ j, a j * D v j * D v j ≤ ∑ j, A * (2 * v (j + 1) ^ 2 + 2 * v j ^ 2) := by
        apply sum_le_sum; intro j _
        have h1 : D v j * D v j ≤ 2 * v (j + 1) ^ 2 + 2 * v j ^ 2 := by
          unfold D; nlinarith [sq_nonneg (v (j + 1) + v j)]
        calc a j * D v j * D v j = a j * (D v j * D v j) := by ring
          _ ≤ a j * (2 * v (j + 1) ^ 2 + 2 * v j ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (ha j)
          _ ≤ A * (2 * v (j + 1) ^ 2 + 2 * v j ^ 2) :=
              mul_le_mul_of_nonneg_right (hA j) (by positivity)
    _ = 4 * A * ∑ j, v j ^ 2 := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
          sum_shift' (fun j => v j ^ 2)]; ring

/-- The exact energy identity for one step. -/
theorem energy_step (a : ZMod N → ℝ) (lam : ℝ) (u : ZMod N → ℝ) :
    energy a (step a lam u) = energy a u - 2 * lam * ∑ j, L a u j ^ 2
      + lam ^ 2 * ∑ j, L a u j * L a (L a u) j := by
  rw [energy_eq, energy_eq]
  have hs : ∑ j, u j * L a (L a u) j = ∑ j, L a u j ^ 2 := by
    rw [L_symm]; congr 1; funext j; ring
  have : ∀ j, step a lam u j * L a (step a lam u) j =
      u j * L a u j - lam * (u j * L a (L a u) j) - lam * L a u j ^ 2
        + lam ^ 2 * (L a u j * L a (L a u) j) := by
    intro j; rw [L_step]; unfold step; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
  ring

/-- **Discrete `H¹` stability** under the CFL condition `2λA ≤ 1`. -/
theorem energy_decay {a : ZMod N → ℝ} {A lam : ℝ} (ha : ∀ j, 0 ≤ a j) (hA : ∀ j, a j ≤ A)
    (hlam : 0 ≤ lam) (hcfl : 2 * lam * A ≤ 1) (u : ZMod N → ℝ) :
    energy a (step a lam u) ≤ energy a u := by
  rw [energy_step]
  have hq := quad_bound ha hA (L a u)
  have hS : 0 ≤ ∑ j, L a u j ^ 2 := sum_nonneg (fun j _ => sq_nonneg _)
  have h2 : lam ^ 2 * ∑ j, L a u j * L a (L a u) j ≤ lam ^ 2 * (4 * A * ∑ j, L a u j ^ 2) :=
    mul_le_mul_of_nonneg_left hq (sq_nonneg lam)
  nlinarith [mul_nonneg hlam hS, mul_nonneg (mul_nonneg hlam hS) (sub_nonneg.2 hcfl)]

theorem energy_decay_iter {a : ZMod N → ℝ} {A lam : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hA : ∀ j, a j ≤ A) (hlam : 0 ≤ lam) (hcfl : 2 * lam * A ≤ 1) (u : ZMod N → ℝ) (n : ℕ) :
    energy a ((step a lam)^[n] u) ≤ energy a u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (energy_decay ha hA hlam hcfl _).trans ih

end FormalPhys.VariableSobolev
