import FormalPhys.HeatEnergy

/-!
# FTCS stability in every discrete Sobolev norm

`HeatEnergy.lean` proves ℓ² stability of the FTCS heat scheme `S u = u + r Δu` on a periodic
grid for `0 ≤ r ≤ 1/2`. Because `S` is translation invariant it commutes with the forward
difference `∇` (`grad_step`), so the same bound holds for every derivative:

* `seminorm_decay`: `‖∇ᵏ(S u)‖² ≤ ‖∇ᵏu‖²` for every `k` (discrete `Ḣᵏ` seminorms);
* `sobolev_decay`: the discrete Sobolev norm `‖u‖²_{Hᵏ} = Σ_{j ≤ k} ‖∇ʲu‖²` does not increase,
  i.e. `S` has operator norm at most `1` on each `Hᵏ`;
* `sobolev_decay_iter`: hence after any number of steps.
-/

open BigOperators FormalPhys.HeatEnergy

namespace FormalPhys.HeatSobolev

variable {L : ℕ} [NeZero L]

/-- One FTCS step. -/
def step (r : ℝ) (u : ZMod L → ℝ) (i : ZMod L) : ℝ := u i + r * lap u i

/-- `k`-fold forward difference. -/
def gradk : ℕ → (ZMod L → ℝ) → (ZMod L → ℝ)
  | 0, u => u
  | k + 1, u => grad (gradk k u)

/-- **The scheme commutes with differencing.** -/
theorem grad_step (r : ℝ) (u : ZMod L → ℝ) : grad (step r u) = step r (grad u) := by
  funext i
  simp only [grad, step, lap]
  rw [show i + 1 - 1 = i by ring, show i - 1 + 1 = i by ring]
  ring_nf

theorem gradk_step (r : ℝ) (k : ℕ) (u : ZMod L → ℝ) :
    gradk k (step r u) = step r (gradk k u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gradk, ih, grad_step]

/-- The discrete `Ḣᵏ` seminorm squared. -/
def semi (k : ℕ) (u : ZMod L → ℝ) : ℝ := ∑ i, gradk k u i ^ 2

/-- **Each seminorm decays.** -/
theorem seminorm_decay (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (k : ℕ) (u : ZMod L → ℝ) :
    semi k (step r u) ≤ semi k u := by
  simp only [semi, gradk_step]
  exact energy_decay (gradk k u) r hr0 hr

/-- The discrete Sobolev norm squared `Σ_{j ≤ k} ‖∇ʲu‖²`. -/
def sobolev (k : ℕ) (u : ZMod L → ℝ) : ℝ := ∑ j in Finset.range (k + 1), semi j u

/-- **`Hᵏ` stability:** the FTCS step does not increase any discrete Sobolev norm. -/
theorem sobolev_decay (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (k : ℕ) (u : ZMod L → ℝ) :
    sobolev k (step r u) ≤ sobolev k u :=
  Finset.sum_le_sum fun j _ => seminorm_decay r hr0 hr j u

/-- ... after any number of steps. -/
theorem sobolev_decay_iter (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (k n : ℕ) (u : ZMod L → ℝ) :
    sobolev k ((step r)^[n] u) ≤ sobolev k u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (sobolev_decay r hr0 hr k _).trans ih

end FormalPhys.HeatSobolev
