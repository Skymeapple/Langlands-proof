import Mathlib

/-!
# Stability of variable-coefficient and nonlinear diffusion schemes

The conservative FTCS scheme for `u_t = (a(x) u_x)_x` on the grid `ℤ` is

  `u'_j = u_j + r (a_{j+½} (u_{j+1} − u_j) − a_{j−½} (u_j − u_{j−1}))`,

with interface coefficients `a j = a_{j+½} ∈ [0, A]` and `r = Δt/Δx²`. Under the CFL-type
condition `2 r A ≤ 1` each new value is a convex combination of three old ones (`convex_form`,
`weights_nonneg`), which gives

* `max_principle`: `|u_j| ≤ M` for all `j` implies `|u'_j| ≤ M` (stability in the max norm);
* `max_principle_iter`: the same after any number of steps;
* `monotone_step`: the scheme preserves order (`u ≤ v ⇒ u' ≤ v'`);
* `bounds_preserved`: `m ≤ u ≤ M` is preserved (discrete minimum/maximum principle).

Because the bound only uses the convex-combination structure at each step, it holds for
**nonlinear** diffusion `u_t = (D(u) u_x)_x` with `a_{j+½} = D((u_j + u_{j+1})/2)` and
`0 ≤ D ≤ A` (`nonlinear_max_principle`), where the coefficients change with the solution.
-/

namespace FormalPhys.VariableScheme

/-- One step of the conservative variable-coefficient scheme. -/
def step (r : ℝ) (a : ℤ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j + r * (a j * (u (j + 1) - u j) - a (j - 1) * (u j - u (j - 1)))

/-- The scheme as a three-point weighted average. -/
theorem convex_form (r : ℝ) (a u : ℤ → ℝ) (j : ℤ) :
    step r a u j = r * a (j - 1) * u (j - 1) + (1 - r * (a j + a (j - 1))) * u j +
      r * a j * u (j + 1) := by
  unfold step; ring

variable {r A : ℝ} {a : ℤ → ℝ}

theorem weights_nonneg (hr : 0 ≤ r) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ A) (hcfl : 2 * r * A ≤ 1)
    (j : ℤ) : 0 ≤ r * a (j - 1) ∧ 0 ≤ 1 - r * (a j + a (j - 1)) ∧ 0 ≤ r * a j := by
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := ha (j - 1)
  refine ⟨mul_nonneg hr h3, ?_, mul_nonneg hr h1⟩
  nlinarith

/-- Order preservation. -/
theorem monotone_step (hr : 0 ≤ r) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ A) (hcfl : 2 * r * A ≤ 1)
    {u v : ℤ → ℝ} (huv : ∀ j, u j ≤ v j) (j : ℤ) : step r a u j ≤ step r a v j := by
  obtain ⟨w1, w2, w3⟩ := weights_nonneg hr ha hcfl j
  rw [convex_form, convex_form]
  have := huv (j - 1); have := huv j; have := huv (j + 1)
  have := mul_le_mul_of_nonneg_left (huv (j - 1)) w1
  have := mul_le_mul_of_nonneg_left (huv j) w2
  have := mul_le_mul_of_nonneg_left (huv (j + 1)) w3
  linarith

/-- Discrete minimum and maximum principle. -/
theorem bounds_preserved (hr : 0 ≤ r) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ A) (hcfl : 2 * r * A ≤ 1)
    {u : ℤ → ℝ} {m M : ℝ} (hu : ∀ j, m ≤ u j ∧ u j ≤ M) (j : ℤ) :
    m ≤ step r a u j ∧ step r a u j ≤ M := by
  have hlo := monotone_step hr ha hcfl (u := fun _ => m) (v := u) (fun j => (hu j).1) j
  have hhi := monotone_step hr ha hcfl (u := u) (v := fun _ => M) (fun j => (hu j).2) j
  have c : ∀ c : ℝ, step r a (fun _ => c) j = c := fun c => by unfold step; ring
  rw [c] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Max-norm stability** of one step. -/
theorem max_principle (hr : 0 ≤ r) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ A) (hcfl : 2 * r * A ≤ 1)
    {u : ℤ → ℝ} {M : ℝ} (hu : ∀ j, |u j| ≤ M) (j : ℤ) : |step r a u j| ≤ M := by
  have := bounds_preserved hr ha hcfl (m := -M) (M := M) (fun j => abs_le.1 (hu j)) j
  exact abs_le.2 this

/-- Max-norm stability for any number of steps, with coefficients that may change from step
to step. -/
theorem max_principle_iter (hr : 0 ≤ r) (as : ℕ → ℤ → ℝ)
    (ha : ∀ n j, 0 ≤ as n j ∧ as n j ≤ A) (hcfl : 2 * r * A ≤ 1)
    (u : ℕ → ℤ → ℝ) (hstep : ∀ n, u (n + 1) = step r (as n) (u n)) {M : ℝ}
    (h0 : ∀ j, |u 0 j| ≤ M) (n : ℕ) (j : ℤ) : |u n j| ≤ M := by
  induction n generalizing j with
  | zero => exact h0 j
  | succ n ih => rw [hstep]; exact max_principle hr (ha n) hcfl ih j

/-- The coefficients of nonlinear diffusion `u_t = (D(u) u_x)_x`. -/
noncomputable def nlCoeff (D : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ := D ((u j + u (j + 1)) / 2)

/-- **Nonlinear diffusion is max-norm stable** under `2 r sup D ≤ 1`. -/
theorem nonlinear_max_principle (hr : 0 ≤ r) (D : ℝ → ℝ) (hD : ∀ s, 0 ≤ D s ∧ D s ≤ A)
    (hcfl : 2 * r * A ≤ 1) (u : ℕ → ℤ → ℝ)
    (hstep : ∀ n, u (n + 1) = step r (nlCoeff D (u n)) (u n)) {M : ℝ}
    (h0 : ∀ j, |u 0 j| ≤ M) (n : ℕ) (j : ℤ) : |u n j| ≤ M :=
  max_principle_iter hr (fun n => nlCoeff D (u n)) (fun _ _ => hD _) hcfl u hstep h0 n j

/-- The scheme conserves the total mass `Σ u_j` over a window whose boundary fluxes vanish:
`Σ_{j=p}^{q} (u'_j − u_j) = r (F_q − F_{p−1})` with flux `F_j = a_j (u_{j+1} − u_j)`. -/
theorem conservation (r : ℝ) (a u : ℤ → ℝ) (p : ℤ) (n : ℕ) :
    ∑ i in Finset.range n, (step r a u (p + i) - u (p + i)) =
      r * (a (p + n - 1) * (u (p + n) - u (p + n - 1)) - a (p - 1) * (u p - u (p - 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold step
    push_cast
    have e2 : p + ((n : ℤ) + 1) - 1 = p + n := by ring
    rw [e2]
    simp only [show p + (n : ℤ) + 1 = p + ((n : ℤ) + 1) by ring]
    ring_nf

end FormalPhys.VariableScheme
