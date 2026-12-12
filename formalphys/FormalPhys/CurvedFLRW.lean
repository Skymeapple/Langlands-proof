import Mathlib

/-!
# Cosmology with spatial curvature: closed, flat and open dust universes

In conformal time `η` (`dt = a dη`) the Friedmann equation for pressureless matter
(`ρ a³ = const`) reads `(a')² = C a − k a²`, with curvature `k ∈ {+1, 0, −1}`.
We verify the classical exact solutions:

* **closed** (`k = +1`): the cycloid `a = A(1 − cos η)`, `t = A(η − sin η)`, with
  `C = 2A`; it expands to the maximum `a = 2A` at `η = π` and **recollapses** to
  `a = 0` (big crunch) at `η = 2π`, i.e. at cosmic time `t = 2πA`;
* **flat** (`k = 0`): `a = A η²/2`;
* **open** (`k = −1`): `a = A(cosh η − 1)`, which expands forever.
-/

open Real

noncomputable section

namespace FormalPhys.CurvedFLRW

/-- Closed universe scale factor and cosmic time. -/
def aC (A η : ℝ) : ℝ := A * (1 - cos η)
def tC (A η : ℝ) : ℝ := A * (η - sin η)

theorem aC_deriv (A η : ℝ) : HasDerivAt (aC A) (A * sin η) η := by
  have := ((hasDerivAt_const η (1:ℝ)).sub (hasDerivAt_cos η)).const_mul A
  convert this using 1; simp

/-- Conformal time: `dt/dη = a`. -/
theorem tC_deriv (A η : ℝ) : HasDerivAt (tC A) (aC A η) η := by
  have := ((hasDerivAt_id η).sub (hasDerivAt_sin η)).const_mul A
  convert this using 1

/-- **Closed Friedmann equation** `(a')² = 2A a − a²` (`k = +1`). -/
theorem closed_friedmann (A η : ℝ) : (A * sin η) ^ 2 = 2 * A * aC A η - aC A η ^ 2 := by
  have := sin_sq_add_cos_sq η
  simp only [aC]; linear_combination A ^ 2 * this

theorem closed_max (A : ℝ) : aC A π = 2 * A := by simp [aC]; ring
theorem closed_max_is_max (A η : ℝ) (hA : 0 ≤ A) : aC A η ≤ aC A π := by
  rw [closed_max]; simp only [aC]; nlinarith [neg_one_le_cos η]
theorem big_crunch (A : ℝ) : aC A (2 * π) = 0 ∧ tC A (2 * π) = 2 * π * A := by
  simp [aC, tC]; ring

/-- Flat dust universe `a = A η²/2`, `k = 0`. -/
theorem flat_friedmann (A η : ℝ) :
    HasDerivAt (fun η => A * η ^ 2 / 2) (A * η) η ∧ (A * η) ^ 2 = 2 * A * (A * η ^ 2 / 2) := by
  constructor
  · have := ((hasDerivAt_pow 2 η).const_mul A).div_const 2
    convert this using 1; push_cast; ring
  · ring

/-- Open universe `a = A(cosh η − 1)`. -/
def aO (A η : ℝ) : ℝ := A * (cosh η - 1)

theorem aO_deriv (A η : ℝ) : HasDerivAt (aO A) (A * sinh η) η := by
  have := ((hasDerivAt_cosh η).sub (hasDerivAt_const η (1:ℝ))).const_mul A
  convert this using 1; simp

/-- **Open Friedmann equation** `(a')² = 2A a + a²` (`k = −1`). -/
theorem open_friedmann (A η : ℝ) : (A * sinh η) ^ 2 = 2 * A * aO A η + aO A η ^ 2 := by
  have := cosh_sq_sub_sinh_sq η
  simp only [aO]; linear_combination (-A ^ 2) * this

/-- The open universe never recollapses: `a` is strictly increasing for `η > 0`. -/
theorem open_expands (A : ℝ) (hA : 0 < A) : StrictMonoOn (aO A) (Set.Ici 0) := by
  intro x hx y _ hxy
  simp only [aO]
  have : cosh x < cosh y := by
    rw [cosh_lt_cosh, abs_of_nonneg (Set.mem_Ici.mp hx), abs_of_nonneg (by
      have := Set.mem_Ici.mp hx; linarith)]
    exact hxy
  nlinarith

end FormalPhys.CurvedFLRW
