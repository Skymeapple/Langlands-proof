/-
Particle mechanics: free fall, the harmonic oscillator, energy conservation, and
conservation of angular momentum under a central force.
-/
import Mathlib

open Real

noncomputable section

namespace FormalPhys

/-! ## Uniform gravity -/

/-- x(t) = x₀ + v₀ t − g t²/2 has velocity v₀ − g t and acceleration −g. -/
theorem free_fall (x0 v0 g t : ℝ) :
    HasDerivAt (fun t => x0 + v0 * t - g * t ^ 2 / 2) (v0 - g * t) t ∧
      HasDerivAt (fun t => v0 - g * t) (-g) t := by
  constructor
  · have := (((hasDerivAt_id t).const_mul v0).const_add x0).sub (((hasDerivAt_pow 2 t).const_mul g).div_const 2)
    convert this using 1; simp; ring
  · have := ((hasDerivAt_id t).const_mul g).const_sub v0
    convert this using 1; simp

/-! ## Harmonic oscillator x'' = −ω² x -/

def oscX (A B ω t : ℝ) : ℝ := A * cos (ω * t) + B * sin (ω * t)
def oscV (A B ω t : ℝ) : ℝ := -A * ω * sin (ω * t) + B * ω * cos (ω * t)

theorem osc_hasDerivAt_x (A B ω t : ℝ) : HasDerivAt (oscX A B ω) (oscV A B ω t) t := by
  have h := (hasDerivAt_id t).const_mul ω
  have := ((h.cos).const_mul A).add ((h.sin).const_mul B)
  convert this using 1
  simp [oscV]; ring

theorem osc_hasDerivAt_v (A B ω t : ℝ) :
    HasDerivAt (oscV A B ω) (-ω ^ 2 * oscX A B ω t) t := by
  have h := (hasDerivAt_id t).const_mul ω
  have := ((h.sin).const_mul (-A * ω)).add ((h.cos).const_mul (B * ω))
  convert this using 1
  simp [oscX]; ring

/-- The closed form solves Newton's law for a linear spring: x'' = −ω² x. -/
theorem osc_solves (A B ω t : ℝ) :
    ∃ v a, HasDerivAt (oscX A B ω) v t ∧ HasDerivAt (oscV A B ω) a t ∧ v = oscV A B ω t ∧
      a = -ω ^ 2 * oscX A B ω t :=
  ⟨_, _, osc_hasDerivAt_x A B ω t, osc_hasDerivAt_v A B ω t, rfl, rfl⟩

/-- Energy v² + ω² x² is constant along the motion, equal to ω²(A² + B²). -/
theorem osc_energy (A B ω t : ℝ) :
    oscV A B ω t ^ 2 + ω ^ 2 * oscX A B ω t ^ 2 = ω ^ 2 * (A ^ 2 + B ^ 2) := by
  have := sin_sq_add_cos_sq (ω * t)
  simp only [oscV, oscX]
  linear_combination ω ^ 2 * (A ^ 2 + B ^ 2) * this

/-- Energy conservation for any trajectory of m x'' = −k x: the derivative of
½ m v² + ½ k x² vanishes. -/
theorem spring_energy_conserved (m k : ℝ) (x v : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-(k / m) * x t) t) (hm : m ≠ 0) :
    HasDerivAt (fun t => m * v t ^ 2 / 2 + k * x t ^ 2 / 2) 0 t := by
  have := (((hv.pow 2).const_mul m).div_const 2).add (((hx.pow 2).const_mul k).div_const 2)
  convert this using 1
  field_simp
  ring

/-- Damping dissipates energy: for m x'' = −k x − c x', dE/dt = −c v² ≤ 0. -/
theorem damped_energy_rate (m k c : ℝ) (x v : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v ((-k * x t - c * v t) / m) t) (hm : m ≠ 0) :
    HasDerivAt (fun t => m * v t ^ 2 / 2 + k * x t ^ 2 / 2) (-c * v t ^ 2) t := by
  have := (((hv.pow 2).const_mul m).div_const 2).add (((hx.pow 2).const_mul k).div_const 2)
  convert this using 1
  field_simp
  ring

/-! ## Central forces -/

/-- In the plane, if the acceleration is parallel to the position (a = f r), the
angular momentum x v_y − y v_x is conserved (Kepler's second law). -/
theorem angular_momentum_conserved (x y vx vy f : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx (f t * x t) t) (hvy : HasDerivAt vy (f t * y t) t) :
    HasDerivAt (fun t => x t * vy t - y t * vx t) 0 t := by
  have := (hx.mul hvy).sub (hy.mul hvx)
  convert this using 1
  ring

end FormalPhys

end
