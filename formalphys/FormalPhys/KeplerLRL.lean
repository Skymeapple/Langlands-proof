import Mathlib

/-!
# The Kepler problem's hidden symmetry: the Laplace–Runge–Lenz vector

Planar motion in the attractive inverse-square field `a = −k r/|r|³`. Besides the energy
and the angular momentum `L = x v_y − y v_x`, the **Laplace–Runge–Lenz vector**

  `A = (v_y L − k x/|r|,  −v_x L − k y/|r|)`

is conserved along every trajectory. This extra conserved vector (the generator of a
hidden `SO(4)` symmetry) is why bound Kepler orbits close — and, quantum mechanically, the
origin of the `l`-degeneracy of the hydrogen levels in `Hydrogen`.
-/

open Real

noncomputable section

namespace FormalPhys.KeplerLRL

variable (k : ℝ) (x y vx vy : ℝ → ℝ) (t : ℝ)

/-- Radius `|r| = √(x² + y²)` along the trajectory. -/
def R (t : ℝ) : ℝ := √(x t ^ 2 + y t ^ 2)

theorem R_deriv (hS : 0 < x t ^ 2 + y t ^ 2)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t) :
    HasDerivAt (R x y) ((x t * vx t + y t * vy t) / R x y t) t := by
  have h := ((hx.pow 2).add (hy.pow 2)).sqrt hS.ne'
  convert h using 1
  simp only [R]; push_cast; field_simp; ring

/-- Angular momentum conservation (central force). -/
theorem L_conserved (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx (-k * x t / R x y t ^ 3) t)
    (hvy : HasDerivAt vy (-k * y t / R x y t ^ 3) t) :
    HasDerivAt (fun t => x t * vy t - y t * vx t) 0 t := by
  have := (hx.mul hvy).sub (hy.mul hvx)
  convert this using 1; ring

/-- **Conservation of the Laplace–Runge–Lenz vector** (x-component; the y-component is
the same statement after the rotation `(x, y) ↦ (y, −x)`). -/
theorem lrl_x_conserved (hS : 0 < x t ^ 2 + y t ^ 2)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx (-k * x t / R x y t ^ 3) t)
    (hvy : HasDerivAt vy (-k * y t / R x y t ^ 3) t) :
    HasDerivAt (fun t => vy t * (x t * vy t - y t * vx t) - k * x t / R x y t) 0 t := by
  have hR := R_deriv x y vx vy t hS hx hy
  have hRpos : 0 < R x y t := Real.sqrt_pos.mpr hS
  have hR2 : R x y t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt hS.le
  have hL := L_conserved k x y vx vy t hx hy hvx hvy
  have := (hvy.mul hL).sub ((hx.const_mul k).div hR hRpos.ne')
  convert this using 1
  field_simp
  linear_combination (k * vx t * R x y t ^ 3) * hR2

theorem lrl_y_conserved (hS : 0 < x t ^ 2 + y t ^ 2)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx (-k * x t / R x y t ^ 3) t)
    (hvy : HasDerivAt vy (-k * y t / R x y t ^ 3) t) :
    HasDerivAt (fun t => -vx t * (x t * vy t - y t * vx t) - k * y t / R x y t) 0 t := by
  have hR := R_deriv x y vx vy t hS hx hy
  have hRpos : 0 < R x y t := Real.sqrt_pos.mpr hS
  have hR2 : R x y t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt hS.le
  have hL := L_conserved k x y vx vy t hx hy hvx hvy
  have := ((hvx.neg).mul hL).sub ((hy.const_mul k).div hR hRpos.ne')
  convert this using 1
  field_simp
  linear_combination (k * vy t * R x y t ^ 3) * hR2

end FormalPhys.KeplerLRL
