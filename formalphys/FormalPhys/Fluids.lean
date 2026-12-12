import Mathlib

/-!
# Exact solutions of the incompressible Navier–Stokes equations, and surface curvature

Navier–Stokes (density `ρ`, viscosity `ν`):
`u_t + (u·∇)u = −∇p/ρ + ν Δu`, `∇·u = 0`.

Existence and smoothness of general solutions is an open problem; this file proves that
classical *exact* solutions satisfy the equations, with every partial derivative
established by `HasDerivAt`.

Curvature: for a rotationally symmetric surface `ds² = dr² + g(r)² dθ²` the Gaussian
curvature is `K = −g''/g` (Gauss's Theorema Egregium in geodesic polar coordinates).
-/

open Real

noncomputable section

namespace FormalPhys

/-! ## Plane Poiseuille and Couette flow -/

/-- Plane Poiseuille flow `u(y) = G y (h − y)/(2μ)`: no slip at both walls and
`μ u'' = −G` (pressure gradient `−G` balancing viscosity). -/
theorem poiseuille (G μ h y : ℝ) (hμ : μ ≠ 0) :
    G * 0 * (h - 0) / (2 * μ) = 0 ∧ G * h * (h - h) / (2 * μ) = 0 ∧
    HasDerivAt (fun y => G * y * (h - y) / (2 * μ)) (G * (h - 2 * y) / (2 * μ)) y ∧
    HasDerivAt (fun y => G * (h - 2 * y) / (2 * μ)) (-G / μ) y := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · have := (((hasDerivAt_id y).const_mul G).mul ((hasDerivAt_id y).const_sub h)).div_const
      (2 * μ)
    convert this using 1; simp only [id]; ring
  · have := ((((hasDerivAt_id y).const_mul 2).const_sub h).const_mul G).div_const (2 * μ)
    convert this using 1; field_simp; ring

/-- Plane Couette flow `u(y) = U y/h`: matches the walls `u(0)=0`, `u(h)=U`, and has zero
second derivative (no pressure gradient needed). -/
theorem couette (U h y : ℝ) (hh : h ≠ 0) :
    U * 0 / h = 0 ∧ U * h / h = U ∧ HasDerivAt (fun y => U * y / h) (U / h) y ∧
    HasDerivAt (fun _ : ℝ => U / h) 0 y := by
  refine ⟨by simp, by field_simp, ?_, hasDerivAt_const _ _⟩
  have := ((hasDerivAt_id y).const_mul U).div_const h
  convert this using 1; simp

/-! ## Taylor–Green vortex (exact decaying 2-D solution) -/

/-- Velocity components and pressure of the Taylor–Green vortex. -/
def tgU (ν x y t : ℝ) : ℝ := sin x * cos y * exp (-2 * ν * t)
def tgV (ν x y t : ℝ) : ℝ := -(cos x * sin y) * exp (-2 * ν * t)
def tgP (ρ ν x y t : ℝ) : ℝ := ρ / 4 * (cos (2 * x) + cos (2 * y)) * exp (-2 * ν * t) ^ 2

theorem tg_u_t (ν x y t : ℝ) : HasDerivAt (fun t => tgU ν x y t) (-2 * ν * tgU ν x y t) t := by
  unfold tgU
  have := (((hasDerivAt_id t).const_mul (-2 * ν)).exp).const_mul (sin x * cos y)
  convert this using 1; simp only [id, mul_one]; ring

theorem tg_u_x (ν x y t : ℝ) :
    HasDerivAt (fun x => tgU ν x y t) (cos x * cos y * exp (-2 * ν * t)) x := by
  unfold tgU
  exact ((hasDerivAt_sin x).mul_const (cos y)).mul_const _

theorem tg_u_xx (ν x y t : ℝ) :
    HasDerivAt (fun x => cos x * cos y * exp (-2 * ν * t)) (-tgU ν x y t) x := by
  unfold tgU
  have := ((hasDerivAt_cos x).mul_const (cos y)).mul_const (exp (-2 * ν * t))
  convert this using 1; ring

theorem tg_u_y (ν x y t : ℝ) :
    HasDerivAt (fun y => tgU ν x y t) (-(sin x * sin y) * exp (-2 * ν * t)) y := by
  unfold tgU
  have := ((hasDerivAt_cos y).const_mul (sin x)).mul_const (exp (-2 * ν * t))
  convert this using 1; ring

theorem tg_u_yy (ν x y t : ℝ) :
    HasDerivAt (fun y => -(sin x * sin y) * exp (-2 * ν * t)) (-tgU ν x y t) y := by
  unfold tgU
  have := (((hasDerivAt_sin y).const_mul (sin x)).neg).mul_const (exp (-2 * ν * t))
  convert this using 1; ring

theorem tg_v_y (ν x y t : ℝ) :
    HasDerivAt (fun y => tgV ν x y t) (-(cos x * cos y) * exp (-2 * ν * t)) y := by
  unfold tgV
  have := (((hasDerivAt_sin y).const_mul (cos x)).neg).mul_const (exp (-2 * ν * t))
  convert this using 1

theorem tg_p_x (ρ ν x y t : ℝ) :
    HasDerivAt (fun x => tgP ρ ν x y t)
      (-(ρ / 2) * sin (2 * x) * exp (-2 * ν * t) ^ 2) x := by
  unfold tgP
  have := ((((hasDerivAt_id x).const_mul 2).cos.add_const (cos (2 * y))).const_mul
    (ρ / 4)).mul_const (exp (-2 * ν * t) ^ 2)
  convert this using 1; simp only [id, mul_one]; ring

/-- The Taylor–Green vortex is incompressible: `u_x + v_y = 0`. -/
theorem tg_incompressible (ν x y t : ℝ) :
    cos x * cos y * exp (-2 * ν * t) + -(cos x * cos y) * exp (-2 * ν * t) = 0 := by ring

/-- The Taylor–Green vortex satisfies the `x`-momentum Navier–Stokes equation, with the
partial derivatives given by `tg_u_t`, `tg_u_x`, `tg_u_y`, `tg_u_xx`, `tg_u_yy`, `tg_p_x`. -/
theorem tg_momentum_x (ρ ν x y t : ℝ) (hρ : ρ ≠ 0) :
    (-2 * ν * tgU ν x y t)
      + tgU ν x y t * (cos x * cos y * exp (-2 * ν * t))
      + tgV ν x y t * (-(sin x * sin y) * exp (-2 * ν * t))
    = -((-(ρ / 2) * sin (2 * x) * exp (-2 * ν * t) ^ 2) / ρ)
      + ν * (-tgU ν x y t + -tgU ν x y t) := by
  unfold tgU tgV
  rw [sin_two_mul]
  generalize exp (-2 * ν * t) = E
  field_simp
  have := sin_sq_add_cos_sq y
  linear_combination (2 * sin x * cos x * E ^ 2 * ρ) * this

/-! ## Gaussian curvature of surfaces of revolution -/

/-- Gaussian curvature of `ds² = dr² + g(r)² dθ²`, given `g''`. -/
def gaussK (g g'' : ℝ) : ℝ := -g'' / g

/-- Round sphere of radius `R`: `g = R sin(r/R)` has `K = 1/R²`. -/
theorem sphere_curvature (R r : ℝ) (hR : R ≠ 0) (hs : sin (r / R) ≠ 0) :
    HasDerivAt (fun r => R * sin (r / R)) (cos (r / R)) r ∧
    HasDerivAt (fun r => cos (r / R)) (-(1 / R) * sin (r / R)) r ∧
    gaussK (R * sin (r / R)) (-(1 / R) * sin (r / R)) = 1 / R ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := (((hasDerivAt_id r).div_const R).sin).const_mul R
    convert this using 1; simp only [id]; field_simp
  · have := ((hasDerivAt_id r).div_const R).cos
    convert this using 1; simp only [id]; ring
  · unfold gaussK; field_simp; ring

/-- Euclidean plane: `g = r`, `K = 0`. -/
theorem plane_curvature (r : ℝ) :
    HasDerivAt (fun r : ℝ => r) 1 r ∧ HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 r ∧
    gaussK r 0 = 0 :=
  ⟨hasDerivAt_id r, hasDerivAt_const _ _, by simp [gaussK]⟩

/-- Hyperbolic plane: `g = sinh r`, `K = −1`. -/
theorem hyperbolic_curvature (r : ℝ) (hr : sinh r ≠ 0) :
    HasDerivAt sinh (cosh r) r ∧ HasDerivAt cosh (sinh r) r ∧ gaussK (sinh r) (sinh r) = -1 :=
  ⟨hasDerivAt_sinh r, hasDerivAt_cosh r, by unfold gaussK; field_simp⟩

end FormalPhys
