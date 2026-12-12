import Mathlib

/-!
# Beyond classical continuum: relativity, quantum mechanics, nonlinear dynamics, EM

Units with `c = 1`, `ħ = 1`, `m = 1` where noted.
-/

open Real

noncomputable section

namespace FormalPhys

/-! ## Special relativity -/

/-- A Lorentz boost preserves the spacetime interval `t² − x²`. -/
theorem lorentz_interval (γ β t x : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * (t - β * x)) ^ 2 - (γ * (x - β * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * hγ

/-- Relativistic velocity addition never exceeds the speed of light. -/
theorem velocity_addition_subluminal (u v : ℝ) (hu : |u| < 1) (hv : |v| < 1) :
    |(u + v) / (1 + u * v)| < 1 := by
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  obtain ⟨hv1, hv2⟩ := abs_lt.mp hv
  have h : 0 < 1 + u * v := by nlinarith
  rw [abs_div, abs_of_pos h, div_lt_one h, abs_lt]
  constructor <;> nlinarith

/-- Energy–momentum relation `E² − p² = m²` for `E = γm`, `p = γmv`. -/
theorem energy_momentum (γ m v : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) :
    (γ * m) ^ 2 - (γ * m * v) ^ 2 = m ^ 2 := by
  linear_combination m ^ 2 * hγ

/-- Time dilation: a moving clock's elapsed proper time is at most the coordinate time. -/
theorem time_dilation (γ v τ : ℝ) (hγ : γ ^ 2 * (1 - v ^ 2) = 1) (hγp : 0 < γ) (hτ : 0 ≤ τ) :
    τ ≤ γ * τ := by
  have : 1 ≤ γ := by nlinarith [sq_nonneg v]
  nlinarith

/-! ## Quantum mechanics -/

/-- Particle in a box: `ψₙ(x) = sin(nπx/L)` vanishes at both walls and satisfies
`−ψ'' = (nπ/L)² ψ` (energy `Eₙ ∝ n²`). -/
theorem box_eigenstate (n : ℕ) (L x : ℝ) (hL : L ≠ 0) :
    sin (n * π / L * 0) = 0 ∧ sin (n * π / L * L) = 0 ∧
    HasDerivAt (fun x => sin (n * π / L * x)) (n * π / L * cos (n * π / L * x)) x ∧
    HasDerivAt (fun x => n * π / L * cos (n * π / L * x))
      (-((n * π / L) ^ 2) * sin (n * π / L * x)) x := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hL]; exact sin_nat_mul_pi n
  · have := ((hasDerivAt_id x).const_mul (n * π / L)).sin
    convert this using 1; simp only [id, mul_one]; ring
  · have := (((hasDerivAt_id x).const_mul (n * π / L)).cos).const_mul (n * π / L)
    convert this using 1; simp only [id, mul_one]; ring

/-- Harmonic-oscillator ground state: `ψ = e^{−x²/2}` satisfies
`−ψ''/2 + x²ψ/2 = ψ/2`, i.e. energy `ħω/2`. -/
theorem qho_ground_state (x : ℝ) :
    HasDerivAt (fun x => exp (-x ^ 2 / 2)) (-x * exp (-x ^ 2 / 2)) x ∧
    HasDerivAt (fun x => -x * exp (-x ^ 2 / 2)) ((x ^ 2 - 1) * exp (-x ^ 2 / 2)) x ∧
    -((x ^ 2 - 1) * exp (-x ^ 2 / 2)) / 2 + x ^ 2 * exp (-x ^ 2 / 2) / 2
      = exp (-x ^ 2 / 2) / 2 := by
  have h1 : HasDerivAt (fun x => exp (-x ^ 2 / 2)) (-x * exp (-x ^ 2 / 2)) x := by
    have := (((hasDerivAt_pow 2 x).neg).div_const 2).exp
    convert this using 1; simp; ring
  refine ⟨h1, ?_, by ring⟩
  have := ((hasDerivAt_id x).neg).mul h1
  convert this using 1; simp only [id]; ring

/-- Stationary-state evolution `ψ(t) = e^{−iEt} ψ₀` solves `i ψ' = E ψ` and preserves
the norm (probability). -/
theorem stationary_state (E t : ℝ) (ψ₀ : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(E * t : ℝ) * Complex.I) * ψ₀)
      (-(E : ℂ) * Complex.I * (Complex.exp (-(E * t : ℝ) * Complex.I) * ψ₀)) t ∧
    Complex.abs (Complex.exp (-(E * t : ℝ) * Complex.I) * ψ₀) = Complex.abs ψ₀ := by
  constructor
  · have h : HasDerivAt (fun t : ℝ => -((E * t : ℝ) : ℂ) * Complex.I)
        (-(E : ℂ) * Complex.I) t := by
      have := ((hasDerivAt_id t).const_mul E).ofReal_comp.neg.mul_const Complex.I
      convert this using 1; simp
    convert (h.cexp).mul_const ψ₀ using 1; ring
  · rw [map_mul, Complex.abs_exp]
    simp

/-! ## Nonlinear dynamics -/

/-- The logistic solution `x(t) = 1/(1 + C e^{−rt})` solves `x' = r x (1 − x)`. -/
theorem logistic_solution (r C t : ℝ) (hC : 0 ≤ C) :
    HasDerivAt (fun t => 1 / (1 + C * exp (-r * t)))
      (r * (1 / (1 + C * exp (-r * t))) * (1 - 1 / (1 + C * exp (-r * t)))) t := by
  have hpos : 0 < 1 + C * exp (-r * t) := by positivity
  have hd : HasDerivAt (fun t => 1 + C * exp (-r * t)) (C * (exp (-r * t) * -r)) t := by
    have := (((hasDerivAt_id t).const_mul (-r)).exp).const_mul C |>.const_add 1
    convert this using 1; simp only [id, mul_one]
  have := (hasDerivAt_const t (1 : ℝ)).div hd hpos.ne'
  convert this using 1
  field_simp
  ring

/-- Lotka–Volterra: `V = δx − γ log x + βy − α log y` is conserved along
`x' = αx − βxy`, `y' = δxy − γy`. -/
theorem lotka_volterra_invariant (α β γ δ : ℝ) (x y : ℝ → ℝ) (t : ℝ)
    (hx0 : 0 < x t) (hy0 : 0 < y t)
    (hx : HasDerivAt x (α * x t - β * x t * y t) t)
    (hy : HasDerivAt y (δ * x t * y t - γ * y t) t) :
    HasDerivAt (fun t => δ * x t - γ * Real.log (x t) + β * y t - α * Real.log (y t)) 0 t := by
  have := (((hx.const_mul δ).sub ((hx.log hx0.ne').const_mul γ)).add (hy.const_mul β)).sub
    ((hy.log hy0.ne').const_mul α)
  convert this using 1
  field_simp
  ring

/-! ## Electromagnetism -/

/-- A 1-D vacuum plane wave `E = B = f(x − t)` satisfies Faraday's and Ampère's laws
`∂E/∂t = −∂B/∂x`, `∂B/∂t = −∂E/∂x` (units `c = 1`). -/
theorem em_plane_wave (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (x t : ℝ) :
    HasDerivAt (fun t => f (x - t)) (-(f' (x - t))) t ∧
    HasDerivAt (fun x => f (x - t)) (f' (x - t)) x := by
  constructor
  · have := (hf (x - t)).comp t ((hasDerivAt_id t).const_sub x)
    convert this using 1; simp
  · have := (hf (x - t)).comp x ((hasDerivAt_id x).sub_const t)
    convert this using 1; simp

/-- Coulomb's law is attractive for opposite charges and repulsive for like charges. -/
theorem coulomb_sign (k q₁ q₂ r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    (0 < k * q₁ * q₂ / r ^ 2 ↔ 0 < q₁ * q₂) := by
  constructor
  · intro h
    have := (div_pos_iff.mp h)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · nlinarith
    · nlinarith [sq_nonneg r]
  · intro h; have : 0 < k * (q₁ * q₂) := mul_pos hk h
    rw [mul_assoc]; positivity

end FormalPhys
