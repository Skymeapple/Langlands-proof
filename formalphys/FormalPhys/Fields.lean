import Mathlib

/-!
# Field equations: Einstein (reduced), quantum operators, Klein–Gordon, Burgers

* Einstein: for a static spherically symmetric metric
  `ds² = −f dt² + dr²/f + r² dΩ²` the vacuum field equations reduce to `(r f)' = 1`
  (the `tt` component of `G_μν` is `(1 − (r f)')/r²` times `f`). We prove that the
  Schwarzschild `f = 1 − 2M/r` solves it, and that it is the general solution.
* Quantum operators on `ℂ²`: the Pauli algebra and the spin commutation relation.
* Free scalar field: Klein–Gordon plane waves on the mass shell.
* Nonlinear PDE: the Cole–Hopf transform maps heat-equation solutions to viscous
  Burgers solutions.
-/

open Real Matrix

noncomputable section

namespace FormalPhys

/-! ## Einstein vacuum equation (static, spherically symmetric) -/

/-- Schwarzschild solves the reduced vacuum Einstein equation `(r f)' = 1`. -/
theorem schwarzschild_vacuum (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => r * (1 - 2 * M / r)) 1 r := by
  have h : (fun r => r * (1 - 2 * M / r)) =ᶠ[nhds r] fun r => r - 2 * M := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    field_simp
  have := (hasDerivAt_id r).sub_const (2 * M)
  exact (this.congr_of_eventuallyEq h)

/-- Birkhoff-type uniqueness for the reduced equation: any differentiable `f` on
`r > 0` with `(r f)' = 1` is `1 − 2M/r` for a constant `M`. -/
theorem reduced_vacuum_unique (f : ℝ → ℝ)
    (hf : ∀ r, 0 < r → HasDerivAt (fun r => r * f r) 1 r) :
    ∃ M : ℝ, ∀ r, 0 < r → f r = 1 - 2 * M / r := by
  -- g(r) = r f(r) − r has zero derivative on (0, ∞), hence is constant there.
  set g : ℝ → ℝ := fun r => r * f r - r
  have hg : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 r := fun r hr => by
    simpa using (hf r hr).sub (hasDerivAt_id r)
  have hc : ∀ r ∈ Set.Ioi (0 : ℝ), g r = g 1 := by
    intro r hr
    exact (convex_Ioi 0).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_eq_fderiv ((isOpen_Ioi).uniqueDiffWithinAt hx)
          (hg x hx).differentiableAt]
        rw [(hg x hx).hasFDerivAt.fderiv]; ext; simp)
      hr (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
  refine ⟨-(g 1) / 2, fun r hr => ?_⟩
  have := hc r hr
  simp only [g] at this ⊢
  field_simp
  linear_combination this

/-! ## Quantum operators on ℂ² -/

/-- Pauli matrices. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Each Pauli matrix squares to the identity (spin-½ eigenvalues are ±1). -/
theorem pauli_sq : σx * σx = 1 ∧ σy * σy = 1 ∧ σz * σz = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two]

/-- Spin commutation relation `[σx, σy] = 2i σz` (angular-momentum algebra su(2)). -/
theorem pauli_commutator : σx * σy - σy * σx = (2 * Complex.I) • σz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The Pauli matrices are Hermitian (observables). -/
theorem pauli_hermitian : σx.IsHermitian ∧ σy.IsHermitian ∧ σz.IsHermitian := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [σx, σy, σz, Matrix.conjTranspose_apply])

/-! ## Klein–Gordon field -/

/-- A plane wave `cos(kx − ωt)` solves the Klein–Gordon equation
`φ_tt − φ_xx + m² φ = 0` exactly when it is on the mass shell `ω² = k² + m²`. -/
theorem klein_gordon_plane_wave (k ω m x t : ℝ) :
    -(ω ^ 2) * cos (k * x - ω * t) - (-(k ^ 2) * cos (k * x - ω * t))
        + m ^ 2 * cos (k * x - ω * t) = 0 ↔
      ω ^ 2 = k ^ 2 + m ^ 2 ∨ cos (k * x - ω * t) = 0 := by
  constructor
  · intro h
    have : (k ^ 2 + m ^ 2 - ω ^ 2) * cos (k * x - ω * t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; exact h1
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

/-- The second time derivative of the plane wave is `−ω² φ` (and similarly in `x`). -/
theorem plane_wave_dtt (k ω x t : ℝ) :
    HasDerivAt (fun t => ω * sin (k * x - ω * t)) (-(ω ^ 2) * cos (k * x - ω * t)) t := by
  have := (((hasDerivAt_id t).const_mul ω).const_sub (k * x)).sin.const_mul ω
  convert this using 1; simp only [id, mul_one]; ring

/-! ## Nonlinear PDE: Cole–Hopf transform for viscous Burgers -/

/-- Cole–Hopf, pointwise algebraic form. Let `φ > 0` with partial derivatives
`φx, φxx, φxxx, φt, φtx` satisfying the heat equation `φt = ν φxx` and its
`x`-derivative `φtx = ν φxxx`. Then `u = −2ν φx/φ`, with the derivatives of `u` computed
by the quotient rule, satisfies the viscous Burgers equation `u_t + u u_x = ν u_xx`. -/
theorem cole_hopf (ν φ φx φxx φxxx φt φtx : ℝ) (hφ : φ ≠ 0)
    (heat : φt = ν * φxx) (heat_x : φtx = ν * φxxx) :
    let u := -2 * ν * φx / φ
    let ut := -2 * ν * (φtx * φ - φx * φt) / φ ^ 2
    let ux := -2 * ν * (φxx * φ - φx ^ 2) / φ ^ 2
    let uxx := -2 * ν * (φxxx * φ ^ 2 - 3 * φ * φx * φxx + 2 * φx ^ 3) / φ ^ 3
    ut + u * ux = ν * uxx := by
  intro u ut ux uxx
  simp only [u, ut, ux, uxx]
  subst heat heat_x
  field_simp
  ring

end FormalPhys
