import Mathlib

/-!
# Analytical mechanics for arbitrary Lagrangians and Hamiltonians, and 3-D Maxwell

* **Noether (time translation).** For *any* differentiable time-independent Lagrangian
  `L(q, v)`, the energy `E = v ∂L/∂v − L` is conserved along every solution of the
  Euler–Lagrange equation.
* **Hamiltonian conservation.** For *any* differentiable `H(q, p)`, `H` is conserved along
  Hamilton's equations `q̇ = ∂H/∂p`, `ṗ = −∂H/∂q`.
* **Maxwell.** A linearly polarised plane wave satisfies all four vacuum Maxwell
  equations (units `c = 1`), with partial derivatives established by `HasDerivAt`.
-/

open Real

noncomputable section

namespace FormalPhys

/-- Noether's theorem for time translations, for an arbitrary Lagrangian.

`L : ℝ × ℝ → ℝ` has derivative `Lq • fst + Lv • snd` at `(q t, q' t)`; the momentum
`p = ∂L/∂v` along the path has `ṗ = ∂L/∂q` (Euler–Lagrange). Then `E = q' p − L`
has zero time derivative. -/
theorem noether_energy (L : ℝ × ℝ → ℝ) (q q' p : ℝ → ℝ) (t q'' Lq Lv : ℝ)
    (hL : HasFDerivAt L (Lq • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Lv • ContinuousLinearMap.snd ℝ ℝ ℝ) (q t, q' t))
    (hq : HasDerivAt q (q' t) t) (hq' : HasDerivAt q' q'' t)
    (hmom : p t = Lv) (hEL : HasDerivAt p Lq t) :
    HasDerivAt (fun t => q' t * p t - L (q t, q' t)) 0 t := by
  have hpath : HasDerivAt (fun t => L (q t, q' t)) (Lq * q' t + Lv * q'') t := by
    have := hL.comp_hasDerivAt t (hq.prod hq')
    simpa [smul_eq_mul] using this
  have := (hq'.mul hEL).sub hpath
  convert this using 1
  rw [hmom]; ring

/-- Conservation of an arbitrary Hamiltonian along Hamilton's equations. -/
theorem hamiltonian_conserved (H : ℝ × ℝ → ℝ) (q p : ℝ → ℝ) (t Hq Hp : ℝ)
    (hH : HasFDerivAt H (Hq • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Hp • ContinuousLinearMap.snd ℝ ℝ ℝ) (q t, p t))
    (hq : HasDerivAt q Hp t) (hp : HasDerivAt p (-Hq) t) :
    HasDerivAt (fun t => H (q t, p t)) 0 t := by
  have := hH.comp_hasDerivAt t (hq.prod hp)
  convert this using 1
  simp [smul_eq_mul]; ring

/-- Example instance of Noether: the Lagrangian `L = v·v/2 − ω² q·q/2` has the derivative
required by `noether_energy`, with `Lq = −ω² q` and `Lv = v`. -/
theorem oscillator_lagrangian_deriv (ω q v : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => 1 / 2 * (z.2 * z.2) - ω ^ 2 / 2 * (z.1 * z.1))
      ((-(ω ^ 2) * q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        v • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, v) := by
  have hs : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (q, v) :=
    hasFDerivAt_snd
  have hf : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (q, v) :=
    hasFDerivAt_fst
  have h1 := (hs.mul hs).const_mul (1 / 2 : ℝ)
  have h2 := (hf.mul hf).const_mul (ω ^ 2 / 2)
  convert h1.sub h2 using 1
  ext <;> simp <;> ring

/-! ## Vacuum Maxwell equations in three dimensions -/

/-- Plane wave travelling in `z`: `E = (cos(z − t), 0, 0)`, `B = (0, cos(z − t), 0)`.
Partial derivatives in `z` and `t` of the single profile `cos(z − t)`. -/
theorem maxwell_profile (z t : ℝ) :
    HasDerivAt (fun z => cos (z - t)) (-sin (z - t)) z ∧
    HasDerivAt (fun t => cos (z - t)) (sin (z - t)) t := by
  constructor
  · simpa using ((hasDerivAt_id z).sub_const t).cos
  · have := ((hasDerivAt_id t).const_sub z).cos
    convert this using 1; simp

/-- With `E = (f, 0, 0)` and `B = (0, f, 0)`, `f = cos(z − t)` depending only on `(z, t)`:
* `∇·E = ∂ₓf = 0` and `∇·B = ∂_y f = 0` (no `x`, `y` dependence);
* Faraday `∂B/∂t = −∇×E`: the only nonzero component is `y`: `∂_t f = −∂_z f`;
* Ampère  `∂E/∂t =  ∇×B`: the only nonzero component is `x`: `∂_t f = −∂_z f`.
Both curl equations reduce to `f_t = −f_z`, which holds by `maxwell_profile`. -/
theorem maxwell_vacuum_plane_wave (x y z t : ℝ) :
    -- Gauss (E and B): the profile has zero x- and y-derivative
    HasDerivAt (fun _ : ℝ => cos (z - t)) 0 x ∧ HasDerivAt (fun _ : ℝ => cos (z - t)) 0 y ∧
    -- Faraday (y) and Ampère (x): ∂_t f = −∂_z f
    ∃ ft fz : ℝ, HasDerivAt (fun t => cos (z - t)) ft t ∧
      HasDerivAt (fun z => cos (z - t)) fz z ∧ ft = -fz := by
  obtain ⟨hz, ht⟩ := maxwell_profile z t
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, _, _, ht, hz, by ring⟩

/-- The energy density `(|E|² + |B|²)/2` and Poynting flux `(E×B)_z = f²` of the plane
wave satisfy the energy conservation law `∂_t u + ∂_z S = 0`. -/
theorem poynting_conservation (z t : ℝ) :
    HasDerivAt (fun t => (cos (z - t) ^ 2 + cos (z - t) ^ 2) / 2)
      (2 * cos (z - t) * sin (z - t)) t ∧
    HasDerivAt (fun z => cos (z - t) ^ 2) (-(2 * cos (z - t) * sin (z - t))) z ∧
    2 * cos (z - t) * sin (z - t) + -(2 * cos (z - t) * sin (z - t)) = 0 := by
  obtain ⟨hz, ht⟩ := maxwell_profile z t
  refine ⟨?_, ?_, by ring⟩
  · have := ((ht.pow 2).add (ht.pow 2)).div_const 2
    convert this using 1; push_cast; ring
  · have := hz.pow 2
    convert this using 1; push_cast; ring

end FormalPhys
