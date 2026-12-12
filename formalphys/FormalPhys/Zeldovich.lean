import FormalPhys.SphericalCollapse

/-!
# The Zel'dovich solution is exact for plane-symmetric collapse

Plane-parallel perturbations of an expanding dust universe: sheets labelled by their
Lagrangian coordinate `q` sit at comoving position `x(q, t) = q + s(q, t)` and obey
`ẍ + 2Hẋ = −a⁻² ∂ₓφ`, with the Poisson equation `∂ₓ²φ = κ δ`, `κ = 4πGρ̄a²`, and mass
conservation `(1 + δ) ∂x/∂q = 1`. Before shell crossing (`∂x/∂q > 0`):

* `field_lagrangian`: **the gravitational field along sheets is exactly
  `∂ₓφ(x(q)) = κ (q − x(q))`** (given its value at one sheet), for any nonlinear displacement;
* `exact_dynamics`: so the full nonlinear equation of motion becomes the *linear* growth
  equation `s̈ + 2Hṡ − 4πGρ̄ s = 0` for the displacement of each sheet;
* `zeldovich_exact`: hence `x = q + D(t)ψ(q)`, with `D` any solution of the linear growth
  equation (e.g. the growing mode `t^{2/3}` of `SphericalCollapse.growing_mode`), is an
  **exact** solution, not an approximation;
* `density`: the density contrast is `1 + δ = 1/(1 + Dψ'(q))`, and `shell_crossing`: where
  `ψ'(q) < 0` it diverges as `D ↑ −1/ψ'(q)` (the formation of a caustic, Zel'dovich's
  pancake).
-/

open Filter Topology

noncomputable section

namespace FormalPhys.Zeldovich

/-- **The field in Lagrangian coordinates.** Let `x` be the sheet positions with `x' > 0`, `ρ`
the density with `ρ(x(q)) x'(q) = 1` (mass conservation), and `Φ'` the field with
`Φ''(y) = κ(ρ(y) − 1)`. Then `Φ'(x(q)) = κ(q − x(q))` for all `q`, given it at one sheet. -/
theorem field_lagrangian {x x' ρ E E' : ℝ → ℝ} {κ q₀ : ℝ}
    (hx : ∀ q, HasDerivAt x (x' q) q) (hE : ∀ y, HasDerivAt E (E' y) y)
    (hpoisson : ∀ y, E' y = κ * (ρ y - 1)) (hmass : ∀ q, ρ (x q) * x' q = 1)
    (h0 : E (x q₀) = κ * (q₀ - x q₀)) (q : ℝ) : E (x q) = κ * (q - x q) := by
  have hd : ∀ y, HasDerivAt (fun q => E (x q) - κ * (q - x q)) 0 y := by
    intro y
    have h1 := (hE (x y)).comp y (hx y)
    have h2 := ((hasDerivAt_id y).sub (hx y)).const_mul κ
    convert h1.sub h2 using 1
    rw [hpoisson]
    have := hmass y
    linear_combination (-κ) * this
  have hc := is_const_of_deriv_eq_zero
    (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) q q₀
  simp only at hc
  linarith

/-- **The nonlinear dynamics is linear in the displacement.** With the exact field
`a⁻² ∂ₓφ = 4πGρ̄ (q − x)` the equation `ẍ + 2Hẋ = −a⁻²∂ₓφ` for `x = q + s` reads
`s̈ + 2Hṡ − 4πGρ̄ s = 0`. -/
theorem exact_dynamics (q s sd sdd H fourPiGrho : ℝ) :
    sdd + 2 * H * sd = -(fourPiGrho * (q - (q + s))) ↔
      sdd + 2 * H * sd - fourPiGrho * s = 0 := by
  constructor <;> intro h <;> linarith

/-- **Zel'dovich is exact:** if `D̈ + 2HḊ − 4πGρ̄ D = 0` then every sheet of
`x = q + D(t)ψ(q)` obeys the full nonlinear plane-symmetric equation of motion. -/
theorem zeldovich_exact {D D' D'' H fourPiGrho : ℝ → ℝ} (ψ : ℝ → ℝ)
    (hD : ∀ t, HasDerivAt D (D' t) t) (hD' : ∀ t, HasDerivAt D' (D'' t) t)
    (hlin : ∀ t, D'' t + 2 * H t * D' t - fourPiGrho t * D t = 0) (q t : ℝ) :
    HasDerivAt (fun t => q + D t * ψ q) (D' t * ψ q) t ∧
      HasDerivAt (fun t => D' t * ψ q) (D'' t * ψ q) t ∧
      D'' t * ψ q + 2 * H t * (D' t * ψ q) = -(fourPiGrho t * (q - (q + D t * ψ q))) := by
  refine ⟨?_, (hD' t).mul_const _, ?_⟩
  · simpa using ((hD t).mul_const (ψ q)).const_add q
  · have := hlin t
    linear_combination ψ q * this

/-- The density contrast `1 + δ = 1/(∂x/∂q) = 1/(1 + Dψ')`. -/
theorem density {ψ ψ' : ℝ → ℝ} (hψ : ∀ q, HasDerivAt ψ (ψ' q) q) (D q : ℝ)
    (hpos : 0 < 1 + D * ψ' q) :
    HasDerivAt (fun q => q + D * ψ q) (1 + D * ψ' q) q ∧
      (1 / (1 + D * ψ' q)) * (1 + D * ψ' q) = 1 := by
  refine ⟨?_, one_div_mul_cancel hpos.ne'⟩
  simpa using (hasDerivAt_id q).add ((hψ q).const_mul D)

/-- **Shell crossing:** where `ψ'(q) = c < 0` the density diverges as `D ↑ −1/c`. -/
theorem shell_crossing {c : ℝ} (hc : c < 0) :
    Tendsto (fun D => 1 / (1 + D * c)) (𝓝[<] (-1 / c)) atTop := by
  have h0 : Tendsto (fun D => 1 + D * c) (𝓝[<] (-1 / c)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun D => 1 + D * c) (𝓝 (-1 / c)) (𝓝 (1 + (-1 / c) * c)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto _
      rw [div_mul_cancel₀ (-1) hc.ne, add_neg_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with D hD
      have : D * c > (-1 / c) * c := mul_lt_mul_of_neg_right hD hc
      rw [div_mul_cancel₀ (-1) hc.ne] at this
      show 0 < 1 + D * c
      linarith
  simpa using h0.inv_tendsto_zero

end FormalPhys.Zeldovich
