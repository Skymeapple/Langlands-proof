import Mathlib

/-!
# General relativity (Schwarzschild), statistical mechanics, optics, gravitation

Geometric units `G = c = 1` for the Schwarzschild results.
-/

open Real

noncomputable section

namespace FormalPhys

/-! ## Schwarzschild spacetime -/

/-- The Schwarzschild lapse factor `f(r) = 1 − 2M/r`. -/
def schw (M r : ℝ) : ℝ := 1 - 2 * M / r

/-- The horizon is at `r = 2M`, and the static region `f > 0` is exactly `r > 2M`. -/
theorem schwarzschild_horizon (M r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    schw M (2 * M) = 0 ∧ (0 < schw M r ↔ 2 * M < r) := by
  refine ⟨by unfold schw; field_simp, ?_⟩
  unfold schw
  rw [sub_pos, div_lt_one hr]

/-- Gravitational redshift: a static clock at `r > 2M` runs slow, `0 < √f < 1`. -/
theorem gravitational_redshift (M r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    0 < sqrt (schw M r) ∧ sqrt (schw M r) < 1 := by
  have hr0 : 0 < r := by linarith
  have hf : 0 < schw M r := ((schwarzschild_horizon M r hM hr0).2).2 hr
  have hf1 : schw M r < 1 := by unfold schw; have : 0 < 2 * M / r := by positivity
                                linarith
  exact ⟨sqrt_pos.2 hf, (sqrt_lt' one_pos).2 (by simpa using hf1)⟩

/-- Photon sphere: the null effective potential `V(r) = f(r)/r² = 1/r² − 2M/r³` is
stationary at `r = 3M`. -/
theorem photon_sphere (M : ℝ) (hM : 0 < M) :
    HasDerivAt (fun r => 1 / r ^ 2 - 2 * M / r ^ 3) 0 (3 * M) := by
  have h3 : (3 * M) ≠ 0 := by positivity
  have h1 := (hasDerivAt_pow 2 (3 * M)).inv (pow_ne_zero 2 h3)
  have h2 := ((hasDerivAt_pow 3 (3 * M)).inv (pow_ne_zero 3 h3)).const_mul (2 * M)
  have := h1.sub h2
  convert this using 1
  · funext r; simp [div_eq_mul_inv]
  · field_simp; ring

/-! ## Newtonian gravitation -/

/-- Kepler's third law for circular orbits: if `v²/r = GM/r²` and `T = 2πr/v` then
`T² = 4π² r³/(GM)`. -/
theorem kepler_third_law (G M r v : ℝ) (hr : 0 < r) (hGM : 0 < G * M)
    (h : v ^ 2 / r = G * M / r ^ 2) :
    (2 * π * r / v) ^ 2 = 4 * π ^ 2 * r ^ 3 / (G * M) := by
  have hv2 : v ^ 2 = G * M / r := by
    field_simp at h ⊢; nlinarith [h]
  rw [div_pow, hv2]
  field_simp
  ring

/-- Escape velocity: kinetic energy `v²/2` equals the binding energy `GM/r` exactly at
`v = √(2GM/r)`. -/
theorem escape_velocity (G M r : ℝ) (h : 0 ≤ 2 * G * M / r) :
    (sqrt (2 * G * M / r)) ^ 2 / 2 = G * M / r := by
  rw [sq_sqrt h]; ring

/-! ## Statistical mechanics -/

/-- Two-level system at inverse temperature `β`: Boltzmann probabilities sum to one. -/
theorem boltzmann_normalized (β ε : ℝ) :
    1 / (1 + exp (-β * ε)) + exp (-β * ε) / (1 + exp (-β * ε)) = 1 := by
  have : 0 < 1 + exp (-β * ε) := by positivity
  field_simp

/-- The mean energy of a two-level system `U = ε e^{−βε}/(1+e^{−βε})` lies in
`[0, ε/2)` at positive temperature: it never reaches equal population. -/
theorem two_level_energy (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) :
    0 ≤ ε * exp (-β * ε) / (1 + exp (-β * ε)) ∧
    ε * exp (-β * ε) / (1 + exp (-β * ε)) < ε / 2 := by
  have he : exp (-β * ε) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff (by positivity) two_pos]
  nlinarith

/-- Ideal-gas law consistency: `pV = NkT` at fixed `N k` implies `p` is inversely
proportional to `V` at fixed temperature (Boyle). -/
theorem boyle (N k T p₁ p₂ V₁ V₂ : ℝ) (h₁ : p₁ * V₁ = N * k * T) (h₂ : p₂ * V₂ = N * k * T) :
    p₁ * V₁ = p₂ * V₂ := by rw [h₁, h₂]

/-! ## Optics -/

/-- Total internal reflection: if `n₁ sin θ₁ > n₂ > 0`, Snell's law has no refracted ray. -/
theorem total_internal_reflection (n₁ n₂ θ₁ : ℝ) (hn₂ : 0 < n₂) (h : n₂ < n₁ * sin θ₁) :
    ¬ ∃ θ₂ : ℝ, n₁ * sin θ₁ = n₂ * sin θ₂ := by
  rintro ⟨θ₂, hθ⟩
  have := sin_le_one θ₂
  nlinarith

/-- Thin lens: if `1/u + 1/v = 1/f` with object at `u = 2f`, the image is at `v = 2f`
with magnification `−v/u = −1`. -/
theorem thin_lens_2f (f v : ℝ) (hf : f ≠ 0) (hv : v ≠ 0) (h : 1 / (2 * f) + 1 / v = 1 / f) :
    v = 2 * f ∧ -v / (2 * f) = -1 := by
  have hv' : v = 2 * f := by
    field_simp at h
    have h0 : f * (2 * f - v) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hf
    · linarith
  refine ⟨hv', ?_⟩
  rw [hv']; field_simp

end FormalPhys
