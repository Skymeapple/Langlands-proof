/-
The phototropism laws FormalGen takes from Moulton, Oliveri and Goriely, *PNAS* 117,
32226 (2020), doi:10.1073/pnas.2016025117, and the sliding-fiber coupling that the
sunflower–bamboo child adds. Each law is proved from its definition here; none is
imported from FormalGen.

* Growth → curvature: I₂ û₂ = −∫ x₁ g dA and A γ = ∫ g dA. A growth field that is
  affine across a centred section, g = γ − b x₁, gives û₂ = b and stretch γ.
* Signal: q(s,t) = η e^{−Q(ℓ−s)/U} e(t − (ℓ−s)/U) solves the advection–decay equation
  ∂ₜq − U ∂ₛq = −Q q with tip value q(ℓ,t) = η e(t).
* Frame: for the planar rod d₃ = (sin θ, cos θ), d₁ = (cos θ, −sin θ) with θ' = u₂,
  d₃' = u₂ d₁ and d₁' = −u₂ d₃.
* Sliding fibers at offsets ±a: their length difference is 2aΘ, with
  Θ = θ(ℓ) − θ(0) = ∫ u₂ ds (FormalGen's `Delta_q = 2*a*Theta_A`).
-/
import Mathlib

open Real MeasureTheory intervalIntegral

noncomputable section

namespace PaperProofs

/-! ## Differential growth across the section -/

section Growth
variable {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]

/-- Curvature produced by a growth field g: û₂ = −(∫ x₁ g dA) / I₂. -/
def growthCurvature (μ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : ℝ :=
  -(∫ p, p.1 * g p ∂μ) / ∫ p, p.1 ^ 2 ∂μ

/-- Axial stretch rate: γ = (∫ g dA) / A. -/
def growthStretch (μ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : ℝ :=
  (∫ p, g p ∂μ) / (μ Set.univ).toReal

theorem affine_growth (γ b : ℝ)
    (h1 : Integrable (fun p : ℝ × ℝ => p.1) μ) (h2 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2) μ)
    (hcentroid : ∫ p, p.1 ∂μ = 0) (hI : ∫ p, p.1 ^ 2 ∂μ ≠ 0) (hA : (μ Set.univ).toReal ≠ 0) :
    growthCurvature μ (fun p => γ - b * p.1) = b ∧ growthStretch μ (fun p => γ - b * p.1) = γ := by
  constructor
  · unfold growthCurvature
    have : (fun p : ℝ × ℝ => p.1 * (γ - b * p.1)) = fun p => γ * p.1 - b * p.1 ^ 2 := by
      ext p; ring
    rw [this, integral_sub (h1.const_mul γ) (h2.const_mul b), integral_mul_left,
      integral_mul_left, hcentroid]
    field_simp
  · unfold growthStretch
    rw [integral_sub (integrable_const γ) (h1.const_mul b), integral_mul_left, hcentroid,
      MeasureTheory.integral_const, smul_eq_mul]
    field_simp

end Growth

/-! ## The delayed, decaying signal from the tip -/

/-- Signal arriving at arc length s at time t from the tip at s = ℓ, carried at
speed U and decaying at rate Q. -/
def signal (η Q U ℓ : ℝ) (e : ℝ → ℝ) (s t : ℝ) : ℝ :=
  η * exp (-Q * (ℓ - s) / U) * e (t - (ℓ - s) / U)

theorem signal_at_tip (η Q U ℓ : ℝ) (e : ℝ → ℝ) (t : ℝ) : signal η Q U ℓ e ℓ t = η * e t := by
  simp [signal]

/-- The signal solves the advection–decay equation ∂ₜq − U ∂ₛq = −Q q. -/
theorem signal_transport (η Q U ℓ : ℝ) (hU : U ≠ 0) (e e' : ℝ → ℝ)
    (he : ∀ τ, HasDerivAt e (e' τ) τ) (s t : ℝ) :
    ∃ qt qs, HasDerivAt (fun t => signal η Q U ℓ e s t) qt t ∧
      HasDerivAt (fun s => signal η Q U ℓ e s t) qs s ∧
      qt - U * qs = -Q * signal η Q U ℓ e s t := by
  -- time derivative
  have ht : HasDerivAt (fun t => signal η Q U ℓ e s t)
      (η * exp (-Q * (ℓ - s) / U) * e' (t - (ℓ - s) / U)) t := by
    have := ((he (t - (ℓ - s) / U)).comp t ((hasDerivAt_id t).sub_const ((ℓ - s) / U))).const_mul
      (η * exp (-Q * (ℓ - s) / U))
    simpa [signal] using this
  -- arc-length derivative
  have hs : HasDerivAt (fun s => signal η Q U ℓ e s t)
      (η * (exp (-Q * (ℓ - s) / U) * (Q / U)) * e (t - (ℓ - s) / U) +
        η * exp (-Q * (ℓ - s) / U) * (e' (t - (ℓ - s) / U) * (1 / U))) s := by
    have hexp : HasDerivAt (fun s => exp (-Q * (ℓ - s) / U)) (exp (-Q * (ℓ - s) / U) * (Q / U)) s := by
      have h0 : HasDerivAt (fun s => -Q * (ℓ - s) / U) (Q / U) s := by
        have := (((hasDerivAt_id s).const_sub ℓ).const_mul (-Q)).div_const U
        convert this using 1; simp
      exact h0.exp
    have harg : HasDerivAt (fun s => t - (ℓ - s) / U) (1 / U) s := by
      have := (((hasDerivAt_id s).const_sub ℓ).div_const U).const_sub t
      convert this using 1; simp; ring
    have he2 := (he (t - (ℓ - s) / U)).comp s harg
    have := (hexp.const_mul η).mul he2
    simpa [signal, mul_assoc] using this
  refine ⟨_, _, ht, hs, ?_⟩
  simp only [signal]
  field_simp
  ring

/-- With curvature driven by the signal, ∂ₜû₂ = β q, the paper's law
∂ₜû₂ = C e^{−Q(ℓ−s)/U} e₁(t − (ℓ−s)/U) holds with C = β η. -/
theorem curvature_rate (β η Q U ℓ : ℝ) (e : ℝ → ℝ) (s t : ℝ) :
    β * signal η Q U ℓ e s t = (β * η) * exp (-Q * (ℓ - s) / U) * e (t - (ℓ - s) / U) := by
  simp only [signal]; ring

/-! ## Planar Kirchhoff frame -/

theorem frame_d3 (θ : ℝ → ℝ) (u : ℝ) (s : ℝ) (hθ : HasDerivAt θ u s) :
    HasDerivAt (fun s => sin (θ s)) (u * cos (θ s)) s ∧
      HasDerivAt (fun s => cos (θ s)) (u * -sin (θ s)) s := by
  constructor
  · have := hθ.sin; convert this using 1; ring
  · have := hθ.cos; convert this using 1; ring

theorem frame_d1 (θ : ℝ → ℝ) (u : ℝ) (s : ℝ) (hθ : HasDerivAt θ u s) :
    HasDerivAt (fun s => cos (θ s)) (-u * sin (θ s)) s ∧
      HasDerivAt (fun s => -sin (θ s)) (-u * cos (θ s)) s := by
  constructor
  · have := hθ.cos; convert this using 1; ring
  · have := hθ.sin.neg; convert this using 1; ring

/-! ## Sliding fibers -/

/-- Base-relative tip rotation Θ = θ(ℓ) − θ(0) = ∫₀^ℓ u₂ ds. -/
theorem tip_rotation (θ u : ℝ → ℝ) (ℓ : ℝ) (hθ : ∀ s, HasDerivAt θ (u s) s)
    (hu : Continuous u) : θ ℓ - θ 0 = ∫ s in (0)..ℓ, u s := by
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hθ s) (hu.intervalIntegrable _ _)]

/-- A fiber at signed offset y from the centreline has length ∫₀^ℓ (1 − y u₂) ds.
The fibers at −a and +a differ in length by 2aΘ: FormalGen's `Delta_q = 2*a*Theta_A`. -/
theorem fiber_length_difference (θ u : ℝ → ℝ) (ℓ a : ℝ) (hθ : ∀ s, HasDerivAt θ (u s) s)
    (hu : Continuous u) :
    (∫ s in (0)..ℓ, (1 - (-a) * u s)) - (∫ s in (0)..ℓ, (1 - a * u s)) = 2 * a * (θ ℓ - θ 0) := by
  rw [tip_rotation θ u ℓ hθ hu]
  have hi : ∀ c : ℝ, IntervalIntegrable (fun s => c * u s) volume 0 ℓ :=
    fun c => (continuous_const.mul hu).intervalIntegrable _ _
  rw [integral_sub intervalIntegrable_const (hi _), integral_sub intervalIntegrable_const (hi _),
    integral_const_mul, integral_const_mul]
  ring

end PaperProofs

end
