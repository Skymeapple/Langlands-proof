import Mathlib

/-!
# Rotating black holes: structure of the Kerr solution (`G = c = 1`)

Mass `M > 0`, spin parameter `a = J/M`, `Δ(r) = r² − 2Mr + a²`, `Σ = r² + a² cos²θ`.
(Ricci-flatness of Kerr is not proved here; see `Einstein.lean` for Schwarzschild.)

* **Horizons** `r± = M ± √(M² − a²)` are the roots of `Δ` when `a² ≤ M²`;
* **cosmic-censorship bound**: if `a² > M²` then `Δ > 0` everywhere, so there is no horizon;
* horizon identity `r₊² + a² = 2M r₊`; horizon angular velocity `Ω_H = a/(2M r₊)`;
* **ergosphere** `r_E(θ) = M + √(M² − a² cos²θ)` is where `g_tt = −(1 − 2Mr/Σ)` vanishes,
  and it encloses the outer horizon (touching it at the poles);
* **irreducible mass** `M_irr² = M r₊/2 ≥ M²/2`, so at most a fraction `1 − 1/√2 ≈ 29%`
  of the mass can be extracted by the Penrose process;
* `a = 0` gives Schwarzschild, `r₊ = 2M`.
-/

open Real

noncomputable section

namespace FormalPhys.Kerr

def Δ (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

def rPlus (M a : ℝ) : ℝ := M + sqrt (M ^ 2 - a ^ 2)
def rMinus (M a : ℝ) : ℝ := M - sqrt (M ^ 2 - a ^ 2)

theorem horizons_are_roots (M a : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    Δ M a (rPlus M a) = 0 ∧ Δ M a (rMinus M a) = 0 := by
  have hs := sq_sqrt (sub_nonneg.mpr h)
  constructor <;> simp only [Δ, rPlus, rMinus] <;> nlinarith [hs]

/-- **No horizon for over-spinning Kerr** (`a² > M²`): `Δ > 0` for every `r`. -/
theorem overspinning_no_horizon (M a r : ℝ) (h : M ^ 2 < a ^ 2) : 0 < Δ M a r := by
  unfold Δ; nlinarith [sq_nonneg (r - M)]

theorem horizon_identity (M a : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    rPlus M a ^ 2 + a ^ 2 = 2 * M * rPlus M a := by
  have := (horizons_are_roots M a h).1
  unfold Δ at this; linarith

theorem rPlus_ge_M (M a : ℝ) : M ≤ rPlus M a := by
  unfold rPlus; linarith [sqrt_nonneg (M ^ 2 - a ^ 2)]

/-- Horizon angular velocity `Ω_H = a/(r₊² + a²) = a/(2M r₊)`. -/
theorem horizon_angular_velocity (M a : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    a / (rPlus M a ^ 2 + a ^ 2) = a / (2 * M * rPlus M a) := by
  rw [horizon_identity M a h]

def rErgo (M a θ : ℝ) : ℝ := M + sqrt (M ^ 2 - a ^ 2 * cos θ ^ 2)

/-- The ergosurface is where `g_tt = −(1 − 2Mr/Σ)` vanishes: `Σ − 2Mr = 0`. -/
theorem ergosurface_gtt_zero (M a θ : ℝ) (h : a ^ 2 ≤ M ^ 2) :
    rErgo M a θ ^ 2 + a ^ 2 * cos θ ^ 2 - 2 * M * rErgo M a θ = 0 := by
  have hc : cos θ ^ 2 ≤ 1 := by nlinarith [cos_sq_le_one θ]
  have h0 : 0 ≤ M ^ 2 - a ^ 2 * cos θ ^ 2 := by nlinarith [sq_nonneg a]
  have hs := sq_sqrt h0
  unfold rErgo; nlinarith [hs]

/-- The ergosphere encloses the outer horizon, `r₊ ≤ r_E(θ)`, touching at the poles. -/
theorem ergosphere_outside_horizon (M a θ : ℝ) :
    rPlus M a ≤ rErgo M a θ ∧ rErgo M a 0 = rPlus M a := by
  refine ⟨?_, by simp [rErgo, rPlus]⟩
  unfold rPlus rErgo
  have hc : cos θ ^ 2 ≤ 1 := by nlinarith [cos_sq_le_one θ]
  have : M ^ 2 - a ^ 2 ≤ M ^ 2 - a ^ 2 * cos θ ^ 2 := by nlinarith [sq_nonneg a]
  linarith [sqrt_le_sqrt this]

/-- **Irreducible mass** (Christodoulou): `M_irr² = (r₊² + a²)/4 = M r₊/2 ≥ M²/2`.
Hence the extractable energy `M − M_irr` is at most `(1 − 1/√2) M`. -/
theorem irreducible_mass (M a : ℝ) (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    (rPlus M a ^ 2 + a ^ 2) / 4 = M * rPlus M a / 2 ∧ M ^ 2 / 2 ≤ M * rPlus M a / 2 := by
  refine ⟨by rw [horizon_identity M a h]; ring, ?_⟩
  have := rPlus_ge_M M a
  nlinarith

/-- `a = 0` recovers the Schwarzschild horizon `r₊ = 2M`. -/
theorem schwarzschild_limit (M : ℝ) (hM : 0 ≤ M) : rPlus M 0 = 2 * M := by
  simp [rPlus, sqrt_sq hM]; ring

/-- Extremal Kerr (`a = M`): the two horizons merge at `r = M`. -/
theorem extremal (M : ℝ) : rPlus M M = M ∧ rMinus M M = M := by
  simp [rPlus, rMinus]

end FormalPhys.Kerr
