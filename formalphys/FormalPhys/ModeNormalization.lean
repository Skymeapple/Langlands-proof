import Mathlib

/-!
# Wronskian normalization of quantum mode functions

For a mode equation `v'' + q(τ) v = 0` (Mukhanov–Sasaki with
`q = k² − (ν² − 1/4)/τ²`, any `ν`), quantization requires a complex solution with
`v v̄' − v̄ v' = i` (so that `[a, a†] = 1`). This module proves the general structure,
for every `q`:

* `wronskian_deriv`, `wronskian_const`: **Abel's identity** — the Wronskian
  `W = v₁v₂' − v₁'v₂` of two real solutions has zero derivative, hence is constant on any
  interval;
* `normalized_mode`: for real solutions with `W > 0`, the complex mode
  `v = (v₁ − i v₂)/√(2W)` satisfies `v v̄' − v̄ v' = i`;
* `bogoliubov`: for `u = αv + βv̄`, `u ū' − ū u' = (|α|² − |β|²)(v v̄' − v̄ v')`;
* `bogoliubov_normalized`: so the normalized modes are exactly the Bogoliubov
  transforms with `|α|² − |β|² = 1`. The Bunch–Davies vacuum is the member of this family
  that is positive-frequency as `kτ → −∞`; for half-integer `ν` it is given in closed
  form in `HankelModes.lean`.
-/

open Complex

namespace FormalPhys.ModeNormalization

/-- The Wronskian of two solutions with derivatives `d₁`, `d₂`. -/
def W (v₁ d₁ v₂ d₂ : ℝ → ℝ) (τ : ℝ) : ℝ := v₁ τ * d₂ τ - d₁ τ * v₂ τ

/-- **Abel's identity**: the Wronskian of two solutions has zero derivative. -/
theorem wronskian_deriv {q v₁ d₁ v₂ d₂ : ℝ → ℝ} {τ : ℝ}
    (h₁ : HasDerivAt v₁ (d₁ τ) τ) (h₁' : HasDerivAt d₁ (-(q τ * v₁ τ)) τ)
    (h₂ : HasDerivAt v₂ (d₂ τ) τ) (h₂' : HasDerivAt d₂ (-(q τ * v₂ τ)) τ) :
    HasDerivAt (W v₁ d₁ v₂ d₂) 0 τ := by
  have := (h₁.mul h₂').sub (h₁'.mul h₂)
  convert this using 1; ring

/-- The Wronskian is constant on an interval. -/
theorem wronskian_const {q v₁ d₁ v₂ d₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : ∀ τ, HasDerivAt v₁ (d₁ τ) τ) (h₁' : ∀ τ, HasDerivAt d₁ (-(q τ * v₁ τ)) τ)
    (h₂ : ∀ τ, HasDerivAt v₂ (d₂ τ) τ) (h₂' : ∀ τ, HasDerivAt d₂ (-(q τ * v₂ τ)) τ) :
    W v₁ d₁ v₂ d₂ a = W v₁ d₁ v₂ d₂ b :=
  is_const_of_deriv_eq_zero
    (fun τ => (wronskian_deriv (h₁ τ) (h₁' τ) (h₂ τ) (h₂' τ)).differentiableAt)
    (fun τ => (wronskian_deriv (h₁ τ) (h₁' τ) (h₂ τ) (h₂' τ)).deriv) a b

/-- The quantization form `v v̄' − v̄ v'`. -/
def form (v dv : ℂ) : ℂ := v * (starRingEnd ℂ) dv - (starRingEnd ℂ) v * dv

/-- **Canonical normalization** of a complex mode built from real solutions. -/
theorem normalized_mode (v₁ d₁ v₂ d₂ : ℝ) (hW : 0 < v₁ * d₂ - d₁ * v₂) :
    let a : ℝ := 1 / Real.sqrt (2 * (v₁ * d₂ - d₁ * v₂))
    form (a * (v₁ - I * v₂)) (a * (d₁ - I * d₂)) = I := by
  intro a
  have ha : a ^ 2 * (2 * (v₁ * d₂ - d₁ * v₂)) = 1 := by
    simp only [a, div_pow, one_pow]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hc : ∀ x : ℝ, (starRingEnd ℂ) (x : ℂ) = x := fun x => conj_ofReal x
  simp only [form, map_mul, map_sub, hc, conj_I]
  have : (a : ℂ) ^ 2 * (2 * ((v₁ : ℂ) * d₂ - d₁ * v₂)) = 1 := by exact_mod_cast ha
  linear_combination I * this

/-- **Bogoliubov transformations** rescale the quantization form by `|α|² − |β|²`. -/
theorem bogoliubov (α β v dv : ℂ) :
    form (α * v + β * (starRingEnd ℂ) v) (α * dv + β * (starRingEnd ℂ) dv) =
      ((Complex.normSq α : ℂ) - Complex.normSq β) * form v dv := by
  simp only [form, map_add, map_mul, Complex.conj_conj]
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  ring

/-- The normalized modes are the Bogoliubov transforms with `|α|² − |β|² = 1`. -/
theorem bogoliubov_normalized (α β v dv : ℂ) (hv : form v dv = I) :
    form (α * v + β * (starRingEnd ℂ) v) (α * dv + β * (starRingEnd ℂ) dv) = I ↔
      Complex.normSq α - Complex.normSq β = 1 := by
  rw [bogoliubov, hv]
  constructor
  · intro h
    have h' : ((Complex.normSq α - Complex.normSq β : ℝ) : ℂ) = 1 := by
      push_cast
      exact mul_right_cancel₀ I_ne_zero (h.trans (one_mul I).symm)
    exact_mod_cast h'
  · intro h
    have : ((Complex.normSq α : ℂ) - Complex.normSq β) = 1 := by exact_mod_cast h
    rw [this, one_mul]

end FormalPhys.ModeNormalization
