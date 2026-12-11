import FormalPhys.BesselSecond

/-!
# Reduction of order and canonical modes for every `ν ≥ 0`

For `v'' + q v = 0`, a solution `v₁` that does not vanish on an interval yields a second
solution `v₂ = v₁ ∫_{τ₀}^τ ds / v₁(s)²` with Wronskian exactly `1` (d'Alembert's reduction
of order). This needs no series for the second solution, so it covers the integer indices
`ν ∈ ℕ` where `J_{−ν}` is not independent (and `Y_ν` has logarithms).

* `hasDerivAt_F`: `F(τ) = ∫_{τ₀}^τ v₁⁻²` has `F' = v₁⁻²` (fundamental theorem of calculus);
* `hasDerivAt_v₂`, `hasDerivAt_d₂`: `v₂ = v₁F` has `v₂' = d₂ = v₁'F + 1/v₁` and
  **`d₂' = −q v₂`**: it is a solution;
* `wronskian_one`: `v₁ d₂ − v₁' v₂ = 1`;
* `bessel_positive_near_zero`: the Frobenius mode `v_ν = τ^{ν+1/2} u_ν(k²τ²)` is positive on
  some `(0, δ)` (since `u_ν(0) = 1`);
* `canonical_mode_all`: **for every `ν ≥ 0`, integers included, there is `δ > 0` such that
  on `(0, δ)` the mode `(v_ν − i v₂)/√2` built from `v_ν` by reduction of order is
  canonically normalized, `v v̄' − v̄ v' = i`.**
-/

noncomputable section

open Real Filter Topology Set

namespace FormalPhys.ReductionOfOrder

section General

variable {q v₁ d₁ : ℝ → ℝ} {a b τ₀ : ℝ}

/-- `F(τ) = ∫_{τ₀}^τ ds / v₁(s)²`. -/
def F (v₁ : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ := ∫ s in τ₀..τ, 1 / v₁ s ^ 2

/-- The second solution and its derivative. -/
def v₂ (v₁ : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ := v₁ τ * F v₁ τ₀ τ
def d₂ (v₁ d₁ : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ := d₁ τ * F v₁ τ₀ τ + 1 / v₁ τ

variable (h1 : ∀ τ ∈ Ioo a b, HasDerivAt v₁ (d₁ τ) τ)
  (h2 : ∀ τ ∈ Ioo a b, HasDerivAt d₁ (-(q τ * v₁ τ)) τ)
  (hne : ∀ τ ∈ Ioo a b, v₁ τ ≠ 0) (h0 : τ₀ ∈ Ioo a b)
include h1 hne

lemma cont_inv {τ : ℝ} (hτ : τ ∈ Ioo a b) : ContinuousAt (fun s => 1 / v₁ s ^ 2) τ :=
  continuousAt_const.div ((h1 τ hτ).continuousAt.pow 2) (pow_ne_zero 2 (hne τ hτ))

include h0 in
theorem hasDerivAt_F {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (F v₁ τ₀) (1 / v₁ τ ^ 2) τ := by
  have hsub : uIcc τ₀ τ ⊆ Ioo a b := (ordConnected_Ioo).uIcc_subset h0 hτ
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable fun s hs =>
      (cont_inv h1 hne (hsub hs)).continuousWithinAt)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo (fun s hs => cont_inv h1 hne hs) τ hτ)
    (cont_inv h1 hne hτ)

include h0 in
theorem hasDerivAt_v₂ {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (v₂ v₁ τ₀) (d₂ v₁ d₁ τ₀ τ) τ := by
  have := (h1 τ hτ).mul (hasDerivAt_F h1 hne h0 hτ)
  convert this using 1
  have := hne τ hτ
  unfold d₂; field_simp; ring

include h2 h0 in
/-- **The reduced-order function is a second solution.** -/
theorem hasDerivAt_d₂ {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (d₂ v₁ d₁ τ₀) (-(q τ * v₂ v₁ τ₀ τ)) τ := by
  have hv := hne τ hτ
  have hA := (h2 τ hτ).mul (hasDerivAt_F h1 hne h0 hτ)
  have hB := ((h1 τ hτ).inv hv).const_mul (1 : ℝ)
  have := hA.add hB
  convert this using 1
  unfold v₂; field_simp; ring

omit h1 in
/-- **Wronskian one.** -/
theorem wronskian_one {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    v₁ τ * d₂ v₁ d₁ τ₀ τ - d₁ τ * v₂ v₁ τ₀ τ = 1 := by
  have := hne τ hτ
  unfold d₂ v₂; field_simp; ring

end General

open FormalPhys.BesselModes

theorem bessel_positive_near_zero {ν : ℝ} (hν : Adm ν) (k : ℝ) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ, 0 < v ν k τ := by
  have hc : ContinuousAt (fun τ : ℝ => u ν (k ^ 2 * τ ^ 2)) 0 :=
    ((hasDerivAt_u hν _).continuousAt).comp (by fun_prop)
  have h1 : u ν (k ^ 2 * 0 ^ 2) = 1 := by simp [BesselSecond.u_zero]
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < u ν (k ^ 2 * τ ^ 2) :=
    hc.eventually (lt_mem_nhds (by show (0 : ℝ) < u ν (k ^ 2 * 0 ^ 2); rw [h1]; norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  have hu := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2)
  exact mul_pos (rpow_pos_of_pos hτ.1 _) hu

/-- **A canonically normalized mode for every admissible `ν` (all `ν ≥ 0`).** -/
theorem canonical_mode_all {ν : ℝ} (hν : Adm ν) (k : ℝ) :
    ∃ δ > 0, ∀ τ ∈ Ioo 0 δ,
      let a : ℝ := 1 / Real.sqrt (2 * 1)
      let τ₀ := δ / 2
      ModeNormalization.form
        (a * (v ν k τ - Complex.I * v₂ (v ν k) τ₀ τ))
        (a * (deriv (v ν k) τ - Complex.I * d₂ (v ν k) (deriv (v ν k)) τ₀ τ)) = Complex.I := by
  obtain ⟨δ, hδ, hpos⟩ := bessel_positive_near_zero hν k
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  have hne : ∀ s ∈ Ioo 0 δ, v ν k s ≠ 0 := fun s hs => (hpos s hs).ne'
  have hW := wronskian_one (τ₀ := δ / 2) (d₁ := deriv (v ν k)) hne hτ
  have := ModeNormalization.normalized_mode (v ν k τ) (deriv (v ν k) τ)
    (v₂ (v ν k) (δ / 2) τ) (d₂ (v ν k) (deriv (v ν k)) (δ / 2) τ) (by rw [hW]; norm_num)
  rw [hW] at this
  exact this

/-- The reduced-order function solves the Mukhanov–Sasaki equation on `(0, δ)`. -/
theorem second_solution_all {ν : ℝ} (hν : Adm ν) (k : ℝ) {δ : ℝ}
    (hpos : ∀ τ ∈ Ioo 0 δ, 0 < v ν k τ) {τ : ℝ} (hτ : τ ∈ Ioo 0 δ) :
    HasDerivAt (v₂ (v ν k) (δ / 2)) (d₂ (v ν k) (deriv (v ν k)) (δ / 2) τ) τ ∧
    HasDerivAt (d₂ (v ν k) (deriv (v ν k)) (δ / 2))
      (-((k ^ 2 - (ν ^ 2 - 1 / 4) / τ ^ 2) * v₂ (v ν k) (δ / 2) τ)) τ := by
  have hδ : 0 < δ := hτ.1.trans hτ.2
  have h0 : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have h1 : ∀ s ∈ Ioo 0 δ, HasDerivAt (v ν k) (deriv (v ν k) s) s := fun s hs =>
    (hasDerivAt_v hν k s hs.1).differentiableAt.hasDerivAt
  have h2 : ∀ s ∈ Ioo 0 δ, HasDerivAt (deriv (v ν k))
      (-((k ^ 2 - (ν ^ 2 - 1 / 4) / s ^ 2) * v ν k s)) s := by
    intro s hs
    obtain ⟨v', v'', _, _, hd2, heq⟩ := mode_equation hν k s hs.1
    convert hd2 using 1; linarith
  have hne : ∀ s ∈ Ioo 0 δ, v ν k s ≠ 0 := fun s hs => (hpos s hs).ne'
  exact ⟨hasDerivAt_v₂ h1 hne h0 hτ,
    hasDerivAt_d₂ (q := fun s => k ^ 2 - (ν ^ 2 - 1 / 4) / s ^ 2) h1 h2 hne h0 hτ⟩

end FormalPhys.ReductionOfOrder
