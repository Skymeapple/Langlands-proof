import FormalPhys.BoltzmannHierarchy

/-!
# The photon hierarchy with a time-dependent opacity, and the visibility function

Around recombination the scattering rate `κ(η) = a n_e σ_T` changes in time. With optical depth
`τ` (`τ' = κ`), each multipole of the photon hierarchy is damped by `−κ(η) Θ_ℓ`. This module
proves, for **any** opacity history:

* `opacity_hierarchy`: `Θ_ℓ(η) = e^{−τ(η)} j_ℓ(kη)` solves
  `Θ_{ℓ+1}' = k/(2ℓ+3)((ℓ+1)Θ_ℓ − (ℓ+2)Θ_{ℓ+2}) − κ(η) Θ_{ℓ+1}` for every `ℓ`;
* `opacity_monopole`: the monopole equation `Θ₀' = −k Θ₁ − κ Θ₀`;
* `superposition`: solutions with the same `k` and opacity form a vector space;
* `visibility_integral`: the visibility function `g = κ e^{−τ}` satisfies
  **`∫_{η₀}^{η} g = e^{−τ(η₀)} − e^{−τ(η)}`**, so when the universe is opaque early and
  transparent today it is a probability density for the last-scattering time;
* `visibility_nonneg`: `g ≥ 0` for non-negative opacity.
-/

noncomputable section

open Real

namespace FormalPhys.OpacityHierarchy

open FormalPhys.BoltzmannHierarchy

/-- **The hierarchy with any opacity history.** -/
theorem opacity_hierarchy {k η : ℝ} {τ κ : ℝ → ℝ} (hτ : HasDerivAt τ (κ η) η) (hk : k ≠ 0)
    (hη : η ≠ 0) (l : ℕ) :
    let Θ := fun (n : ℕ) (η : ℝ) => exp (-τ η) * sb n (k * η)
    HasDerivAt (Θ (l + 1))
      (k / (2 * (l + 1 : ℕ) + 1) * ((l + 1 : ℕ) * Θ l η - (l + 2 : ℕ) * Θ (l + 2) η)
        - κ η * Θ (l + 1) η) η := by
  intro Θ
  have he : HasDerivAt (fun η => exp (-τ η)) (exp (-τ η) * (-κ η)) η := hτ.neg.exp
  have h := he.mul (free_streaming hk hη l)
  convert h using 1
  simp only [Θ]
  ring

/-- The monopole with opacity. -/
theorem opacity_monopole {k η : ℝ} {τ κ : ℝ → ℝ} (hτ : HasDerivAt τ (κ η) η) (hk : k ≠ 0)
    (hη : η ≠ 0) :
    HasDerivAt (fun η => exp (-τ η) * sb 0 (k * η))
      (-k * (exp (-τ η) * sb 1 (k * η)) - κ η * (exp (-τ η) * sb 0 (k * η))) η := by
  have he : HasDerivAt (fun η => exp (-τ η)) (exp (-τ η) * (-κ η)) η := hτ.neg.exp
  have h := he.mul (free_streaming_zero hk hη)
  convert h using 1
  ring

/-- **Superposition**: the solution set of one equation of the hierarchy is a vector space. -/
theorem superposition {η a b c₁ c₂ : ℝ} {f g : ℝ → ℝ} (hf : HasDerivAt f (c₁) η)
    (hg : HasDerivAt g (c₂) η) :
    HasDerivAt (fun η => a * f η + b * g η) (a * c₁ + b * c₂) η :=
  (hf.const_mul a).add (hg.const_mul b)

/-- The visibility function. -/
def visibility (τ κ : ℝ → ℝ) (η : ℝ) : ℝ := κ η * exp (-τ η)

theorem visibility_nonneg {τ κ : ℝ → ℝ} (hκ : ∀ η, 0 ≤ κ η) (η : ℝ) :
    0 ≤ visibility τ κ η :=
  mul_nonneg (hκ η) (exp_pos _).le

/-- **Integral of the visibility function.** -/
theorem visibility_integral {τ κ : ℝ → ℝ} (hτ : ∀ η, HasDerivAt τ (κ η) η)
    (hκ : Continuous κ) (η₀ η : ℝ) :
    ∫ s in η₀..η, visibility τ κ s = exp (-τ η₀) - exp (-τ η) := by
  have hd : ∀ s ∈ Set.uIcc η₀ η,
      HasDerivAt (fun s => -exp (-τ s)) (visibility τ κ s) s := by
    intro s _
    have := ((hτ s).neg.exp).neg
    convert this using 1
    simp [visibility]; ring
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun s => (hτ s).continuousAt
  have hint : IntervalIntegrable (visibility τ κ) MeasureTheory.volume η₀ η :=
    (hκ.mul (continuous_exp.comp hτc.neg)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

end FormalPhys.OpacityHierarchy
