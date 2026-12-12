import Mathlib

/-!
# Press–Schechter halo statistics

In the Press–Schechter / excursion-set theory a region of mass `M` whose linear overdensity,
Gaussian with variance `σ²(M)`, exceeds the collapse threshold `δ_c` (`SphericalCollapse`) is in
a halo.  With the peak height `ν = δ_c/σ(M)`:

* `mult ν = √(2/π) e^{−ν²/2}` is the excursion-set multiplicity function, i.e. twice the
  Gaussian density of `ν`; its integral is **one**, so every mass element ends in a halo
  (`integral_mult`), while the naive Press–Schechter count `P(δ > δ_c)`, without the
  excursion-set factor `2`, misses half of the mass (`naive_half`);
* `collapsed ν = 1 − ∫₀^ν mult` is the collapsed mass fraction: `collapsed 0 = 1`, it decreases
  with derivative `−mult` (`hasDerivAt_collapsed`, `collapsed_antitone`), lies in `(0, 1]`, and
  tends to `0` for rare peaks `ν → ∞` (`collapsed_tendsto`);
* for a power-law spectrum `σ(M) = (M/M_*)^{−α}` the halo mass function
  `n(M) = (ρ̄/M) mult(ν) dν/dM` (`massFunction`) accounts for the whole mean density:
  `∫₀^∞ M n(M) dM = ρ̄` (`mass_conservation`).
-/

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral

namespace FormalPhys.PressSchechter

/-- The excursion-set multiplicity function `√(2/π) e^{−ν²/2}`. -/
def mult (ν : ℝ) : ℝ := √(2 / π) * exp (-(1 / 2) * ν ^ 2)

theorem continuous_mult : Continuous mult := by unfold mult; fun_prop

theorem mult_pos (ν : ℝ) : 0 < mult ν :=
  mul_pos (sqrt_pos.2 (div_pos two_pos pi_pos)) (exp_pos _)

theorem integrableOn_mult : IntegrableOn mult (Ioi 0) :=
  ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 / π))).integrableOn

/-- **All mass is in halos**: `∫₀^∞ mult = 1`. -/
theorem integral_mult : ∫ ν in Ioi 0, mult ν = 1 := by
  unfold mult
  rw [integral_mul_left, integral_gaussian_Ioi, ← mul_div_assoc,
    ← sqrt_mul (div_pos two_pos pi_pos).le]
  have : 2 / π * (π / (1 / 2)) = 4 := by field_simp; ring
  rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

/-- Without the excursion-set factor `2`, Press–Schechter accounts for half the mass. -/
theorem naive_half : ∫ ν in Ioi 0, mult ν / 2 = 1 / 2 := by
  rw [MeasureTheory.integral_div, integral_mult]

/-- The collapsed mass fraction. -/
def collapsed (ν : ℝ) : ℝ := 1 - ∫ x in (0)..ν, mult x

theorem collapsed_zero : collapsed 0 = 1 := by simp [collapsed]

theorem hasDerivAt_collapsed (ν : ℝ) : HasDerivAt collapsed (-mult ν) ν := by
  have h := integral_hasDerivAt_right (continuous_mult.intervalIntegrable 0 ν)
    continuous_mult.aestronglyMeasurable.stronglyMeasurableAtFilter continuous_mult.continuousAt
  simpa [collapsed] using h.const_sub 1

theorem collapsed_antitone : StrictAnti collapsed :=
  strictAnti_of_deriv_neg fun ν => by
    rw [(hasDerivAt_collapsed ν).deriv]; exact neg_neg_of_pos (mult_pos ν)

/-- The collapsed fraction equals the excursion-set tail `∫_ν^∞ mult`. -/
theorem collapsed_eq_tail {ν : ℝ} (hν : 0 ≤ ν) : collapsed ν = ∫ x in Ioi ν, mult x := by
  have hu : Ioc 0 ν ∪ Ioi ν = Ioi 0 := Ioc_union_Ioi_eq_Ioi hν
  have h := integral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrableOn_mult.mono_set Ioc_subset_Ioi_self)
    (integrableOn_mult.mono_set (Ioi_subset_Ioi hν))
  rw [hu, integral_mult] at h
  rw [collapsed, intervalIntegral.integral_of_le hν]
  linarith

/-- Rare peaks: the collapsed fraction vanishes as `ν → ∞`. -/
theorem collapsed_tendsto : Tendsto collapsed atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_mult tendsto_id
  rw [integral_mult] at h
  have := h.const_sub 1
  simpa [collapsed] using this

theorem collapsed_pos (ν : ℝ) : 0 < collapsed ν := by
  by_contra hle
  push_neg at hle
  have h1 : collapsed (ν + 1) < collapsed ν := collapsed_antitone (by linarith)
  have hlim := collapsed_tendsto
  have hev : ∀ᶠ μ in atTop, collapsed μ ≤ collapsed (ν + 1) :=
    eventually_atTop.2 ⟨ν + 1, fun μ hμ => collapsed_antitone.antitone hμ⟩
  have := le_of_tendsto hlim hev
  linarith

/-! ### The halo mass function for a power-law spectrum -/

/-- `n(M) = (ρ̄/M) mult(ν) dν/dM` with `ν = M^α` (units `M_* = δ_c = 1`). -/
def massFunction (ρ α M : ℝ) : ℝ := ρ / M * (mult (M ^ α) * (α * M ^ (α - 1)))

/-- **Mass conservation**: halos of all masses contain the whole mean density. -/
theorem mass_conservation (ρ : ℝ) {α : ℝ} (hα : 0 < α) :
    ∫ M in Ioi 0, M * massFunction ρ α M = ρ := by
  have h := integral_comp_rpow_Ioi mult hα.ne'
  rw [integral_mult, abs_of_pos hα] at h
  have e : EqOn (fun M => M * massFunction ρ α M)
      (fun M => ρ * ((α * M ^ (α - 1)) • mult (M ^ α))) (Ioi 0) := by
    intro M hM
    have hM' : M ≠ 0 := (mem_Ioi.1 hM).ne'
    simp only [massFunction, smul_eq_mul]
    rw [← mul_assoc, mul_div_cancel₀ ρ hM']
    ring
  rw [setIntegral_congr measurableSet_Ioi e, integral_mul_left, h, mul_one]

end FormalPhys.PressSchechter
