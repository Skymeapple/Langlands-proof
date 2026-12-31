import Mathlib

/-! # The Newtonian limit of relativistic kinetic energy, with an error bound -/

namespace PhysChem

open Real

/-- Lorentz factor. -/
noncomputable def gamma (c v : ℝ) : ℝ := 1 / √(1 - v ^ 2 / c ^ 2)

/-- Relativistic kinetic energy `(γ - 1) m c²`. -/
noncomputable def kineticEnergy (m c v : ℝ) : ℝ := (gamma c v - 1) * m * c ^ 2

theorem gamma_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    1 + x / 2 + 3 / 8 * x ^ 2 ≤ 1 / √(1 - x) ∧ 1 / √(1 - x) ≤ 1 + x / 2 + x ^ 2 := by
  have hx : 0 < 1 - x := by linarith
  have hs : 0 < √(1 - x) := sqrt_pos.mpr hx
  have hsq : √(1 - x) ^ 2 = 1 - x := sq_sqrt hx.le
  have x3 : 0 ≤ x ^ 3 := by positivity
  have x4 : 0 ≤ x ^ 4 := by positivity
  constructor
  · rw [le_div_iff₀ hs]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, hsq]
    nlinarith [mul_nonneg x3 h0, mul_nonneg x4 h0]
  · rw [div_le_iff₀ hs]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hsq]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1), mul_nonneg x3 (sub_nonneg.mpr h1),
      mul_nonneg x4 (sub_nonneg.mpr h1), mul_nonneg x3 h0, sq_nonneg x]

/-- **Newtonian limit with explicit error.** For `v² ≤ c²/2`, relativistic kinetic energy exceeds
`m v²/2` by at least `(3/8) m v⁴/c²` and at most `m v⁴/c²`. -/
theorem kineticEnergy_bounds {m c v : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hv : v ^ 2 ≤ c ^ 2 / 2) :
    3 / 8 * (m * v ^ 4 / c ^ 2) ≤ kineticEnergy m c v - m * v ^ 2 / 2 ∧
      kineticEnergy m c v - m * v ^ 2 / 2 ≤ m * v ^ 4 / c ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  obtain ⟨hl, hu⟩ := gamma_bounds (x := v ^ 2 / c ^ 2) (by positivity)
    (by rw [div_le_iff₀ hc2]; linarith)
  have hmc : 0 ≤ m * c ^ 2 := by positivity
  have hl' := mul_le_mul_of_nonneg_right hl hmc
  have hu' := mul_le_mul_of_nonneg_right hu hmc
  have e1 : v ^ 2 / c ^ 2 * (m * c ^ 2) = m * v ^ 2 := by field_simp
  have e2 : (v ^ 2 / c ^ 2) ^ 2 * (m * c ^ 2) = m * v ^ 4 / c ^ 2 := by field_simp
  have e3 : kineticEnergy m c v = 1 / √(1 - v ^ 2 / c ^ 2) * (m * c ^ 2) - m * c ^ 2 := by
    unfold kineticEnergy gamma; ring
  rw [e3]
  constructor <;> linarith

/-- As `c → ∞`, relativistic kinetic energy tends to `m v²/2`. -/
theorem kineticEnergy_tendsto {m : ℝ} (hm : 0 ≤ m) (v : ℝ) :
    Filter.Tendsto (fun c => kineticEnergy m c v) Filter.atTop (nhds (m * v ^ 2 / 2)) := by
  have hz : Filter.Tendsto (fun c : ℝ => m * v ^ 4 / c ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
  have hev : ∀ᶠ c : ℝ in Filter.atTop, 0 < c ∧ v ^ 2 ≤ c ^ 2 / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (2 * |v| + 1)] with c hc
    have := abs_nonneg v
    refine ⟨by linarith, ?_⟩
    rw [← sq_abs v]; nlinarith
  have hs : Filter.Tendsto (fun c => kineticEnergy m c v - m * v ^ 2 / 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · filter_upwards [hev] with c hc
      exact le_trans (by have := hc.1; positivity) (kineticEnergy_bounds hm hc.1 hc.2).1
    · filter_upwards [hev] with c hc
      exact (kineticEnergy_bounds hm hc.1 hc.2).2
  have := hs.add_const (m * v ^ 2 / 2)
  simpa only [sub_add_cancel, zero_add] using this

end PhysChem
