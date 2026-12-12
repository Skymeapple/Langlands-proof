import Mathlib

/-!
# One-loop running of the Higgs quartic coupling

With `t = log μ` and `κ = 1/(16π²)`, the one-loop Standard Model running of the Higgs quartic
`λ` and the top Yukawa `y` (gauge couplings switched off) is
`λ' = κ(24λ² + 12λy² − 6y⁴)`, `y' = (9/2)κ y³`.

* `landau_pole`: with `y = 0`, `λ(t) = λ₀/(1 − 24κλ₀t)` solves `λ' = 24κλ²` and **diverges at
  `t* = 1/(24κλ₀)`** (the Landau pole: the triviality bound on the Higgs mass);
* `top_destabilizes`: at `λ = 0` the top loop drives `λ' = −6κy⁴ < 0`, so `λ` turns negative
  (the origin of vacuum metastability);
* `ratio_flow`: the ratio `r = λ/y²` obeys `r' = κy²(24r² + 3r − 6)`;
* `fixed_ratio`: `r* = (−3 + √585)/48 ≈ 0.441` is its positive fixed point, **infrared
  attractive** (`fixed_ratio_attractive`: the flow `24r² + 3r − 6` has positive slope there,
  so toward the infrared, `t → −∞`, `r` approaches `r*`).
-/

noncomputable section

namespace FormalPhys.HiggsRG

open Real

/-- One-loop beta function of the quartic. -/
def betaL (κ l y : ℝ) : ℝ := κ * (24 * l ^ 2 + 12 * l * y ^ 2 - 6 * y ^ 4)

/-- One-loop beta function of the top Yukawa. -/
def betaY (κ y : ℝ) : ℝ := 9 / 2 * κ * y ^ 3

/-- **Landau pole.** -/
theorem landau_pole (κ l₀ t : ℝ) (ht : 24 * κ * l₀ * t ≠ 1) :
    HasDerivAt (fun s => l₀ / (1 - 24 * κ * l₀ * s))
      (betaL κ (l₀ / (1 - 24 * κ * l₀ * t)) 0) t := by
  have hne : 1 - 24 * κ * l₀ * t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have hd : HasDerivAt (fun s => 1 - 24 * κ * l₀ * s) (-(24 * κ * l₀)) t := by
    simpa using ((hasDerivAt_id t).const_mul (24 * κ * l₀)).const_sub 1
  convert (hasDerivAt_const t l₀).div hd hne using 1
  unfold betaL; field_simp; ring

theorem landau_diverges {κ l₀ : ℝ} (hκ : 0 < κ) (hl : 0 < l₀) :
    Filter.Tendsto (fun s => l₀ / (1 - 24 * κ * l₀ * s))
      (nhdsWithin (1 / (24 * κ * l₀)) (Set.Iio (1 / (24 * κ * l₀)))) Filter.atTop := by
  have hc : 0 < 24 * κ * l₀ := by positivity
  have h1 : Filter.Tendsto (fun s => 1 - 24 * κ * l₀ * s)
      (nhdsWithin (1 / (24 * κ * l₀)) (Set.Iio (1 / (24 * κ * l₀)))) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Filter.Tendsto (fun s => 1 - 24 * κ * l₀ * s) (nhds (1 / (24 * κ * l₀)))
          (nhds (1 - 24 * κ * l₀ * (1 / (24 * κ * l₀)))) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).tendsto _
      rw [mul_one_div_cancel hc.ne', sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_Ioi, sub_pos]
      have := (lt_div_iff hc).1 hs
      linarith [mul_comm s (24 * κ * l₀)]
  exact (tendsto_inv_zero_atTop.comp h1).const_mul_atTop hl |>.congr fun s => by
    simp [div_eq_mul_inv]

/-- At `λ = 0` the top loop drives the quartic negative. -/
theorem top_destabilizes {κ y : ℝ} (hκ : 0 < κ) (hy : y ≠ 0) : betaL κ 0 y < 0 := by
  unfold betaL
  have : 0 < y ^ 4 := by positivity
  nlinarith

/-- The ratio `r = λ/y²` flows by `r' = κy²(24r² + 3r − 6)`. -/
theorem ratio_flow {κ l y l' y' : ℝ} (hy : y ≠ 0) (hl : l' = betaL κ l y) (hy' : y' = betaY κ y) :
    (l' * y ^ 2 - l * (2 * y * y')) / (y ^ 2) ^ 2 =
      κ * y ^ 2 * (24 * (l / y ^ 2) ^ 2 + 3 * (l / y ^ 2) - 6) := by
  subst hl hy'; unfold betaL betaY; field_simp; ring

/-- The positive fixed ratio. -/
def rstar : ℝ := (-3 + √585) / 48

theorem fixed_ratio : 24 * rstar ^ 2 + 3 * rstar - 6 = 0 := by
  unfold rstar
  have h : √585 ^ 2 = 585 := sq_sqrt (by norm_num)
  nlinarith [h]

theorem rstar_pos : 0 < rstar := by
  unfold rstar
  have : (3 : ℝ) < √585 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The fixed point is ultraviolet repulsive, i.e. infrared attractive. -/
theorem fixed_ratio_attractive : 0 < 48 * rstar + 3 := by linarith [rstar_pos]

end FormalPhys.HiggsRG

end
