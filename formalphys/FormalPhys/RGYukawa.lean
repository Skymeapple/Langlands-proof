import Mathlib

/-!
# Exact solution of the one-loop gauge–Yukawa system and the quasi-fixed point

At one loop the top Yukawa `Y = y_t²` and the strong coupling `G = g₃²` run as
`G' = −c G²` and `Y' = Y (a Y − b G)` (with `t = ln μ` up to `16π²`, and in the
Standard Model, with the other couplings neglected, `a = 9`, `b = 16`, `c = 14`). This coupled nonlinear system is solved
exactly:

* `gauge_solution`: `G(t) = G₀/(1 + cG₀t)`;
* `hasDerivAt_E`: `E(t) = (1 + cG₀t)^{−b/c}` solves `E' = −b G E`;
* `yukawa_solution`: for any antiderivative `F` of `E` with `F(0) = 0`,
  `Y(t) = Y₀E(t)/(1 − aY₀F(t))` solves `Y' = Y(aY − bG)` with `Y(0) = Y₀`;
* `quasi_fixed_point`: running towards the infrared (`F(t) < 0`), every positive initial
  value gives `Y(t) < E(t)/(a|F(t)|)`: the low-energy Yukawa is bounded **independently of
  its high-scale value** (the Pendleton–Ross/Hill infrared quasi-fixed point that
  predicted a heavy top quark), and `quasi_fixed_limit`: as `Y₀ → ∞` it tends to that
  bound.
-/

open Filter Topology Real

namespace FormalPhys.RGYukawa

variable {a b c G₀ : ℝ}

/-- The running gauge coupling. -/
noncomputable def G (c G₀ t : ℝ) : ℝ := G₀ / (1 + c * G₀ * t)

theorem gauge_solution {t : ℝ} (ht : 0 < 1 + c * G₀ * t) :
    HasDerivAt (G c G₀) (-c * G c G₀ t ^ 2) t := by
  have h := ((hasDerivAt_id t).const_mul (c * G₀)).const_add 1
  have := (hasDerivAt_const t G₀).div h ht.ne'
  convert this using 1
  · unfold G; field_simp [ht.ne']; ring

/-- The Yukawa integrating factor. -/
noncomputable def E (b c G₀ t : ℝ) : ℝ := (1 + c * G₀ * t) ^ (-b / c)

theorem hasDerivAt_E (hc : c ≠ 0) {t : ℝ} (ht : 0 < 1 + c * G₀ * t) :
    HasDerivAt (E b c G₀) (-b * G c G₀ t * E b c G₀ t) t := by
  have h := ((hasDerivAt_id t).const_mul (c * G₀)).const_add 1
  have := h.rpow_const (p := -b / c) (Or.inl ht.ne')
  convert this using 1
  unfold E G
  simp only [id]
  rw [Real.rpow_sub ht, Real.rpow_one]
  field_simp
  ring

/-- **The exact Yukawa solution.** -/
theorem yukawa_solution (hc : c ≠ 0) {Y₀ : ℝ} {F : ℝ → ℝ} {t : ℝ}
    (ht : 0 < 1 + c * G₀ * t) (hF : HasDerivAt F (E b c G₀ t) t)
    (hD : 1 - a * Y₀ * F t ≠ 0) :
    HasDerivAt (fun s => Y₀ * E b c G₀ s / (1 - a * Y₀ * F s))
      ((Y₀ * E b c G₀ t / (1 - a * Y₀ * F t)) *
        (a * (Y₀ * E b c G₀ t / (1 - a * Y₀ * F t)) - b * G c G₀ t)) t := by
  have hE := hasDerivAt_E (b := b) hc ht
  have hden := (hF.const_mul (a * Y₀)).const_sub 1
  have := (hE.const_mul Y₀).div hden hD
  convert this using 1
  field_simp
  ring

theorem yukawa_initial {Y₀ : ℝ} {F : ℝ → ℝ} (hF0 : F 0 = 0) :
    Y₀ * E b c G₀ 0 / (1 - a * Y₀ * F 0) = Y₀ := by
  simp [E, hF0]

/-- **Infrared quasi-fixed point**: the low-energy Yukawa is bounded independently of the
initial value. -/
theorem quasi_fixed_point (ha : 0 < a) {Y₀ Et Ft : ℝ} (hY : 0 < Y₀) (hE : 0 < Et) (hF : Ft < 0) :
    Y₀ * Et / (1 - a * Y₀ * Ft) < Et / (a * -Ft) := by
  have h1 : 0 < 1 - a * Y₀ * Ft := by nlinarith [mul_pos ha hY]
  have h2 : 0 < a * -Ft := by nlinarith
  rw [div_lt_div_iff h1 h2]
  nlinarith [mul_pos hY hE, mul_pos (mul_pos hY hE) h2]

/-- As `Y₀ → ∞` the low-energy value tends to the quasi-fixed point. -/
theorem quasi_fixed_limit (ha : 0 < a) {Et Ft : ℝ} (hF : Ft < 0) :
    Tendsto (fun Y₀ : ℝ => Y₀ * Et / (1 - a * Y₀ * Ft)) atTop (𝓝 (Et / (a * -Ft))) := by
  have hk : 0 < a * -Ft := by nlinarith
  have hinv : Tendsto (fun Y₀ : ℝ => Y₀⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun Y₀ : ℝ => Et / (Y₀⁻¹ + a * -Ft)) atTop (𝓝 (Et / (0 + a * -Ft))) :=
    (tendsto_const_nhds.div (hinv.add tendsto_const_nhds) (by simpa using hk.ne'))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y₀ hY
  field_simp
  ring

end FormalPhys.RGYukawa
