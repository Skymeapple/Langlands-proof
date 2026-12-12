import Mathlib

/-!
# Two-coupling renormalization group: gauge–Yukawa running

One-loop running of a gauge coupling `g` and a Yukawa coupling `y` (`t = log μ`):

  `g' = −b g³`,  `y' = y (a y² − c g²)`.

* `ratio_flow`: the ratio `ρ = y²/g²` obeys `ρ' = 2g²ρ(aρ − c + b)`;
* `fixed_ratio`: the line `y = √ρ* g` with `ρ* = (c − b)/a` is an exact solution
  (the Pendleton–Ross fixed ratio) whenever `g` runs;
* `deviation_flow`, `ir_attractive`: `(ρ − ρ*)' = 2ag²ρ(ρ − ρ*)`, so for `a > 0` and `ρ ≥ 0`
  the squared deviation grows towards the ultraviolet, i.e. `ρ` is attracted to `ρ*` towards
  the infrared.
-/

open Real

namespace FormalPhys.RGTwo

/-- **The ratio flow.** -/
theorem ratio_flow (a b c : ℝ) (g y : ℝ → ℝ) (t : ℝ) (hg0 : g t ≠ 0)
    (hg : HasDerivAt g (-b * g t ^ 3) t) (hy : HasDerivAt y (y t * (a * y t ^ 2 - c * g t ^ 2)) t) :
    HasDerivAt (fun t => y t ^ 2 / g t ^ 2)
      (2 * g t ^ 2 * (y t ^ 2 / g t ^ 2) * (a * (y t ^ 2 / g t ^ 2) - c + b)) t := by
  have := (hy.pow 2).div (hg.pow 2) (pow_ne_zero 2 hg0)
  convert this using 1
  field_simp; ring

/-- **The Pendleton–Ross fixed ratio** is an exact solution. -/
theorem fixed_ratio (a b c : ℝ) (ha : a ≠ 0) (hρ : 0 ≤ (c - b) / a) (g : ℝ → ℝ) (t : ℝ)
    (hg : HasDerivAt g (-b * g t ^ 3) t) :
    let y := fun t => Real.sqrt ((c - b) / a) * g t
    HasDerivAt y (y t * (a * y t ^ 2 - c * g t ^ 2)) t := by
  intro y
  have hs := Real.sq_sqrt hρ
  convert hg.const_mul (Real.sqrt ((c - b) / a)) using 1
  simp only [y]
  have : a * (Real.sqrt ((c - b) / a) * g t) ^ 2 - c * g t ^ 2 = -b * g t ^ 2 := by
    rw [mul_pow, hs]; field_simp; ring
  rw [this]; ring

/-- The deviation from the fixed ratio. -/
theorem deviation_flow (a b c ρ G : ℝ) (ha : a ≠ 0) :
    2 * G * ρ * (a * ρ - c + b) = 2 * a * G * ρ * (ρ - (c - b) / a) := by
  field_simp; ring

/-- **Infrared attraction:** along any ratio flow with `a > 0` and `ρ ≥ 0`, the squared
deviation `(ρ − ρ*)²` is non-decreasing in `t`, i.e. non-increasing towards the infrared. -/
theorem ir_attractive (a b c : ℝ) (ha : 0 < a) (ρ G : ℝ → ℝ)
    (hρ : ∀ t, HasDerivAt ρ (2 * G t * ρ t * (a * ρ t - c + b)) t)
    (hpos : ∀ t, 0 ≤ ρ t) (hG : ∀ t, 0 ≤ G t) :
    Monotone (fun t => (ρ t - (c - b) / a) ^ 2) := by
  have hd : ∀ t, HasDerivAt (fun t => (ρ t - (c - b) / a) ^ 2)
      (2 * (ρ t - (c - b) / a) * (2 * a * G t * ρ t * (ρ t - (c - b) / a))) t := by
    intro t
    have := ((hρ t).sub_const ((c - b) / a)).pow 2
    convert this using 1
    rw [deviation_flow a b c (ρ t) (G t) ha.ne']; push_cast; ring
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  have : 0 ≤ a * G t * ρ t := mul_nonneg (mul_nonneg ha.le (hG t)) (hpos t)
  nlinarith [sq_nonneg (ρ t - (c - b) / a)]

end FormalPhys.RGTwo
