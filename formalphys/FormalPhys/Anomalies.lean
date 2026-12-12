import Mathlib

/-!
# Standard Model: gauge-anomaly cancellation and charge quantization

One generation of left-handed Weyl fermions with hypercharges `Y` (convention
`Q = T₃ + Y`): quark doublet `Q` (3 colours × 2), anti-up `uᶜ` (3), anti-down `dᶜ` (3),
lepton doublet `L` (2), positron `eᶜ` (1).

* With the observed hypercharges all gauge anomalies cancel: `U(1)³`, gravitational
  `U(1)`, `SU(3)²U(1)`, `SU(2)²U(1)`, `SU(3)³`, and Witten's `SU(2)` anomaly
  (an even number of doublets).
* **Conversely**, normalising `Y(eᶜ) = 1`, anomaly cancellation *forces* every other
  hypercharge (up to the `u ↔ d` naming): charges are quantized in thirds, and
  `Q(proton) = −Q(electron)` exactly, so atoms are neutral.
-/

namespace FormalPhys.Anomalies

/-- Anomaly coefficients for hypercharges `(yQ, yu, yd, yL, ye)`. -/
def cubic (yQ yu yd yL ye : ℚ) : ℚ := 6 * yQ ^ 3 + 3 * yu ^ 3 + 3 * yd ^ 3 + 2 * yL ^ 3 + ye ^ 3
def grav (yQ yu yd yL ye : ℚ) : ℚ := 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye
def su3 (yQ yu yd : ℚ) : ℚ := 2 * yQ + yu + yd
def su2 (yQ yL : ℚ) : ℚ := 3 * yQ + yL

/-- The Standard Model hypercharges cancel every anomaly. -/
theorem sm_anomaly_free :
    cubic (1/6) (-2/3) (1/3) (-1/2) 1 = 0 ∧ grav (1/6) (-2/3) (1/3) (-1/2) 1 = 0 ∧
    su3 (1/6) (-2/3) (1/3) = 0 ∧ su2 (1/6) (-1/2) = 0 := by
  norm_num [cubic, grav, su3, su2]

/-- `SU(3)³`: triplets (2 from `Q`) balance antitriplets (`uᶜ`, `dᶜ`); Witten `SU(2)`:
the number of doublets per generation (3 from `Q`, 1 from `L`) is even. -/
theorem su3_cubed_and_witten : (2 : ℤ) - 2 = 0 ∧ Even (3 + 1 : ℕ) := by decide

/-- **Anomaly cancellation determines the hypercharges.** With `Y(eᶜ) = 1`, the four
conditions force `yQ = 1/6`, `yL = −1/2` and `{yu, yd} = {−2/3, 1/3}`. -/
theorem hypercharges_forced (yQ yu yd yL : ℚ)
    (h3 : su3 yQ yu yd = 0) (h2 : su2 yQ yL = 0) (hg : grav yQ yu yd yL 1 = 0)
    (hc : cubic yQ yu yd yL 1 = 0) :
    yQ = 1/6 ∧ yL = -1/2 ∧ ((yu = -2/3 ∧ yd = 1/3) ∨ (yu = 1/3 ∧ yd = -2/3)) := by
  unfold su3 su2 grav cubic at *
  have hL : yL = -1/2 := by linarith
  have hQ : yQ = 1/6 := by linarith
  have hs : yd = -1/3 - yu := by subst hQ; linarith
  subst hL hQ hs
  have : (yu + 2/3) * (yu - 1/3) = 0 := by nlinarith [hc]
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨rfl, rfl, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨rfl, rfl, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Electric charges `Q = T₃ + Y`. -/
theorem charges :
    (1/2 + 1/6 : ℚ) = 2/3 ∧ (-1/2 + 1/6 : ℚ) = -1/3 ∧ (1/2 + -1/2 : ℚ) = 0 ∧
    (-1/2 + -1/2 : ℚ) = -1 := by norm_num

/-- Proton (`uud`) and neutron (`udd`) charges; hydrogen is exactly neutral. -/
theorem hadron_charges :
    (2/3 + 2/3 + -1/3 : ℚ) = 1 ∧ (2/3 + -1/3 + -1/3 : ℚ) = 0 ∧ (1 + -1 : ℚ) = 0 := by
  norm_num

end FormalPhys.Anomalies
