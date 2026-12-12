import Mathlib

/-!
# Relativistic hydrogen: Dirac–Coulomb states with two radial nodes (`n_r = 2`)

The `n_r = 2` companion of `DiracNodes.lean` (`3s₁/₂`, `3p₁/₂`, `4p₃/₂`, …). With
`γ = √(κ² − a²)`, `N = 2 + γ`, `S = √(N² + a²)`, the Sommerfeld–Dirac energy is
`E = mN/S`, and with `λ = ma/S`, `c = a/(N + S)` the functions

  `G = r^γ e^{−λr} (A₀ + A₁ r + A₂ r²)`,  `F = r^γ e^{−λr} (B₀ + B₁ r + B₂ r²)`

with the polynomial coefficients below solve both radial Dirac equations
(`radial_dirac_node2`). The coefficients were found by solving the three-term recursion
in SymPy; the eight coefficient identities (`coeffs2`) are four `ring` identities and four
`linear_combination` certificates modulo `γ² = κ² − a²`, `S² = N² + a²` and the defining
relations of `E`, `λ`, `c` (generator: `tools/dirac_node2_certificates.py`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace FormalPhys.DiracNodes2

open Real

/-- **The coefficient identities** for `n_r = 2`. -/
theorem coeffs2 (g S E L c k a m : ℝ) (hg : g ^ 2 = k ^ 2 - a ^ 2)
    (hS : S ^ 2 = (2 + g) ^ 2 + a ^ 2) (hE : E * S = m * (2 + g)) (hL : L * S = m * a)
    (hc : c * (2 + g + S) = a) (hS0 : 0 < S) (hg0 : 0 ≤ g) :
    let D := a * c + g + k + 2
    let A0 := -a * D * (a ^ 2 + g ^ 2 + 2 * g - k ^ 2 + 1)
    let A1 := -D * (-E*a^2 + E*g^2 + E*g - E*k^2 + E*k + 2*L*a*g + L*a + a^2*m + g^2*m + g*m - k^2*m + k*m)
    let A2 := (2*E^2*a*g + 2*E^2*a*k + E^2*a + 2*E*L*a^2 - 2*E*L*g^2 - 2*E*L*g*k - 2*E*L*g - 2*E*L*k + 2*E*a*g*m + 2*E*a*k*m - 2*L^2*a*g - L^2*a - 2*L*g^2*m - 2*L*g*k*m - 2*L*g*m - 2*L*k*m - a*m^2)
    let B0 := -(g + k) * D * (a ^ 2 + g ^ 2 + 2 * g - k ^ 2 + 1)
    let B1 := D * (2*E*a*g + 2*E*a*k + E*a + L*a^2 - L*g^2 - 2*L*g*k - L*g - L*k^2 - L*k - a*m)
    let B2 := -c * A2
    ((g + k) * A0 - a * B0 = 0 ∧ (g + 1 + k) * A1 - L * A0 - (E + m) * B0 - a * B1 = 0 ∧ (g + 2 + k) * A2 - L * A1 - (E + m) * B1 - a * B2 = 0 ∧ -L * A2 - (E + m) * B2 = 0) ∧
    ((g - k) * B0 + a * A0 = 0 ∧ (g + 1 - k) * B1 - L * B0 + (E - m) * A0 + a * A1 = 0 ∧ (g + 2 - k) * B2 - L * B1 + (E - m) * A1 + a * A2 = 0 ∧ -L * B2 + (E - m) * A2 = 0) := by
  intro D A0 A1 A2 B0 B1 B2
  have g1_0 : (g + k) * A0 - a * B0 = 0 := by
    simp only [A0, A1, A2, B0, B1, B2, D]; ring
  have g1_1 : (g + 1 + k) * A1 - L * A0 - (E + m) * B0 - a * B1 = 0 := by
    simp only [A0, A1, A2, B0, B1, B2, D]; ring
  have g1_2 : (g + 2 + k) * A2 - L * A1 - (E + m) * B1 - a * B2 = 0 := by
    simp only [A0, A1, A2, B0, B1, B2, D]; ring
  have g1_3 : -L * A2 - (E + m) * B2 = 0 := by
    have hM : (S^6*(S + g + 2)) ≠ 0 := by positivity
    have h : (S^6*(S + g + 2)) * (-L * A2 - (E + m) * B2) = 0 := by
      simp only [A0, A1, A2, B0, B1, B2, D]
      linear_combination (S^3*(S + g + 2)*(2*E^2*S^2*a*c*g + 2*E^2*S^2*a*c*k + E^2*S^2*a*c + 2*E*L*S^2*a^2*c - 2*E*L*S^2*a*g - 2*E*L*S^2*a*k - E*L*S^2*a - 2*E*L*S^2*c*g^2 - 2*E*L*S^2*c*g*k - 2*E*L*S^2*c*g - 2*E*L*S^2*c*k + 4*E*S^2*a*c*g*m + 4*E*S^2*a*c*k*m + E*S^2*a*c*m + 2*E*S*a*c*g^2*m + 2*E*S*a*c*g*k*m + 5*E*S*a*c*g*m + 4*E*S*a*c*k*m + 2*E*S*a*c*m - 2*L^2*S^2*a^2 - 2*L^2*S^2*a*c*g - L^2*S^2*a*c + 2*L^2*S^2*g^2 + 2*L^2*S^2*g*k + 2*L^2*S^2*g + 2*L^2*S^2*k + 2*L*S^2*a^2*c*m - 2*L*S^2*a*g*m - 2*L*S^2*a*k*m - 4*L*S^2*c*g^2*m - 4*L*S^2*c*g*k*m - 4*L*S^2*c*g*m - 4*L*S^2*c*k*m + 2*L*S*a^2*c*g*m + 4*L*S*a^2*c*m - 2*L*S*a*g^2*m - 2*L*S*a*g*k*m - 5*L*S*a*g*m - 4*L*S*a*k*m - 2*L*S*a*m - 2*L*S*c*g^3*m - 2*L*S*c*g^2*k*m - 6*L*S*c*g^2*m - 6*L*S*c*g*k*m - 4*L*S*c*g*m - 4*L*S*c*k*m + 2*S^2*a*c*g*m^2 + 2*S^2*a*c*k*m^2 - S^2*a*c*m^2 + 4*S*a*c*g^2*m^2 + 4*S*a*c*g*k*m^2 + 9*S*a*c*g*m^2 + 8*S*a*c*k*m^2 + 2*S*a*c*m^2 + 2*a*c*g^3*m^2 + 2*a*c*g^2*k*m^2 + 9*a*c*g^2*m^2 + 8*a*c*g*k*m^2 + 12*a*c*g*m^2 + 8*a*c*k*m^2 + 4*a*c*m^2)) * hE + (-S^3*(S + g + 2)*(-2*L^2*S^2*a*g - L^2*S^2*a + 2*L*S^2*a*c*g*m + L*S^2*a*c*m - 2*L*S^2*g^2*m - 2*L*S^2*g*k*m - 2*L*S^2*g*m - 2*L*S^2*k*m + 3*L*S*a^2*m + 2*L*S*a*c*g^2*m + 5*L*S*a*c*g*m + 2*L*S*a*c*m - 2*L*S*g^3*m - 2*L*S*g^2*k*m - 6*L*S*g^2*m - 6*L*S*g*k*m - 4*L*S*g*m - 4*L*S*k*m - S^2*a*m^2 + 2*S^2*c*g^2*m^2 + 2*S^2*c*g*k*m^2 + 2*S^2*c*g*m^2 + 2*S^2*c*k*m^2 - 3*S*a^2*c*m^2 + 2*S*a*g*m^2 + 2*S*a*k*m^2 + 4*S*c*g^3*m^2 + 4*S*c*g^2*k*m^2 + 12*S*c*g^2*m^2 + 12*S*c*g*k*m^2 + 8*S*c*g*m^2 + 8*S*c*k*m^2 + 3*a^3*m^2 - 3*a^2*c*g*m^2 - 6*a^2*c*m^2 + 3*a*g^2*m^2 + 2*a*g*k*m^2 + 8*a*g*m^2 + 4*a*k*m^2 + 4*a*m^2 + 2*c*g^4*m^2 + 2*c*g^3*k*m^2 + 10*c*g^3*m^2 + 10*c*g^2*k*m^2 + 16*c*g^2*m^2 + 16*c*g*k*m^2 + 8*c*g*m^2 + 8*c*k*m^2)) * hL + (S^3*a*m^3*(S + g + 2)*(-S^2 + 2*S*g + 2*S*k + 3*a^2 + 3*g^2 + 2*g*k + 8*g + 4*k + 4)) * hc
    exact (mul_eq_zero.mp h).resolve_left hM
  have g2_0 : (g - k) * B0 + a * A0 = 0 := by
    have hM : (S + g + 2) ≠ 0 := by positivity
    have h : (S + g + 2) * ((g - k) * B0 + a * A0) = 0 := by
      simp only [A0, A1, A2, B0, B1, B2, D]
      linear_combination (-a*(a^2 + g^2 - k^2)*(a^2 + g^2 + 2*g - k^2 + 1)) * hc + (-(a^2 + g^2 + 2*g - k^2 + 1)*(S*g + S*k + 2*S + a^2 + g^2 + g*k + 4*g + 2*k + 4)) * hg
    exact (mul_eq_zero.mp h).resolve_left hM
  have g2_1 : (g + 1 - k) * B1 - L * B0 + (E - m) * A0 + a * A1 = 0 := by
    simp only [A0, A1, A2, B0, B1, B2, D]; ring
  have g2_2 : (g + 2 - k) * B2 - L * B1 + (E - m) * A1 + a * A2 = 0 := by
    have hM : (S^4*(S + g + 2)) ≠ 0 := by positivity
    have h : (S^4*(S + g + 2)) * ((g + 2 - k) * B2 - L * B1 + (E - m) * A1 + a * A2) = 0 := by
      simp only [A0, A1, A2, B0, B1, B2, D]
      linear_combination (S^2*(S + g + 2)*(E*S*a^3*c + 3*E*S*a^2*g + 3*E*S*a^2*k + 3*E*S*a^2 - 3*E*S*a*c*g^2 - 6*E*S*a*c*g + 3*E*S*a*c*k^2 - 4*E*S*a*c*k - 2*E*S*a*c - E*S*g^3 - E*S*g^2*k - 3*E*S*g^2 + E*S*g*k^2 - 2*E*S*g*k - 2*E*S*g + E*S*k^3 + E*S*k^2 - 2*E*S*k + 2*L*S*a^3 - 6*L*S*a^2*c*g - 6*L*S*a^2*c - 6*L*S*a*g^2 - 8*L*S*a*g*k - 12*L*S*a*g - 2*L*S*a*k^2 - 8*L*S*a*k - 4*L*S*a + 2*L*S*c*g^3 + 6*L*S*c*g^2 - 2*L*S*c*g*k^2 + 4*L*S*c*g*k + 4*L*S*c*g - 2*L*S*c*k^2 + 4*L*S*c*k - 2*S*a^3*c*m - 4*S*a^2*m - 2*S*a*c*g^2*m - 4*S*a*c*g*m + 2*S*a*c*k^2*m - 4*S*a*c*k*m + a^3*c*g*m + 2*a^3*c*m + 3*a^2*g^2*m + 3*a^2*g*k*m + 9*a^2*g*m + 6*a^2*k*m + 6*a^2*m - 3*a*c*g^3*m - 12*a*c*g^2*m + 3*a*c*g*k^2*m - 4*a*c*g*k*m - 14*a*c*g*m + 6*a*c*k^2*m - 8*a*c*k*m - 4*a*c*m - g^4*m - g^3*k*m - 5*g^3*m + g^2*k^2*m - 4*g^2*k*m - 8*g^2*m + g*k^3*m + 3*g*k^2*m - 6*g*k*m - 4*g*m + 2*k^3*m + 2*k^2*m - 4*k*m)) * hE + (-S^2*(S + g + 2)*(L*S*a^3*c + 3*L*S*a^2*g + L*S*a^2*k + 3*L*S*a^2 - 3*L*S*a*c*g^2 - 6*L*S*a*c*g - L*S*a*c*k^2 - 2*L*S*a*c - L*S*g^3 - 3*L*S*g^2*k - 3*L*S*g^2 - 3*L*S*g*k^2 - 6*L*S*g*k - 2*L*S*g - L*S*k^3 - 3*L*S*k^2 - 2*L*S*k - 2*S*a^2*c*g*m - 2*S*a^2*c*m - 4*S*a*g*m - 4*S*a*m - 2*S*c*g^3*m - 6*S*c*g^2*m + 2*S*c*g*k^2*m - 4*S*c*g*k*m - 4*S*c*g*m + 2*S*c*k^2*m - 4*S*c*k*m + a^4*c*m + a^3*g*m + a^3*k*m - a^3*m + 3*a^2*c*g^2*m + 12*a^2*c*g*m - a^2*c*k^2*m + 10*a^2*c*m + 5*a*g^3*m + 5*a*g^2*k*m + 21*a*g^2*m - a*g*k^2*m + 18*a*g*k*m + 26*a*g*m - a*k^3*m + a*k^2*m + 14*a*k*m + 8*a*m - 2*c*g^4*m - 10*c*g^3*m + 2*c*g^2*k^2*m - 4*c*g^2*k*m - 16*c*g^2*m + 6*c*g*k^2*m - 12*c*g*k*m - 8*c*g*m + 4*c*k^2*m - 8*c*k*m)) * hL + (-S^2*a*m^2*(-S^2*a^2 - S^2*g^2 - 2*S^2*g + S^2*k^2 - 2*S^2 + 2*S*a^2 + 2*S*g^2 + 4*S*g - 2*S*k^2 + 4*S*k + a^4 + 2*a^2*g^2 + 8*a^2*g - a^2*k^2 + 6*a^2 + g^4 + 8*g^3 - g^2*k^2 + 22*g^2 - 6*g*k^2 + 4*g*k + 24*g - 8*k^2 + 8*k + 8)) * hc + (S^2*m^2*(S*a^2*g + S*a^2*k + S*a^2 + S*g^3 + S*g^2*k + 3*S*g^2 - S*g*k^2 + 2*S*g*k + 2*S*g - S*k^3 - S*k^2 + 2*S*k + a^4 + 2*a^2*g^2 + a^2*g*k + 5*a^2*g - a^2*k^2 + 2*a^2*k + g^4 + g^3*k + 5*g^3 - g^2*k^2 + 4*g^2*k + 8*g^2 - g*k^3 - 3*g*k^2 + 6*g*k + 4*g - 2*k^3 - 2*k^2 + 4*k)) * hS
    exact (mul_eq_zero.mp h).resolve_left hM
  have g2_3 : -L * B2 + (E - m) * A2 = 0 := by
    have hM : (S^6*(S + g + 2)) ≠ 0 := by positivity
    have h : (S^6*(S + g + 2)) * (-L * B2 + (E - m) * A2) = 0 := by
      simp only [A0, A1, A2, B0, B1, B2, D]
      linear_combination (S^3*(S + g + 2)*(2*E^2*S^2*a*g + 2*E^2*S^2*a*k + E^2*S^2*a + 2*E*L*S^2*a^2 + 2*E*L*S^2*a*c*g + 2*E*L*S^2*a*c*k + E*L*S^2*a*c - 2*E*L*S^2*g^2 - 2*E*L*S^2*g*k - 2*E*L*S^2*g - 2*E*L*S^2*k - E*S^2*a*m + 2*E*S*a*g^2*m + 2*E*S*a*g*k*m + 5*E*S*a*g*m + 4*E*S*a*k*m + 2*E*S*a*m + 2*L^2*S^2*a^2*c - 2*L^2*S^2*a*g - L^2*S^2*a - 2*L^2*S^2*c*g^2 - 2*L^2*S^2*c*g*k - 2*L^2*S^2*c*g - 2*L^2*S^2*c*k - 2*L*S^2*a^2*m + 2*L*S^2*a*c*g*m + 2*L*S^2*a*c*k*m + 2*L*S*a^2*g*m + 4*L*S*a^2*m + 2*L*S*a*c*g^2*m + 2*L*S*a*c*g*k*m + 5*L*S*a*c*g*m + 4*L*S*a*c*k*m + 2*L*S*a*c*m - 2*L*S*g^3*m - 2*L*S*g^2*k*m - 6*L*S*g^2*m - 6*L*S*g*k*m - 4*L*S*g*m - 4*L*S*k*m - 2*S^2*a*g*m^2 - 2*S^2*a*k*m^2 - S^2*a*m^2 - S*a*g*m^2 - 2*S*a*m^2 + 2*a*g^3*m^2 + 2*a*g^2*k*m^2 + 9*a*g^2*m^2 + 8*a*g*k*m^2 + 12*a*g*m^2 + 8*a*k*m^2 + 4*a*m^2)) * hE + (S^3*(S + g + 2)*(-2*L^2*S^2*a*c*g - L^2*S^2*a*c + 2*L*S^2*a*g*m + L*S^2*a*m - 2*L*S^2*c*g^2*m - 2*L*S^2*c*g*k*m - 2*L*S^2*c*g*m - 2*L*S^2*c*k*m + 3*L*S*a^2*c*m - 2*L*S*a*g^2*m - 5*L*S*a*g*m - 2*L*S*a*m - 2*L*S*c*g^3*m - 2*L*S*c*g^2*k*m - 6*L*S*c*g^2*m - 6*L*S*c*g*k*m - 4*L*S*c*g*m - 4*L*S*c*k*m - S^2*a*c*m^2 + 2*S^2*g^2*m^2 + 2*S^2*g*k*m^2 + 2*S^2*g*m^2 + 2*S^2*k*m^2 - 3*S*a^2*m^2 + 2*S*a*c*g*m^2 + 2*S*a*c*k*m^2 + 3*a^3*c*m^2 + 3*a^2*g*m^2 + 6*a^2*m^2 + 3*a*c*g^2*m^2 + 2*a*c*g*k*m^2 + 8*a*c*g*m^2 + 4*a*c*k*m^2 + 4*a*c*m^2 - 2*g^4*m^2 - 2*g^3*k*m^2 - 10*g^3*m^2 - 10*g^2*k*m^2 - 16*g^2*m^2 - 16*g*k*m^2 - 8*g*m^2 - 8*k*m^2)) * hL + (S^3*a^2*m^3*(-S^2 + 2*S*g + 2*S*k + 3*a^2 + 3*g^2 + 2*g*k + 8*g + 4*k + 4)) * hc + (-S^3*a*m^3*(-S^2 + 2*S*g + 2*S*k + 3*a^2 + 3*g^2 + 2*g*k + 8*g + 4*k + 4)) * hS
    exact (mul_eq_zero.mp h).resolve_left hM
  exact ⟨⟨g1_0, g1_1, g1_2, g1_3⟩, ⟨g2_0, g2_1, g2_2, g2_3⟩⟩


/-- Product rule for `r^γ e^{−λr}(P₀ + P₁r + P₂r²)`. -/
theorem hasDerivAt_ansatz2 (g L P0 P1 P2 r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r => r ^ g * exp (-L * r) * (P0 + P1 * r + P2 * r ^ 2))
      (r ^ g * exp (-L * r) * ((g / r - L) * (P0 + P1 * r + P2 * r ^ 2) + (P1 + 2 * P2 * r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ g) (g * r ^ (g - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun r : ℝ => exp (-L * r)) (exp (-L * r) * (-L)) r := by
    simpa using ((hasDerivAt_id r).const_mul (-L)).exp
  have h3 : HasDerivAt (fun r : ℝ => P0 + P1 * r + P2 * r ^ 2) (P1 + 2 * P2 * r) r := by
    have := (((hasDerivAt_id r).const_mul P1).const_add P0).add ((hasDerivAt_pow 2 r).const_mul P2)
    convert this using 1; simp; ring
  convert (h1.mul h2).mul h3 using 1
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

variable (m a k : ℝ)

noncomputable def γ : ℝ := Real.sqrt (k ^ 2 - a ^ 2)
noncomputable def S : ℝ := Real.sqrt ((2 + γ a k) ^ 2 + a ^ 2)
/-- Sommerfeld–Dirac energy at radial quantum number `2`. -/
noncomputable def E : ℝ := m * (2 + γ a k) / S a k
noncomputable def L : ℝ := m * a / S a k
noncomputable def c : ℝ := a / (2 + γ a k + S a k)
noncomputable def D : ℝ := (a * (c a k) + (γ a k) + k + 2)
noncomputable def A0 : ℝ := -a * D a k * (a ^ 2 + (γ a k) ^ 2 + 2 * (γ a k) - k ^ 2 + 1)
noncomputable def A1 : ℝ := -D a k * (-(E m a k)*a^2 + (E m a k)*(γ a k)^2 + (E m a k)*(γ a k) - (E m a k)*k^2 + (E m a k)*k + 2*(L m a k)*a*(γ a k) + (L m a k)*a + a^2*m + (γ a k)^2*m + (γ a k)*m - k^2*m + k*m)
noncomputable def A2 : ℝ := (2*(E m a k)^2*a*(γ a k) + 2*(E m a k)^2*a*k + (E m a k)^2*a + 2*(E m a k)*(L m a k)*a^2 - 2*(E m a k)*(L m a k)*(γ a k)^2 - 2*(E m a k)*(L m a k)*(γ a k)*k - 2*(E m a k)*(L m a k)*(γ a k) - 2*(E m a k)*(L m a k)*k + 2*(E m a k)*a*(γ a k)*m + 2*(E m a k)*a*k*m - 2*(L m a k)^2*a*(γ a k) - (L m a k)^2*a - 2*(L m a k)*(γ a k)^2*m - 2*(L m a k)*(γ a k)*k*m - 2*(L m a k)*(γ a k)*m - 2*(L m a k)*k*m - a*m^2)
noncomputable def B0 : ℝ := -((γ a k) + k) * D a k * (a ^ 2 + (γ a k) ^ 2 + 2 * (γ a k) - k ^ 2 + 1)
noncomputable def B1 : ℝ := D a k * (2*(E m a k)*a*(γ a k) + 2*(E m a k)*a*k + (E m a k)*a + (L m a k)*a^2 - (L m a k)*(γ a k)^2 - 2*(L m a k)*(γ a k)*k - (L m a k)*(γ a k) - (L m a k)*k^2 - (L m a k)*k - a*m)
noncomputable def B2 : ℝ := -(c a k) * A2 m a k
noncomputable def G (r : ℝ) : ℝ :=
  r ^ γ a k * exp (-L m a k * r) * (A0 a k + A1 m a k * r + A2 m a k * r ^ 2)
noncomputable def F (r : ℝ) : ℝ :=
  r ^ γ a k * exp (-L m a k * r) * (B0 a k + B1 m a k * r + B2 m a k * r ^ 2)

variable {m a k}

theorem S_pos : 0 < S a k := by
  have : 0 ≤ γ a k := Real.sqrt_nonneg _
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- The energy is the Sommerfeld formula `m / √(1 + a²/(2+γ)²)`. -/
theorem E_sommerfeld : E m a k = m / Real.sqrt (1 + a ^ 2 / (2 + γ a k) ^ 2) := by
  have hg : 0 ≤ γ a k := Real.sqrt_nonneg _
  have hN : 0 < 2 + γ a k := by linarith
  rw [E, S, show 1 + a ^ 2 / (2 + γ a k) ^ 2 = ((2 + γ a k) ^ 2 + a ^ 2) / (2 + γ a k) ^ 2 by
    field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hN.le]
  field_simp

/-- **The second radially excited Dirac–Coulomb states:** for `a² ≤ κ²`, `G` and `F` solve both
radial Dirac equations at the Sommerfeld energy with `n_r = 2`. -/
theorem radial_dirac_node2 (ha : a ^ 2 ≤ k ^ 2) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (G m a k) (r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) *
        (A0 a k + A1 m a k * r + A2 m a k * r ^ 2) + (A1 m a k + 2 * A2 m a k * r))) r ∧
    HasDerivAt (F m a k) (r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) *
        (B0 a k + B1 m a k * r + B2 m a k * r ^ 2) + (B1 m a k + 2 * B2 m a k * r))) r ∧
    r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) *
        (A0 a k + A1 m a k * r + A2 m a k * r ^ 2) + (A1 m a k + 2 * A2 m a k * r))
      + k * G m a k r / r - (E m a k + m + a / r) * F m a k r = 0 ∧
    r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) *
        (B0 a k + B1 m a k * r + B2 m a k * r ^ 2) + (B1 m a k + 2 * B2 m a k * r))
      - k * F m a k r / r + (E m a k - m + a / r) * G m a k r = 0 := by
  have hgam : 0 ≤ γ a k := Real.sqrt_nonneg _
  have hg2 : γ a k ^ 2 = k ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hS := S_pos (a := a) (k := k)
  have hS2 : S a k ^ 2 = (2 + γ a k) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hE : E m a k * S a k = m * (2 + γ a k) := by rw [E]; field_simp
  have hL : L m a k * S a k = m * a := by rw [L]; field_simp
  have hc : c a k * (2 + γ a k + S a k) = a := by
    rw [c]; field_simp [show 2 + γ a k + S a k ≠ 0 by linarith]
  obtain ⟨⟨e0, e1, e2, e3⟩, ⟨f0, f1, f2, f3⟩⟩ :=
    coeffs2 (γ a k) (S a k) (E m a k) (L m a k) (c a k) k a m hg2 hS2 hE hL hc hS hgam
  refine ⟨hasDerivAt_ansatz2 _ _ _ _ _ r hr, hasDerivAt_ansatz2 _ _ _ _ _ r hr, ?_, ?_⟩
  · have : r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) *
        (A0 a k + A1 m a k * r + A2 m a k * r ^ 2) + (A1 m a k + 2 * A2 m a k * r))
        + k * G m a k r / r - (E m a k + m + a / r) * F m a k r =
        r ^ γ a k * exp (-L m a k * r) / r *
          (((γ a k + k) * A0 a k - a * B0 a k)
            + ((γ a k + 1 + k) * A1 m a k - L m a k * A0 a k - (E m a k + m) * B0 a k
                - a * B1 m a k) * r
            + ((γ a k + 2 + k) * A2 m a k - L m a k * A1 m a k - (E m a k + m) * B1 m a k
                - a * B2 m a k) * r ^ 2
            + (-L m a k * A2 m a k - (E m a k + m) * B2 m a k) * r ^ 3) := by
      simp only [G, F]; field_simp; ring
    rw [this]
    simp only [A0, A1, A2, B0, B1, B2, D] at e0 e1 e2 e3 ⊢
    rw [e0, e1, e2, e3]; ring
  · have : r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) *
        (B0 a k + B1 m a k * r + B2 m a k * r ^ 2) + (B1 m a k + 2 * B2 m a k * r))
        - k * F m a k r / r + (E m a k - m + a / r) * G m a k r =
        r ^ γ a k * exp (-L m a k * r) / r *
          (((γ a k - k) * B0 a k + a * A0 a k)
            + ((γ a k + 1 - k) * B1 m a k - L m a k * B0 a k + (E m a k - m) * A0 a k
                + a * A1 m a k) * r
            + ((γ a k + 2 - k) * B2 m a k - L m a k * B1 m a k + (E m a k - m) * A1 m a k
                + a * A2 m a k) * r ^ 2
            + (-L m a k * B2 m a k + (E m a k - m) * A2 m a k) * r ^ 3) := by
      simp only [G, F]; field_simp; ring
    rw [this]
    simp only [A0, A1, A2, B0, B1, B2, D] at f0 f1 f2 f3 ⊢
    rw [f0, f1, f2, f3]; ring

/-- **Non-triviality:** for `0 < (Zα)² < 1 ≤ κ²` the leading coefficient `A₀` is non-zero. -/
theorem A0_ne_zero (ha0 : 0 < a ^ 2) (ha1 : a ^ 2 < 1) (hk : 1 ≤ k ^ 2) : A0 a k ≠ 0 := by
  have hgam : 0 ≤ γ a k := Real.sqrt_nonneg _
  have hg2 : γ a k ^ 2 = k ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hS := S_pos (a := a) (k := k)
  have hac : 0 ≤ a * c a k := by
    rw [c, ← mul_div_assoc]
    exact div_nonneg (by nlinarith) (by linarith)
  have hD : 0 < γ a k + k + 2 := by
    rcases le_or_lt 0 k with hk0 | hk0
    · linarith
    · by_contra hcon
      push_neg at hcon
      nlinarith
  have ha : a ≠ 0 := by rintro rfl; simp at ha0
  have h3 : a ^ 2 + γ a k ^ 2 + 2 * γ a k - k ^ 2 + 1 = 2 * γ a k + 1 := by rw [hg2]; ring
  rw [A0, h3, D]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) (by linarith)) (by linarith)

end FormalPhys.DiracNodes2
