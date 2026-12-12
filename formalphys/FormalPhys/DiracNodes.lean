import Mathlib

/-!
# Relativistic hydrogen: Dirac–Coulomb states with a radial node (`n_r = 1`)

For any `κ` (`κ = −1`: `2s₁/₂`; `κ = 1`: `2p₁/₂`; `κ = −2`: `3p₃/₂`, …) and `a = Zα`, with
`γ = √(κ² − a²)`, `N = 1 + γ` and `S = √(N² + a²)`, the Sommerfeld–Dirac energy at radial
quantum number `1` is

  `E = m N / S = m / √(1 + a²/(1 + γ)²)`.

With `λ = m a/S` and `c = a/(N + S)`, the functions

  `G = r^γ e^{−λr} (A₀ + A₁ r)`,  `F = r^γ e^{−λr} (B₀ + B₁ r)`,
  `A₀ = aD`, `B₀ = (γ+κ)D`, `D = N + κ + ac`, `A₁ = λa + (E+m)(γ+κ)`, `B₁ = −cA₁`

solve the radial Dirac equations

  `G' + κG/r − (E + m + a/r) F = 0`,  `F' − κF/r + (E − m + a/r) G = 0`

(`radial_dirac_node`). The six coefficient identities (`coeffs`) are certified by explicit
`linear_combination`s modulo `γ² = κ² − a²` and `S² = N² + a²`. The certificates were found by
Gröbner-basis reduction (pseudo-division in SymPy); Lean checks them independently.
-/

set_option linter.unusedSectionVars false

namespace FormalPhys.DiracNodes

open Real

/-- **The coefficient identities**, for any reals satisfying the defining relations. -/
theorem coeffs (g S E L c k a m : ℝ) (hg : g ^ 2 = k ^ 2 - a ^ 2) (hS : S ^ 2 = (1 + g) ^ 2 + a ^ 2)
    (hE : E * S = m * (1 + g)) (hL : L * S = m * a) (hc : c * (1 + g + S) = a)
    (hS0 : S ≠ 0) (hN : S + g + 1 ≠ 0) :
    let D := 1 + g + k + a * c
    let A0 := a * D
    let B0 := (g + k) * D
    let A1 := L * a + (E + m) * (g + k)
    let B1 := -c * A1
    (g + k) * A0 - a * B0 = 0 ∧
    A1 + (g + k) * A1 - L * A0 - (E + m) * B0 - a * B1 = 0 ∧
    -L * A1 - (E + m) * B1 = 0 ∧
    (g - k) * B0 + a * A0 = 0 ∧
    B1 + (g - k) * B1 - L * B0 + (E - m) * A0 + a * A1 = 0 ∧
    -L * B1 + (E - m) * A1 = 0 := by
  intro D A0 B0 A1 B1
  have hM : S ^ 4 * (S + g + 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hS0) hN
  have hM2 : S ^ 2 * (S + g + 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hS0) hN
  refine ⟨by simp only [A0, B0]; ring, by simp only [A0, B0, A1, B1, D]; ring, ?_,
    by simp only [A0, B0, D]; linear_combination (1 + g + k + a * c) * hg, ?_, ?_⟩
  · have h : S ^ 4 * (S + g + 1) * (-L * A1 - (E + m) * B1) = 0 := by
      simp only [A1, B1]
      linear_combination (S^2*(S + g + 1)*(E*S*c*g + E*S*c*k + L*S*a*c - L*S*g - L*S*k + 2*S*c*g*m + 2*S*c*k*m + c*g^2*m + c*g*k*m + c*g*m + c*k*m)) * hE + (-S^2*(S + g + 1)*(L*S*a - S*a*c*m + S*g*m + S*k*m + a^2*m - a*c*g*m - a*c*m + g^2*m + g*k*m + g*m + k*m)) * hL + (S^2*m^2*(S + g + 1)*(S*g + S*k + a^2 + g^2 + g*k + g + k)) * hc
    exact (mul_eq_zero.mp h).resolve_left hM
  · have h : S ^ 2 * (S + g + 1) * (B1 + (g - k) * B1 - L * B0 + (E - m) * A0 + a * A1) = 0 := by
      simp only [A0, B0, A1, B1, D]
      linear_combination (S*(S + g + 1)*(a^2*c + 2*a*g + 2*a*k + a - c*g^2 - c*g + c*k^2 - c*k)) * hE + (S*(S + g + 1)*(a^2 - 2*a*c*g - a*c - g^2 - 2*g*k - g - k^2 - k)) * hL + (-S*m*(S*a^2 + S*g^2 + S*g - S*k^2 + S*k + a^2*g + g^3 + 2*g^2 - g*k^2 + g*k + g - k^2 + k)) * hc + (-S*a*m) * hS
    exact (mul_eq_zero.mp h).resolve_left hM2
  · have h : S ^ 4 * (S + g + 1) * (-L * B1 + (E - m) * A1) = 0 := by
      simp only [A1, B1]
      linear_combination (S^2*(S + g + 1)*(E*S*g + E*S*k + L*S*a + L*S*c*g + L*S*c*k + g^2*m + g*k*m + g*m + k*m)) * hE + (S^2*(S + g + 1)*(L*S*a*c - S*a*m + S*c*g*m + S*c*k*m + a^2*c*m + a*g*m + a*m + c*g^2*m + c*g*k*m + c*g*m + c*k*m)) * hL + (S^2*a*m^2*(S*g + S*k + a^2 + g^2 + g*k + g + k)) * hc + (-S^2*m^2*(S*g + S*k + a^2 + g^2 + g*k + g + k)) * hS
    exact (mul_eq_zero.mp h).resolve_left hM

/-- Product rule for `r^γ e^{−λr}(P₀ + P₁r)`. -/
theorem hasDerivAt_ansatz (g L P0 P1 r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r => r ^ g * exp (-L * r) * (P0 + P1 * r))
      (r ^ g * exp (-L * r) * ((g / r - L) * (P0 + P1 * r) + P1)) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ g) (g * r ^ (g - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun r : ℝ => exp (-L * r)) (exp (-L * r) * (-L)) r := by
    simpa using ((hasDerivAt_id r).const_mul (-L)).exp
  have h3 : HasDerivAt (fun r : ℝ => P0 + P1 * r) P1 r := by
    simpa using ((hasDerivAt_id r).const_mul P1).const_add P0
  convert (h1.mul h2).mul h3 using 1
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

variable (m a k : ℝ)

noncomputable def γ : ℝ := Real.sqrt (k ^ 2 - a ^ 2)
noncomputable def S : ℝ := Real.sqrt ((1 + γ a k) ^ 2 + a ^ 2)
/-- Sommerfeld–Dirac energy at radial quantum number `1`. -/
noncomputable def E : ℝ := m * (1 + γ a k) / S a k
noncomputable def L : ℝ := m * a / S a k
noncomputable def c : ℝ := a / (1 + γ a k + S a k)
noncomputable def A0 : ℝ := a * (1 + γ a k + k + a * c a k)
noncomputable def B0 : ℝ := (γ a k + k) * (1 + γ a k + k + a * c a k)
noncomputable def A1 : ℝ := L m a k * a + (E m a k + m) * (γ a k + k)
noncomputable def B1 : ℝ := -c a k * A1 m a k
noncomputable def G (r : ℝ) : ℝ := r ^ γ a k * exp (-L m a k * r) * (A0 a k + A1 m a k * r)
noncomputable def F (r : ℝ) : ℝ := r ^ γ a k * exp (-L m a k * r) * (B0 a k + B1 m a k * r)

variable {m a k}

theorem S_pos : 0 < S a k := by
  have : 0 ≤ γ a k := Real.sqrt_nonneg _
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- The energy is the Sommerfeld formula `m / √(1 + a²/(1+γ)²)`. -/
theorem E_sommerfeld : E m a k = m / Real.sqrt (1 + a ^ 2 / (1 + γ a k) ^ 2) := by
  have hg : 0 ≤ γ a k := Real.sqrt_nonneg _
  have hN : 0 < 1 + γ a k := by linarith
  rw [E, S, show 1 + a ^ 2 / (1 + γ a k) ^ 2 = ((1 + γ a k) ^ 2 + a ^ 2) / (1 + γ a k) ^ 2 by
    field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hN.le]
  field_simp

/-- **The first radially excited Dirac–Coulomb states:** for `a² ≤ κ²`, `G` and `F` solve both
radial Dirac equations at the Sommerfeld energy with `n_r = 1`. -/
theorem radial_dirac_node (ha : a ^ 2 ≤ k ^ 2) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (G m a k) (r ^ γ a k * exp (-L m a k * r) *
        ((γ a k / r - L m a k) * (A0 a k + A1 m a k * r) + A1 m a k)) r ∧
    HasDerivAt (F m a k) (r ^ γ a k * exp (-L m a k * r) *
        ((γ a k / r - L m a k) * (B0 a k + B1 m a k * r) + B1 m a k)) r ∧
    r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) * (A0 a k + A1 m a k * r) + A1 m a k)
      + k * G m a k r / r - (E m a k + m + a / r) * F m a k r = 0 ∧
    r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) * (B0 a k + B1 m a k * r) + B1 m a k)
      - k * F m a k r / r + (E m a k - m + a / r) * G m a k r = 0 := by
  have hgam : 0 ≤ γ a k := Real.sqrt_nonneg _
  have hg2 : γ a k ^ 2 = k ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hS := S_pos (a := a) (k := k)
  have hS2 : S a k ^ 2 = (1 + γ a k) ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hN : S a k + γ a k + 1 ≠ 0 := by linarith
  have hE : E m a k * S a k = m * (1 + γ a k) := by rw [E]; field_simp
  have hL : L m a k * S a k = m * a := by rw [L]; field_simp
  have hc : c a k * (1 + γ a k + S a k) = a := by
    rw [c]; field_simp [show 1 + γ a k + S a k ≠ 0 by linarith]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
    coeffs (γ a k) (S a k) (E m a k) (L m a k) (c a k) k a m hg2 hS2 hE hL hc hS.ne' hN
  refine ⟨hasDerivAt_ansatz _ _ _ _ r hr, hasDerivAt_ansatz _ _ _ _ r hr, ?_, ?_⟩
  · have : r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) * (A0 a k + A1 m a k * r)
        + A1 m a k) + k * G m a k r / r - (E m a k + m + a / r) * F m a k r =
        r ^ γ a k * exp (-L m a k * r) / r *
          (((γ a k + k) * A0 a k - a * B0 a k)
            + (A1 m a k + (γ a k + k) * A1 m a k - L m a k * A0 a k - (E m a k + m) * B0 a k
                - a * B1 m a k) * r
            + (-L m a k * A1 m a k - (E m a k + m) * B1 m a k) * r ^ 2) := by
      simp only [G, F]; field_simp; ring
    rw [this]
    simp only [A0, B0, A1, B1] at e1 e2 e3 ⊢
    rw [e1, e2, e3]; ring
  · have : r ^ γ a k * exp (-L m a k * r) * ((γ a k / r - L m a k) * (B0 a k + B1 m a k * r)
        + B1 m a k) - k * F m a k r / r + (E m a k - m + a / r) * G m a k r =
        r ^ γ a k * exp (-L m a k * r) / r *
          (((γ a k - k) * B0 a k + a * A0 a k)
            + (B1 m a k + (γ a k - k) * B1 m a k - L m a k * B0 a k + (E m a k - m) * A0 a k
                + a * A1 m a k) * r
            + (-L m a k * B1 m a k + (E m a k - m) * A1 m a k) * r ^ 2) := by
      simp only [G, F]; field_simp; ring
    rw [this]
    simp only [A0, B0, A1, B1] at e4 e5 e6 ⊢
    rw [e4, e5, e6]; ring

/-- **Non-triviality:** for `0 < (Zα)² < 1 ≤ κ²` the leading coefficient `A₀` is non-zero, so
the solution is not identically zero. -/
theorem A0_ne_zero (ha0 : 0 < a ^ 2) (ha1 : a ^ 2 < 1) (hk : 1 ≤ k ^ 2) : A0 a k ≠ 0 := by
  have hgam : 0 ≤ γ a k := Real.sqrt_nonneg _
  have hg2 : γ a k ^ 2 = k ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hS := S_pos (a := a) (k := k)
  have hac : 0 ≤ a * c a k := by
    rw [c, ← mul_div_assoc]
    exact div_nonneg (by nlinarith) (by linarith)
  have hD : 0 < 1 + γ a k + k := by
    rcases le_or_lt 0 k with hk0 | hk0
    · linarith
    · by_contra hcon
      push_neg at hcon
      nlinarith
  have ha : a ≠ 0 := by rintro rfl; simp at ha0
  rw [A0]
  exact mul_ne_zero ha (by linarith)

end FormalPhys.DiracNodes
