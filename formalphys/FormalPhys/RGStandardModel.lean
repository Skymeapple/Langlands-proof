import Mathlib

/-!
# The full one-loop Standard-Model gauge–Yukawa–Higgs system, solved

With `G_i = g_i²` (`i = 1, 2, 3`, GUT-normalized), `Y = y_t²`, the Higgs quartic `λ`, and
`t = ln μ / (16π²)`, the one-loop Standard-Model renormalization-group system is
```
G_i' = −c_i G_i²,                    c = (−41/5, 19/3, 14),
Y'   = Y (a Y − Σ b_i G_i),          a = 9, b = (17/10, 9/2, 16),
λ'   = 24 λ² + B λ + C,              B = 12Y − 9G₂ − 9/5 G₁,
                                     C = −6Y² + 3/8 (2G₂² + (G₂ + 3/5 G₁)²).
```
This file reduces the whole coupled nonlinear system to closed forms plus one *linear* ODE:

* `gauge_solution`: `G_i(t) = G_i⁰/(1 + c_i G_i⁰ t)` for every gauge coupling;
* `hasDerivAt_E`: the integrating factor `E(t) = ∏_i (1 + c_i G_i⁰ t)^{−b_i/c_i}` solves
  `E' = −(Σ_i b_i G_i) E`, and `E_pos`: `E > 0`;
* `yukawa_solution`: for any antiderivative `F` of `E`, `Y = Y₀E/(1 − aY₀F)` solves the
  Yukawa equation driven by **all** gauge couplings at once, with `yukawa_initial`;
* `quasi_fixed_point`: the infrared bound `Y < E/(a|F|)` independent of `Y₀`;
* `riccati`: for any coefficient functions `B`, `C`, if `u'' = B u' − 24 C u` and `u ≠ 0`,
  then `λ = −u'/(24u)` solves `λ' = 24λ² + Bλ + C`; conversely `riccati_linear`: every
  solution `λ` arises this way from `u = exp(−24 ∫ λ)`.  So the Higgs quartic, driven by the
  exact gauge and Yukawa solutions, is governed by a linear second-order equation, and its
  Landau pole or instability scale is exactly a zero of `u`;
* `sm_yukawa`, `sm_higgs`: the Standard-Model instances.
-/

open Real Finset

namespace FormalPhys.RGStandardModel

variable {n : ℕ} (c b G₀ : Fin n → ℝ)

/-- The running gauge couplings. -/
noncomputable def G (i : Fin n) (t : ℝ) : ℝ := G₀ i / (1 + c i * G₀ i * t)

theorem gauge_solution (i : Fin n) {t : ℝ} (ht : 0 < 1 + c i * G₀ i * t) :
    HasDerivAt (G c G₀ i) (-c i * G c G₀ i t ^ 2) t := by
  have h := ((hasDerivAt_id t).const_mul (c i * G₀ i)).const_add 1
  have := (hasDerivAt_const t (G₀ i)).div h ht.ne'
  convert this using 1
  · unfold G; field_simp [ht.ne']; ring

/-- The total gauge drag on the Yukawa coupling. -/
noncomputable def S (t : ℝ) : ℝ := ∑ i, b i * G c G₀ i t

/-- The integrating factor `∏ (1 + c_i G_i⁰ t)^{−b_i/c_i}`, written as an exponential. -/
noncomputable def E (t : ℝ) : ℝ := exp (∑ i, -(b i / c i) * log (1 + c i * G₀ i * t))

theorem E_pos (t : ℝ) : 0 < E c b G₀ t := exp_pos _

theorem E_zero : E c b G₀ 0 = 1 := by simp [E]

theorem E_eq_prod {t : ℝ} (ht : ∀ i, 0 < 1 + c i * G₀ i * t) :
    E c b G₀ t = ∏ i, (1 + c i * G₀ i * t) ^ (-(b i / c i)) := by
  unfold E
  rw [exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [rpow_def_of_pos (ht i), mul_comm]

theorem hasDerivAt_E (hc : ∀ i, c i ≠ 0) {t : ℝ} (ht : ∀ i, 0 < 1 + c i * G₀ i * t) :
    HasDerivAt (E c b G₀) (-S c b G₀ t * E c b G₀ t) t := by
  have hs : HasDerivAt (fun t => ∑ i, -(b i / c i) * log (1 + c i * G₀ i * t))
      (∑ i, -(b i / c i) * ((c i * G₀ i) / (1 + c i * G₀ i * t))) t := by
    apply HasDerivAt.sum
    intro i _
    apply HasDerivAt.const_mul
    have h := ((hasDerivAt_id t).const_mul (c i * G₀ i)).const_add 1
    have := h.log (ht i).ne'
    simpa using this
  have := hs.exp
  unfold E
  convert this using 1
  rw [mul_comm]
  congr 1
  unfold S G
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  field_simp [hc i, (ht i).ne']
  ring

/-- The exact Yukawa solution. -/
noncomputable def Ysol (a Y₀ : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  Y₀ * E c b G₀ t / (1 - a * Y₀ * F t)

theorem yukawa_solution (hc : ∀ i, c i ≠ 0) {a Y₀ : ℝ} {F : ℝ → ℝ} {t : ℝ}
    (ht : ∀ i, 0 < 1 + c i * G₀ i * t) (hF : HasDerivAt F (E c b G₀ t) t)
    (hD : 1 - a * Y₀ * F t ≠ 0) :
    HasDerivAt (Ysol c b G₀ a Y₀ F)
      (Ysol c b G₀ a Y₀ F t * (a * Ysol c b G₀ a Y₀ F t - S c b G₀ t)) t := by
  have hE := hasDerivAt_E c b G₀ hc ht
  have hDd := (hF.const_mul (a * Y₀)).const_sub 1
  have := (hE.const_mul Y₀).div hDd hD
  unfold Ysol
  convert this using 1
  field_simp
  ring

theorem yukawa_initial {a Y₀ : ℝ} {F : ℝ → ℝ} (hF0 : F 0 = 0) :
    Ysol c b G₀ a Y₀ F 0 = Y₀ := by
  simp [Ysol, E_zero, hF0]

/-- Infrared quasi-fixed point: running down (`F < 0`), the Yukawa is bounded by a quantity
independent of its initial value. -/
theorem quasi_fixed_point {a Y₀ : ℝ} {F : ℝ → ℝ} {t : ℝ} (ha : 0 < a) (hY : 0 < Y₀)
    (hF : F t < 0) :
    Ysol c b G₀ a Y₀ F t < E c b G₀ t / (a * |F t|) := by
  have hE := E_pos c b G₀ t
  unfold Ysol
  rw [abs_of_neg hF]
  have h1 : 0 < 1 - a * Y₀ * F t := by nlinarith [mul_pos ha hY]
  have h2 : 0 < a * -F t := by nlinarith
  rw [div_lt_div_iff h1 h2]
  nlinarith [mul_pos hY hE, mul_pos (mul_pos hY hE) h2]

/-- Riccati linearization: a nonvanishing solution of the linear equation
`u'' = B u' − 24 C u` gives the Higgs quartic `λ = −u'/(24u)`. -/
theorem riccati {u u' B C : ℝ → ℝ} {t : ℝ} (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (B t * u' t - 24 * C t * u t) t) (h0 : u t ≠ 0) :
    HasDerivAt (fun s => -u' s / (24 * u s))
      (24 * (-u' t / (24 * u t)) ^ 2 + B t * (-u' t / (24 * u t)) + C t) t := by
  have hden := (hu t).const_mul 24
  have := hu'.neg.div hden (mul_ne_zero (by norm_num) h0)
  convert this using 1
  field_simp
  ring

/-- Conversely, every solution `λ` of the Riccati equation arises from the linear equation:
`u = exp(−24 Λ)` with `Λ' = λ` satisfies `u'' = B u' − 24 C u` and `λ = −u'/(24u)`. -/
theorem riccati_linear {lam Λ B C : ℝ → ℝ} {t : ℝ} (hΛ : ∀ s, HasDerivAt Λ (lam s) s)
    (hl : HasDerivAt lam (24 * lam t ^ 2 + B t * lam t + C t) t) :
    HasDerivAt (fun s => -24 * lam s * exp (-24 * Λ s))
      (B t * (-24 * lam t * exp (-24 * Λ t)) - 24 * C t * exp (-24 * Λ t)) t ∧
    (∀ s, HasDerivAt (fun s => exp (-24 * Λ s)) (-24 * lam s * exp (-24 * Λ s)) s) ∧
    (∀ s, lam s = -(-24 * lam s * exp (-24 * Λ s)) / (24 * exp (-24 * Λ s))) := by
  refine ⟨?_, ?_, ?_⟩
  · have he := ((hΛ t).const_mul (-24)).exp
    have := (hl.const_mul (-24)).mul he
    convert this using 1
    ring
  · intro s
    have := ((hΛ s).const_mul (-24)).exp
    convert this using 1
    ring
  · intro s
    have := exp_pos (-24 * Λ s)
    field_simp
    ring

/-! ## The Standard-Model instance -/

/-- `c_i = −2 b_i^{gauge}` with GUT-normalized `b^{gauge} = (41/10, −19/6, −7)`. -/
noncomputable def cSM : Fin 3 → ℝ := ![-41 / 5, 19 / 3, 14]

/-- Gauge drag on the top Yukawa: `16π² Y' = Y(9Y − 17/10 G₁ − 9/2 G₂ − 16 G₃)`. -/
noncomputable def bSM : Fin 3 → ℝ := ![17 / 10, 9 / 2, 16]

theorem cSM_ne : ∀ i, cSM i ≠ 0 := by
  intro i; fin_cases i <;> simp [cSM]

/-- Asymptotic freedom of SU(2) and SU(3), and the U(1) Landau pole, in the gauge solution. -/
theorem sm_gauge_signs : cSM 0 < 0 ∧ 0 < cSM 1 ∧ 0 < cSM 2 := by
  simp [cSM]; norm_num

theorem sm_yukawa {G₀ : Fin 3 → ℝ} {Y₀ : ℝ} {F : ℝ → ℝ} {t : ℝ}
    (ht : ∀ i, 0 < 1 + cSM i * G₀ i * t) (hF : HasDerivAt F (E cSM bSM G₀ t) t)
    (hD : 1 - 9 * Y₀ * F t ≠ 0) :
    HasDerivAt (Ysol cSM bSM G₀ 9 Y₀ F)
      (Ysol cSM bSM G₀ 9 Y₀ F t * (9 * Ysol cSM bSM G₀ 9 Y₀ F t -
        (17 / 10 * G cSM G₀ 0 t + 9 / 2 * G cSM G₀ 1 t + 16 * G cSM G₀ 2 t))) t := by
  have := yukawa_solution cSM bSM G₀ cSM_ne ht hF hD
  convert this using 3
  simp [S, Fin.sum_univ_three, bSM]

/-- The Higgs-quartic coefficients of the one-loop Standard Model. -/
noncomputable def Bsm (G₁ G₂ Y : ℝ) : ℝ := 12 * Y - 9 * G₂ - 9 / 5 * G₁
noncomputable def Csm (G₁ G₂ Y : ℝ) : ℝ :=
  -6 * Y ^ 2 + 3 / 8 * (2 * G₂ ^ 2 + (G₂ + 3 / 5 * G₁) ^ 2)

/-- The Standard-Model Higgs quartic, driven by the running gauge and Yukawa couplings, is
`λ = −u'/(24u)` for any nonvanishing solution of the linear equation. -/
theorem sm_higgs {G₁ G₂ Y u u' : ℝ → ℝ} {t : ℝ} (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (Bsm (G₁ t) (G₂ t) (Y t) * u' t -
      24 * Csm (G₁ t) (G₂ t) (Y t) * u t) t) (h0 : u t ≠ 0) :
    HasDerivAt (fun s => -u' s / (24 * u s))
      (24 * (-u' t / (24 * u t)) ^ 2 + Bsm (G₁ t) (G₂ t) (Y t) * (-u' t / (24 * u t)) +
        Csm (G₁ t) (G₂ t) (Y t)) t :=
  riccati (B := fun s => Bsm (G₁ s) (G₂ s) (Y s)) (C := fun s => Csm (G₁ s) (G₂ s) (Y s))
    hu hu' h0

end FormalPhys.RGStandardModel
