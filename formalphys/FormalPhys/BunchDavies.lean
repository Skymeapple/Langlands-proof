import FormalPhys.ModeNormalization

/-!
# Uniqueness of the Bunch–Davies vacuum

The Bunch–Davies vacuum is defined by the mode that is positive-frequency in the far past:
`v(τ) ≈ e^{−ikτ}/√(2k)` as `τ → −∞`. Every other normalized mode is a Bogoliubov transform
`u = αv + βv̄` (`ModeNormalization.bogoliubov_normalized`).

* `osc_zero`: if `a e^{−ikτ} + b e^{ikτ} → 0` as `τ → −∞` (`k > 0`), then `a = b = 0`;
* `bunch_davies_unique`: **if both `v` and `u = αv + βv̄` are asymptotically
  `e^{−ikτ}/√(2k)`, then `α = 1` and `β = 0`**: the positive-frequency condition singles out
  one mode, hence one vacuum, for every `ν`;
* `hasDerivAt_pw`, `plane_wave_normalized`: the conformal (`ν = 1/2`) Bunch–Davies mode
  `e^{−ikτ}/√(2k)` has derivative `−ik v` and satisfies `v v̄' − v̄ v' = i`.
-/

open Complex Filter Topology

namespace FormalPhys.BunchDavies

open FormalPhys.ModeNormalization

/-- Positive-frequency plane wave `e^{−ikτ}`. -/
noncomputable def pw (k τ : ℝ) : ℂ := exp (-((k * τ : ℝ) : ℂ) * I)

/-- Its conjugate `e^{ikτ}`. -/
noncomputable def nw (k τ : ℝ) : ℂ := exp (((k * τ : ℝ) : ℂ) * I)

lemma pw_conj (k τ : ℝ) : (starRingEnd ℂ) (pw k τ) = nw k τ := by
  rw [pw, nw, ← exp_conj]; simp [conj_ofReal]

lemma pw_mul_nw (k τ : ℝ) : pw k τ * nw k τ = 1 := by
  rw [pw, nw, ← exp_add]; simp

lemma sample {k : ℝ} (hk : 0 < k) (c : ℝ) (n : ℕ) :
    pw k ((-(2 * Real.pi * n) + c) / k) = exp (-(c : ℂ) * I) ∧
      nw k ((-(2 * Real.pi * n) + c) / k) = exp ((c : ℂ) * I) := by
  have hks : k * ((-(2 * Real.pi * n) + c) / k) = -(2 * Real.pi * n) + c := by
    field_simp
  constructor
  · rw [pw, hks]
    rw [show -(((-(2 * Real.pi * n) + c : ℝ)) : ℂ) * I = (n : ℂ) * (2 * Real.pi * I) + (-(c : ℂ) * I)
      by push_cast; ring, exp_add, exp_nat_mul_two_pi_mul_I, one_mul]
  · rw [nw, hks]
    rw [show (((-(2 * Real.pi * n) + c : ℝ)) : ℂ) * I = ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) + ((c : ℂ) * I)
      by push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, one_mul]

lemma seq_atBot {k : ℝ} (hk : 0 < k) (c : ℝ) :
    Tendsto (fun n : ℕ => (-(2 * Real.pi * n) + c) / k) atTop atBot := by
  have h1 : Tendsto (fun n : ℕ => -(2 * Real.pi * n) + c) atTop atBot := by
    apply tendsto_atBot_add_const_right
    apply tendsto_neg_atTop_atBot.comp
    exact (tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  simpa [div_eq_mul_inv] using h1.atBot_mul_const (inv_pos.2 hk)

/-- Two oscillating exponentials cannot cancel at `τ → −∞` unless both vanish. -/
theorem osc_zero {k : ℝ} (hk : 0 < k) {a b : ℂ}
    (h : Tendsto (fun τ : ℝ => a * pw k τ + b * nw k τ) atBot (𝓝 0)) : a = 0 ∧ b = 0 := by
  have hval : ∀ c : ℝ, a * exp (-(c : ℂ) * I) + b * exp ((c : ℂ) * I) = 0 := by
    intro c
    have hc := h.comp (seq_atBot hk c)
    have heq : (fun n : ℕ => a * pw k ((-(2 * Real.pi * n) + c) / k) +
        b * nw k ((-(2 * Real.pi * n) + c) / k)) =
        fun _ => a * exp (-(c : ℂ) * I) + b * exp ((c : ℂ) * I) := by
      funext n; rw [(sample hk c n).1, (sample hk c n).2]
    have hc' : Tendsto (fun _ : ℕ => a * exp (-(c : ℂ) * I) + b * exp ((c : ℂ) * I))
        atTop (𝓝 0) := by
      rw [← heq]; exact hc
    exact tendsto_nhds_unique tendsto_const_nhds hc'
  have h0 := hval 0
  have h1 := hval (Real.pi / 2)
  simp only [ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one] at h0
  have e1 : exp ((((Real.pi / 2 : ℝ)) : ℂ) * I) = I := by
    rw [exp_mul_I]; push_cast; rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  have e2 : exp (-(((Real.pi / 2 : ℝ)) : ℂ) * I) = -I := by
    rw [neg_mul, exp_neg, e1, inv_I]
  rw [e1, e2] at h1
  have hab : a = b := by
    have : (b - a) * I = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h I_ne_zero
  subst hab
  have : (2 : ℂ) * a = 0 := by linear_combination h0
  have ha : a = 0 := by simpa using this
  exact ⟨ha, ha⟩

/-- **Uniqueness of the Bunch–Davies mode.** -/
theorem bunch_davies_unique {k : ℝ} (hk : 0 < k) {v : ℝ → ℂ} {α β : ℂ}
    (hv : Tendsto (fun τ => v τ - pw k τ / (Real.sqrt (2 * k) : ℂ)) atBot (𝓝 0))
    (hu : Tendsto (fun τ => α * v τ + β * (starRingEnd ℂ) (v τ) - pw k τ / (Real.sqrt (2 * k) : ℂ))
      atBot (𝓝 0)) : α = 1 ∧ β = 0 := by
  set c : ℂ := (Real.sqrt (2 * k) : ℂ)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, ofReal_eq_zero]; exact (Real.sqrt_pos.2 (by linarith)).ne'
  have hcc : (starRingEnd ℂ) c = c := conj_ofReal _
  have hvc : Tendsto (fun τ => (starRingEnd ℂ) (v τ - pw k τ / c)) atBot (𝓝 0) := by
    have := (Complex.continuous_conj.tendsto 0).comp hv
    rw [map_zero] at this
    exact this
  have hD := (hu.sub (hv.const_mul α)).sub (hvc.const_mul β)
  simp only [mul_zero, sub_zero] at hD
  have hform : ∀ τ, α * v τ + β * (starRingEnd ℂ) (v τ) - pw k τ / c - α * (v τ - pw k τ / c)
      - β * (starRingEnd ℂ) (v τ - pw k τ / c) = ((α - 1) / c) * pw k τ + (β / c) * nw k τ := by
    intro τ
    rw [map_sub, map_div₀, hcc, pw_conj]
    field_simp; ring
  simp only [hform] at hD
  obtain ⟨h1, h2⟩ := osc_zero hk hD
  constructor
  · have := div_eq_zero_iff.1 h1
    rcases this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hc
  · rcases div_eq_zero_iff.1 h2 with h | h
    · exact h
    · exact absurd h hc

theorem hasDerivAt_pw (k τ : ℝ) : HasDerivAt (pw k) (-(k : ℂ) * I * pw k τ) τ := by
  have h : HasDerivAt (fun t : ℝ => -((k * t : ℝ) : ℂ) * I) (-(k : ℂ) * I) τ := by
    have := ((hasDerivAt_id (τ : ℂ)).const_mul (-(k : ℂ) * I)).comp_ofReal
    convert this using 1
    · funext t; simp only [id]; push_cast; ring
    · simp
  convert h.cexp using 1
  rw [pw]; ring

/-- The conformal Bunch–Davies mode is canonically normalized. -/
theorem plane_wave_normalized {k : ℝ} (hk : 0 < k) (τ : ℝ) :
    form (pw k τ / (Real.sqrt (2 * k) : ℂ)) (-(k : ℂ) * I * pw k τ / (Real.sqrt (2 * k) : ℂ)) = I := by
  have hs2 : ((Real.sqrt (2 * k) : ℝ) : ℂ) * ((Real.sqrt (2 * k) : ℝ) : ℂ) = 2 * k := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpn := pw_mul_nw k τ
  unfold form
  simp only [map_div₀, map_mul, map_neg, conj_ofReal, conj_I, pw_conj]
  generalize ((Real.sqrt (2 * k) : ℝ) : ℂ) = s at hs2 ⊢
  have hs : s ≠ 0 := by
    rintro rfl
    have h0 : (2 : ℂ) * k = 0 := by rw [← hs2]; ring
    exact hk' (by simpa using h0)
  field_simp
  linear_combination (2 * (k : ℂ) * I) * hpn - I * hs2

end FormalPhys.BunchDavies
