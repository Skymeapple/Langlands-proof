import Mathlib

/-!
# One-loop running couplings: asymptotic freedom, Landau poles, dimensional transmutation

With `t = ln(μ/μ₀)` and `α = g²`, a one-loop beta function `dg/dt = −b g³` reads
`dα/dt = −2b α²`. Proved here:

* `α(t) = α₀/(1 + 2bα₀t)` solves it with `α(0) = α₀` (`solves`), and it is the only solution
  (`unique`, since `1/α` has constant derivative `2b`);
* **asymptotic freedom:** for `b > 0` (QCD with few quark flavours), `α(t) → 0` as `t → ∞`
  (`asymptotic_freedom`);
* **Landau pole:** for `b < 0` (QED, a Yukawa or `φ⁴` coupling), `α(t)` diverges as
  `t ↑ t* = 1/(2|b|α₀)` (`landau_pole`);
* **dimensional transmutation:** `Λ = μ e^{−1/(2bα(μ))}` is the same at every scale
  (`lambda_invariant`). A dimensionless coupling trades for a physical mass scale, `Λ_QCD`.
-/

open Filter Topology Real

namespace FormalPhys.RunningCoupling

noncomputable def α (b α₀ t : ℝ) : ℝ := α₀ / (1 + 2 * b * α₀ * t)

theorem solves (b α₀ t : ℝ) (h : 1 + 2 * b * α₀ * t ≠ 0) :
    HasDerivAt (α b α₀) (-2 * b * α b α₀ t ^ 2) t := by
  have hd : HasDerivAt (fun t => 1 + 2 * b * α₀ * t) (2 * b * α₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * b * α₀)).const_add 1
  have := (hasDerivAt_const t α₀).div hd h
  convert this using 1
  simp only [α]; field_simp; ring

theorem initial (b α₀ : ℝ) : α b α₀ 0 = α₀ := by simp [α]

/-- **Uniqueness:** a positive solution of `α' = −2bα²` with `α(0) = α₀` is `α₀/(1+2bα₀t)`. -/
theorem unique (b α₀ : ℝ) (f : ℝ → ℝ) (hpos : ∀ t, 0 < f t)
    (hf : ∀ t, HasDerivAt f (-2 * b * f t ^ 2) t) (h0 : f 0 = α₀) (t : ℝ) :
    f t = α₀ / (1 + 2 * b * α₀ * t) := by
  have hinv : ∀ s, HasDerivAt (fun s => (f s)⁻¹ - 2 * b * s) 0 s := by
    intro s
    have h1 := (hf s).inv (hpos s).ne'
    have h2 : HasDerivAt (fun s : ℝ => 2 * b * s) (2 * b) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * b)
    convert h1.sub h2 using 1
    field_simp [(hpos s).ne']
  have hc := is_const_of_deriv_eq_zero (fun s => (hinv s).differentiableAt)
    (fun s => (hinv s).deriv) t 0
  simp only [mul_zero, sub_zero, h0] at hc
  have hα₀ : 0 < α₀ := h0 ▸ hpos 0
  have : (f t)⁻¹ = α₀⁻¹ + 2 * b * t := by linarith
  have hden : 1 + 2 * b * α₀ * t = α₀ * (f t)⁻¹ := by
    rw [this]; field_simp; ring
  rw [hden]; field_simp

/-- **Asymptotic freedom.** -/
theorem asymptotic_freedom (b α₀ : ℝ) (hb : 0 < b) (hα : 0 < α₀) :
    Tendsto (α b α₀) atTop (𝓝 0) := by
  have h : Tendsto (fun t => 1 + 2 * b * α₀ * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  simpa [α] using h.inv_tendsto_atTop.const_mul α₀

/-- **Landau pole.** For `b < 0` the coupling blows up as `t` approaches
`t* = 1/(2|b|α₀)` from below. -/
theorem landau_pole (b α₀ : ℝ) (hb : b < 0) (hα : 0 < α₀) :
    Tendsto (α b α₀) (𝓝[<] (1 / (-2 * b * α₀))) atTop := by
  have hk : 0 < -2 * b * α₀ := by nlinarith
  have hden : Tendsto (fun t => 1 + 2 * b * α₀ * t) (𝓝[<] (1 / (-2 * b * α₀))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t => 1 + 2 * b * α₀ * t) (𝓝 (1 / (-2 * b * α₀)))
          (𝓝 (1 + 2 * b * α₀ * (1 / (-2 * b * α₀)))) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto _)
      have e : 1 + 2 * b * α₀ * (1 / (-2 * b * α₀)) = 0 := by field_simp [hb.ne, hα.ne']
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Iio] at ht
      simp only [Set.mem_Ioi]
      have := (lt_div_iff hk).mp ht
      nlinarith
  refine ((tendsto_inv_zero_atTop.comp hden).const_mul_atTop hα).congr fun t => ?_
  simp [α, div_eq_mul_inv]

/-- **Dimensional transmutation:** `Λ(t) = μ₀ eᵗ · exp(−1/(2b α(t)))` is independent of the
scale `t`. -/
theorem lambda_invariant (b α₀ μ₀ t : ℝ) (hb : b ≠ 0) (hα : α₀ ≠ 0) :
    μ₀ * exp t * exp (-1 / (2 * b * α b α₀ t)) = μ₀ * exp (-1 / (2 * b * α₀)) := by
  rw [mul_assoc, ← exp_add]
  congr 2
  simp only [α]
  field_simp
  ring

end FormalPhys.RunningCoupling
