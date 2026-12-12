import Mathlib

/-!
# Nonlinear structure formation: spherical top-hat collapse

A uniform overdense sphere of mass `M` in an Einstein–de Sitter background evolves, shell by
shell, under Newton's law `r̈ = −GM/r²` **exactly** (no linearization). With `GM = A³/B²`:

* `shell`: the cycloid `r = A(1 − cos θ)`, `t = B(θ − sin θ)` satisfies Newton's law in the
  parametric form `d(ṙ)/dθ = −(GM/r²) dt/dθ`, and `energy`: `ṙ² = 2GM/r − GM/A` (a bound
  orbit), so the shell turns around at `θ = π` and collapses at `θ = 2π`;
* `overdensity`: the nonlinear density contrast against the background `ρ̄ = 1/(6πGt²)` is
  `1 + δ = 9GMt²/(2r³) = (9/2)(θ − sin θ)²/(1 − cos θ)³`;
* `turnaround`: `1 + δ = 9π²/16 ≈ 5.55` at turnaround;
* `growing_mode`, `decaying_mode`: `t^{2/3}` and `t^{−1}` solve the linear growth equation
  `δ̈ + (4/3t)δ̇ − (2/3t²)δ = 0`;
* `delta_c_bounds`: the linearly extrapolated contrast at collapse,
  `δ_c = (3/20)(12π)^{2/3}`, lies in `(1.68, 1.69)`: the threshold `1.686` of
  Press–Schechter theory;
* `virial_radius`: the virial theorem `2K + W = 0` with energy conservation from turnaround
  gives `r_vir = r_max/2`, and `virial_overdensity`: the virialized halo is
  `Δ = 18π² ≈ 178` times denser than the background at collapse (`177 < 18π² < 178`).
-/

open Real

noncomputable section

namespace FormalPhys.SphericalCollapse

variable (A B : ℝ)

/-- Shell radius and cosmic time along the cycloid. -/
def r (θ : ℝ) : ℝ := A * (1 - cos θ)
def t (θ : ℝ) : ℝ := B * (θ - sin θ)

/-- `GM = A³/B²`. -/
def GM : ℝ := A ^ 3 / B ^ 2

theorem r_deriv (θ : ℝ) : HasDerivAt (r A) (A * sin θ) θ := by
  have := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_cos θ)).const_mul A
  convert this using 1; simp

theorem t_deriv (θ : ℝ) : HasDerivAt (t B) (B * (1 - cos θ)) θ := by
  have := ((hasDerivAt_id θ).sub (hasDerivAt_sin θ)).const_mul B
  convert this using 1

/-- The shell velocity `ṙ = (dr/dθ)/(dt/dθ)`. -/
def v (θ : ℝ) : ℝ := A * sin θ / (B * (1 - cos θ))

/-- **Newton's law along the cycloid:** `d(ṙ)/dθ = −(GM/r²)·dt/dθ`, i.e. `r̈ = −GM/r²`. -/
theorem shell (hA : A ≠ 0) (hB : B ≠ 0) {θ : ℝ} (hc : cos θ ≠ 1) :
    HasDerivAt (v A B) (-(GM A B / r A θ ^ 2) * (B * (1 - cos θ))) θ := by
  have h1 : 1 - cos θ ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have hden : HasDerivAt (fun θ => B * (1 - cos θ)) (B * sin θ) θ := by
    have := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_cos θ)).const_mul B
    convert this using 1; simp
  have := ((hasDerivAt_sin θ).const_mul A).div hden (mul_ne_zero hB h1)
  unfold v
  convert this using 1
  unfold GM r
  field_simp
  ring_nf
  simp only [Real.sin_sq]
  ring

/-- **Energy integral:** `ṙ² = 2GM/r − GM/A`. -/
theorem energy (hA : A ≠ 0) (hB : B ≠ 0) {θ : ℝ} (hc : cos θ ≠ 1) :
    v A B θ ^ 2 = 2 * GM A B / r A θ - GM A B / A := by
  have h1 : 1 - cos θ ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  unfold v GM r
  field_simp
  ring_nf
  simp only [Real.sin_sq]
  ring

theorem turnaround_radius : r A π = 2 * A := by simp [r]; ring

theorem collapse : r A (2 * π) = 0 ∧ t B (2 * π) = 2 * π * B :=
  ⟨by simp [r], by simp [t]; ring⟩

theorem pi_sq_gt : (157 / 50 : ℝ) ^ 2 < π ^ 2 := by
  have h := pi_gt_d2; norm_num at h; exact pow_lt_pow_left h (by norm_num) two_ne_zero
theorem pi_sq_lt : π ^ 2 < (63 / 20 : ℝ) ^ 2 := by
  have h := pi_lt_d2; norm_num at h; exact pow_lt_pow_left h pi_pos.le two_ne_zero
theorem pi_sq_gt' : (6283 / 2000 : ℝ) ^ 2 < π ^ 2 := by
  have h := pi_gt_d4; norm_num at h; exact pow_lt_pow_left h (by norm_num) two_ne_zero
theorem pi_sq_lt' : π ^ 2 < (3927 / 1250 : ℝ) ^ 2 := by
  have h := pi_lt_d4; norm_num at h; exact pow_lt_pow_left h pi_pos.le two_ne_zero

/-- The nonlinear overdensity `1 + δ = ρ/ρ̄ = (3M/4πr³)·6πGt² = 9GMt²/(2r³)`. -/
def onePlusDelta (θ : ℝ) : ℝ := 9 * GM A B * t B θ ^ 2 / (2 * r A θ ^ 3)

theorem overdensity (hA : A ≠ 0) (hB : B ≠ 0) (θ : ℝ) :
    onePlusDelta A B θ = 9 / 2 * (θ - sin θ) ^ 2 / (1 - cos θ) ^ 3 := by
  unfold onePlusDelta GM t r
  by_cases h : 1 - cos θ = 0
  · simp [h]
  · field_simp; ring

/-- **At turnaround the shell is `9π²/16 ≈ 5.55` times denser than the background.** -/
theorem turnaround (hA : A ≠ 0) (hB : B ≠ 0) :
    onePlusDelta A B π = 9 * π ^ 2 / 16 ∧ 5.5 < 9 * π ^ 2 / 16 ∧ 9 * π ^ 2 / 16 < 5.6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [overdensity A B hA hB]; simp; ring
  · have := pi_sq_gt; norm_num at this ⊢; linarith
  · have := pi_sq_lt; norm_num at this ⊢; linarith

/-! ### Linear theory -/

/-- **Growing mode:** `δ = t^{2/3}` solves `δ̈ + (4/3t)δ̇ − (2/3t²)δ = 0`. -/
theorem growing_mode {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s => s ^ ((2 : ℝ) / 3)) (2 / 3 * τ ^ ((2 : ℝ) / 3 - 1)) τ ∧
    HasDerivAt (fun s => 2 / 3 * s ^ ((2 : ℝ) / 3 - 1))
      (2 / 3 * (((2 : ℝ) / 3 - 1) * τ ^ ((2 : ℝ) / 3 - 1 - 1))) τ ∧
    2 / 3 * (((2 : ℝ) / 3 - 1) * τ ^ ((2 : ℝ) / 3 - 1 - 1))
      + 4 / (3 * τ) * (2 / 3 * τ ^ ((2 : ℝ) / 3 - 1)) - 2 / (3 * τ ^ 2) * τ ^ ((2 : ℝ) / 3) = 0 := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hτ.ne'),
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')).const_mul _, ?_⟩
  rw [Real.rpow_sub_one hτ.ne', Real.rpow_sub_one hτ.ne']
  field_simp
  ring

/-- **Decaying mode:** `δ = t^{−1}` solves the same equation. -/
theorem decaying_mode {τ : ℝ} (hτ : 0 < τ) :
    2 * τ⁻¹ ^ 3 + 4 / (3 * τ) * (-τ⁻¹ ^ 2) - 2 / (3 * τ ^ 2) * τ⁻¹ = 0 := by
  field_simp; ring

/-- The linearly extrapolated contrast at collapse, `(3/20)(12π)^{2/3}`. -/
def deltaC : ℝ := 3 / 20 * (12 * π) ^ ((2 : ℝ) / 3)

theorem deltaC_cube : deltaC ^ 3 = 27 / 8000 * (12 * π) ^ 2 := by
  unfold deltaC
  rw [mul_pow, ← Real.rpow_natCast ((12 * π) ^ ((2 : ℝ) / 3)), ← Real.rpow_mul (by positivity)]
  norm_num

/-- **The collapse threshold `δ_c ≈ 1.686`.** -/
theorem delta_c_bounds : 1.68 < deltaC ∧ deltaC < 1.69 := by
  have hpos : 0 < deltaC := by unfold deltaC; positivity
  have hc := deltaC_cube
  have e : (12 * π) ^ 2 = 144 * π ^ 2 := by ring
  have h1 : (1.68 : ℝ) ^ 3 < deltaC ^ 3 := by rw [hc, e]; have := pi_sq_gt; norm_num at this ⊢; linarith
  have h2 : deltaC ^ 3 < (1.69 : ℝ) ^ 3 := by rw [hc, e]; have := pi_sq_lt; norm_num at this ⊢; linarith
  exact ⟨lt_of_pow_lt_pow_left 3 hpos.le h1, lt_of_pow_lt_pow_left 3 (by norm_num) h2⟩

/-! ### Virialization -/

/-- **Virial radius:** for a potential energy `W = −c/r`, energy conservation from turnaround
(`E = W(r_max)`, `K = 0`) and the virial theorem `2K + W = 0` give `r_vir = r_max/2`. -/
theorem virial_radius {c rmax rvir K : ℝ} (hc : 0 < c) (hm : 0 < rmax) (hv : 0 < rvir)
    (hE : K + -c / rvir = -c / rmax) (hvir : 2 * K + -c / rvir = 0) : rvir = rmax / 2 := by
  have hK : K = c / (2 * rvir) := by
    have h := hvir; field_simp at h ⊢; linarith
  have h2 : c / rmax = c / (2 * rvir) := by
    rw [hK] at hE
    have e : c / (2 * rvir) + -c / rvir = -(c / (2 * rvir)) := by field_simp; ring
    rw [e, neg_div] at hE
    linarith
  rw [div_eq_div_iff hm.ne' (by positivity)] at h2
  have := mul_left_cancel₀ hc.ne' h2
  linarith

/-- **Virial overdensity `18π²`:** the halo radius halves after turnaround (density ×8) while
the background density drops by `(t_coll/t_ta)² = 4`. -/
theorem virial_overdensity (hA : A ≠ 0) (hB : B ≠ 0) :
    onePlusDelta A B π * 2 ^ 3 * (t B (2 * π) / t B π) ^ 2 = 18 * π ^ 2 ∧
      177 < 18 * π ^ 2 ∧ 18 * π ^ 2 < 178 := by
  refine ⟨?_, by have := pi_sq_gt'; norm_num at this ⊢; linarith,
    by have := pi_sq_lt'; norm_num at this ⊢; linarith⟩
  rw [(turnaround A B hA hB).1]
  simp only [t, sin_two_pi, sin_pi, sub_zero]
  field_simp
  ring

end FormalPhys.SphericalCollapse
