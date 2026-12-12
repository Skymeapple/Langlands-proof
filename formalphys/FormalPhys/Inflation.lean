import Mathlib

/-!
# Inflation: de Sitter mode functions and the scale-invariant spectrum

During inflation (de Sitter, `a(τ) = −1/(Hτ)`, conformal time `τ < 0`) each Fourier mode
`v_k` of the Mukhanov–Sasaki variable of a light field obeys

  `v'' + (k² − 2/τ²) v = 0`.

The Bunch–Davies solution is `v = e^{−ikτ}(1 − i/(kτ))/√(2k)`. Its real and imaginary parts
(times `√(2k)`) are

  `A = cos kτ − sin kτ/(kτ)`,   `B = −sin kτ − cos kτ/(kτ)`.

Proved here, with `k > 0` and `τ ≠ 0`:

* `A` and `B` both solve the mode equation (`modeA`, `modeB`);
* their Wronskian is `A B' − A' B = −k`, so `v = (A+iB)/√(2k)` has the canonical
  normalisation `v v̄' − v̄ v' = i` (`wronskian`);
* `A² + B² = 1 + 1/(kτ)²` (`amplitude`), so the field power is
  `k³|v/a|² = H²(1 + k²τ²)/2` (`power`);
* outside the horizon (`τ → 0⁻`), `k³|v/a|² → H²/2` for **every** `k`. This is the
  scale-invariant (Harrison–Zel'dovich) spectrum that inflation predicts (`scale_invariant`).
-/

open Real Filter Topology

noncomputable section

namespace FormalPhys.Inflation

variable {k : ℝ}

def A (k τ : ℝ) : ℝ := cos (k * τ) - sin (k * τ) / (k * τ)
def B (k τ : ℝ) : ℝ := -sin (k * τ) - cos (k * τ) / (k * τ)
def A' (k τ : ℝ) : ℝ := -k * sin (k * τ) - cos (k * τ) / τ + sin (k * τ) / (k * τ ^ 2)
def B' (k τ : ℝ) : ℝ := -k * cos (k * τ) + sin (k * τ) / τ + cos (k * τ) / (k * τ ^ 2)
def A'' (k τ : ℝ) : ℝ :=
  -k ^ 2 * cos (k * τ) + k * sin (k * τ) / τ + 2 * cos (k * τ) / τ ^ 2
    - 2 * sin (k * τ) / (k * τ ^ 3)
def B'' (k τ : ℝ) : ℝ :=
  k ^ 2 * sin (k * τ) + k * cos (k * τ) / τ - 2 * sin (k * τ) / τ ^ 2
    - 2 * cos (k * τ) / (k * τ ^ 3)

theorem hc (k τ : ℝ) : HasDerivAt (fun τ => cos (k * τ)) (-sin (k * τ) * k) τ := by
  simpa using ((hasDerivAt_id τ).const_mul k).cos
theorem hs (k τ : ℝ) : HasDerivAt (fun τ => sin (k * τ)) (cos (k * τ) * k) τ := by
  simpa using ((hasDerivAt_id τ).const_mul k).sin
theorem hi (τ : ℝ) (hτ : τ ≠ 0) : HasDerivAt (fun y : ℝ => y⁻¹) (-(τ ^ 2)⁻¹) τ :=
  hasDerivAt_inv hτ

theorem hi2 (τ : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ 2) (2 * τ⁻¹ * (-(τ ^ 2)⁻¹)) τ := by
  simpa using (hi τ hτ).pow 2

theorem hasDerivAt_A (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : HasDerivAt (A k) (A' k τ) τ := by
  have e : A k = fun x => cos (k * x) - sin (k * x) * x⁻¹ * k⁻¹ := by
    funext x; simp only [A]; rw [div_eq_mul_inv, mul_inv]; ring
  rw [e]
  have := (hc k τ).sub (((hs k τ).mul (hi τ hτ)).mul_const k⁻¹)
  convert this using 1
  simp only [A']; field_simp; ring

theorem hasDerivAt_B (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : HasDerivAt (B k) (B' k τ) τ := by
  have e : B k = fun x => -sin (k * x) - cos (k * x) * x⁻¹ * k⁻¹ := by
    funext x; simp only [B]; rw [div_eq_mul_inv, mul_inv]; ring
  rw [e]
  have := (hs k τ).neg.sub (((hc k τ).mul (hi τ hτ)).mul_const k⁻¹)
  convert this using 1
  simp only [B']; field_simp; ring

theorem hasDerivAt_A' (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : HasDerivAt (A' k) (A'' k τ) τ := by
  have e : A' k = fun x => -k * sin (k * x) - cos (k * x) * x⁻¹
      + sin (k * x) * (x⁻¹) ^ 2 * k⁻¹ := by
    funext x; simp only [A']; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]; ring
  rw [e]
  have := (((hs k τ).const_mul (-k)).sub ((hc k τ).mul (hi τ hτ))).add
    (((hs k τ).mul (hi2 τ hτ)).mul_const k⁻¹)
  convert this using 1
  simp only [A'']; field_simp; ring

theorem hasDerivAt_B' (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : HasDerivAt (B' k) (B'' k τ) τ := by
  have e : B' k = fun x => -k * cos (k * x) + sin (k * x) * x⁻¹
      + cos (k * x) * (x⁻¹) ^ 2 * k⁻¹ := by
    funext x; simp only [B']; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]; ring
  rw [e]
  have := (((hc k τ).const_mul (-k)).add ((hs k τ).mul (hi τ hτ))).add
    (((hc k τ).mul (hi2 τ hτ)).mul_const k⁻¹)
  convert this using 1
  simp only [B'']; field_simp; ring

/-- `A` solves the Mukhanov–Sasaki equation in de Sitter. -/
theorem modeA (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : A'' k τ + (k ^ 2 - 2 / τ ^ 2) * A k τ = 0 := by
  simp only [A'', A]; field_simp; ring

/-- `B` solves the Mukhanov–Sasaki equation in de Sitter. -/
theorem modeB (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : B'' k τ + (k ^ 2 - 2 / τ ^ 2) * B k τ = 0 := by
  simp only [B'', B]; field_simp; ring

/-- **Canonical normalisation:** the Wronskian is `A B' − A' B = −k`, a constant. -/
theorem wronskian (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) : A k τ * B' k τ - A' k τ * B k τ = -k := by
  simp only [A, B, A', B']
  field_simp
  linear_combination (-(k ^ 5 * τ ^ 8)) * (sin_sq_add_cos_sq (k * τ))

/-- Mode amplitude: `A² + B² = 1 + 1/(kτ)²`. -/
theorem amplitude (hk : k ≠ 0) (τ : ℝ) (hτ : τ ≠ 0) :
    A k τ ^ 2 + B k τ ^ 2 = 1 + 1 / (k * τ) ^ 2 := by
  simp only [A, B]
  field_simp
  linear_combination (k ^ 2 * τ ^ 2 + 1) * (sin_sq_add_cos_sq (k * τ))

/-- **Power in each mode:** with `|v|² = (A² + B²)/(2k)` and `a = −1/(Hτ)`,
`k³ |v|²/a² = H²(1 + k²τ²)/2`. -/
theorem power (H : ℝ) (hk : 0 < k) (τ : ℝ) (hτ : τ ≠ 0) :
    k ^ 3 * ((A k τ ^ 2 + B k τ ^ 2) / (2 * k)) / (-1 / (H * τ)) ^ 2 =
      H ^ 2 * (1 + k ^ 2 * τ ^ 2) / 2 := by
  rw [amplitude hk.ne' τ hτ]
  by_cases hH : H = 0
  · subst hH; simp
  · field_simp; ring

/-- **Scale invariance:** outside the horizon (`τ → 0`) the power `k³|v/a|²` tends to `H²/2`,
whatever the wavenumber `k`. -/
theorem scale_invariant (H : ℝ) (hk : 0 < k) :
    Tendsto (fun τ => k ^ 3 * ((A k τ ^ 2 + B k τ ^ 2) / (2 * k)) / (-1 / (H * τ)) ^ 2)
      (𝓝[≠] 0) (𝓝 (H ^ 2 / 2)) := by
  have hcont : Tendsto (fun τ : ℝ => H ^ 2 * (1 + k ^ 2 * τ ^ 2) / 2) (𝓝[≠] 0) (𝓝 (H ^ 2 / 2)) := by
    have : Continuous fun τ : ℝ => H ^ 2 * (1 + k ^ 2 * τ ^ 2) / 2 := by continuity
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (power H hk τ hτ).symm

/-! ## Slow roll: the spectral tilt `n_s − 1 = 3 − 2ν`

Away from exact de Sitter the mode equation becomes `v'' + (k² − (ν² − ¼)/τ²) v = 0`.
De Sitter is `ν = 3/2`. -/

/-- **Scale covariance:** if `f` solves `f'' + (1 − c/x²) f = 0`, then `v(τ) = f(kτ)/√k`
solves `v'' + (k² − c/τ²) v = 0`. Every mode is the same profile in the variable `kτ`. -/
theorem scale_covariance (c : ℝ) (f f' f'' : ℝ → ℝ) (hk : 0 < k)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hode : ∀ x, x ≠ 0 → f'' x + (1 - c / x ^ 2) * f x = 0) (τ : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun τ => f (k * τ) / Real.sqrt k) (k * f' (k * τ) / Real.sqrt k) τ ∧
    HasDerivAt (fun τ => k * f' (k * τ) / Real.sqrt k) (k ^ 2 * f'' (k * τ) / Real.sqrt k) τ ∧
    k ^ 2 * f'' (k * τ) / Real.sqrt k + (k ^ 2 - c / τ ^ 2) * (f (k * τ) / Real.sqrt k) = 0 := by
  have hl : ∀ x, HasDerivAt (fun τ : ℝ => k * τ) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul k
  refine ⟨?_, ?_, ?_⟩
  · have := ((hf (k * τ)).comp τ (hl τ)).div_const (Real.sqrt k)
    convert this using 1; ring
  · have := (((hf' (k * τ)).comp τ (hl τ)).const_mul k).div_const (Real.sqrt k)
    convert this using 1; ring
  · have h := hode (k * τ) (mul_ne_zero hk.ne' hτ)
    have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have : k ^ 2 * f'' (k * τ) / Real.sqrt k + (k ^ 2 - c / τ ^ 2) * (f (k * τ) / Real.sqrt k) =
        k ^ 2 / Real.sqrt k * (f'' (k * τ) + (1 - c / (k * τ) ^ 2) * f (k * τ)) := by
      field_simp; ring
    rw [this, h, mul_zero]

/-- **Superhorizon modes:** `x^{½−ν}` solves the long-wavelength equation
`f'' = (ν² − ¼) f / x²` exactly. -/
theorem superhorizon_mode (ν x : ℝ) (hx : 0 < x) :
    (1/2 - ν) * (1/2 - ν - 1) * x ^ (1/2 - ν - 2) = (ν ^ 2 - 1/4) * x ^ (1/2 - ν) / x ^ 2 := by
  rw [Real.rpow_sub hx, Real.rpow_two]
  field_simp; ring

/-- **The spectral tilt.** With `v ≈ C (kτ)^{½−ν}/√k` outside the horizon and `a = −1/(Hτ)`,
the power `P(k) = k³ |v/a|²` obeys `P(λk) = λ^{3−2ν} P(k)`: a power law with
`n_s − 1 = 3 − 2ν`. It is scale-invariant exactly in de Sitter, `ν = 3/2`. -/
theorem spectral_tilt (C H ν τ l : ℝ) (hτ : 0 < τ) (hl0 : 0 < l) (hk : 0 < k) :
    let P := fun k : ℝ => k ^ 3 * ((C * (k * τ) ^ (1/2 - ν)) ^ 2 / k) * (H * τ) ^ 2
    P (l * k) = l ^ (3 - 2 * ν) * P k := by
  intro P
  simp only [P]
  have e1 : (l * k * τ) ^ (1/2 - ν) = l ^ (1/2 - ν) * (k * τ) ^ (1/2 - ν) := by
    rw [mul_assoc, Real.mul_rpow hl0.le (by positivity)]
  have e2 : l ^ (3 - 2 * ν) = l ^ 2 * (l ^ (1/2 - ν)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_add hl0]
    norm_num; ring_nf
  rw [e1, e2]
  field_simp
  ring

/-- De Sitter (`ν = 3/2`) gives an exactly scale-invariant spectrum, `n_s = 1`. -/
theorem de_sitter_tilt : (3 : ℝ) - 2 * (3/2) = 0 := by norm_num

end FormalPhys.Inflation
