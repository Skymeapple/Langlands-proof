import Mathlib
import Modularity32.Form

/-!
# Holomorphy and vanishing at the cusps of `η(4z)² η(8z)²`

The twelfth power of the function is `Δ(4z) Δ(8z)`, and `Δ` is a cusp form, so its translates by
rational matrices vanish at every cusp.
-/

namespace Modularity32

open UpperHalfPlane ModularForm Complex Matrix MatrixGroups Filter Topology ConjAct
open Matrix.SpecialLinearGroup (mapGL)
open scoped Manifold Pointwise

local notation "Δ" => ModularForm.discriminant

/-- `diag(N, 1)` over `ℚ`. -/
noncomputable def scaleQ (N : ℕ) [NeZero N] : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(N : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne])

/-- `diag(N, 1)` over `ℝ`. -/
noncomputable def scale (N : ℕ) [NeZero N] : GL (Fin 2) ℝ := (scaleQ N).map (Rat.castHom ℝ)

variable (N : ℕ) [NeZero N]

theorem scale_val : (scale N : Matrix (Fin 2) (Fin 2) ℝ) = !![(N : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scale, scaleQ]

theorem scale_det : (scale N).det.val = N := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, scale_val]
  simp [Matrix.det_fin_two]

theorem scale_det_pos : 0 < (scale N).det.val := by
  rw [scale_det]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

theorem denom_scale (z : ℂ) : denom (scale N) z = 1 := by
  simp [denom, scale_val]

theorem coe_scale_smul (z : ℍ) : ((scale N • z : ℍ) : ℂ) = N * z := by
  rw [coe_smul_of_det_pos (scale_det_pos N), denom_scale]
  simp [num, scale_val]

theorem slash_scale (f : ℍ → ℂ) (k : ℤ) (z : ℍ) :
    (f ∣[k] scale N) z = f (scale N • z) * (N : ℂ) ^ (k - 1) := by
  have hpos : 0 < (scale N : Matrix (Fin 2) (Fin 2) ℝ).det := by
    have := scale_det_pos N
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  rw [ModularForm.slash_apply, denom_scale, scale_det]
  simp [σ, hpos]

/-- `Δ ∣ diag(N,1) γ` vanishes at `i∞` for every `γ ∈ SL(2, ℤ)`. -/
theorem discriminant_scale_slash_isZeroAtImInfty (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (Δ ∣[(12 : ℤ)] (scale N * mapGL ℝ γ)) := by
  have h1 : IsCusp (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ)) 𝒮ℒ := isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩
  have h2 := h1.smul (scale N)
  have : (toConjAct (scale N) • 𝒮ℒ).IsArithmetic := CongruenceSubgroup.isArithmetic_conj_SL2Z (scaleQ N)
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at h2
  exact CuspForm.discriminant.zero_at_cusps' h2 _ (mul_smul _ _ _)

theorem discriminant_scale_slash_apply (γ : SL(2, ℤ)) (z : ℍ) :
    (Δ ∣[(12 : ℤ)] (scale N * mapGL ℝ γ)) z =
      η (N * ((γ • z : ℍ) : ℂ)) ^ 24 * (N : ℂ) ^ 11 * denom γ z ^ (-12 : ℤ) := by
  rw [SlashAction.slash_mul]
  change ((Δ ∣[(12 : ℤ)] scale N) ∣[(12 : ℤ)] γ) z = _
  rw [ModularForm.SL_slash_apply, slash_scale, ModularForm.discriminant, coe_scale_smul]
  norm_num

theorem fFun_slash_pow (γ : SL(2, ℤ)) (z : ℍ) :
    ((fFun ∣[(2 : ℤ)] γ) z) ^ 12 =
      ((4 : ℂ) ^ 11 * 8 ^ 11)⁻¹ *
        ((Δ ∣[(12 : ℤ)] (scale 4 * mapGL ℝ γ)) z * (Δ ∣[(12 : ℤ)] (scale 8 * mapGL ℝ γ)) z) := by
  rw [discriminant_scale_slash_apply, discriminant_scale_slash_apply, ModularForm.SL_slash_apply,
    fFun]
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  simp only [_root_.zpow_neg, Nat.cast_ofNat]
  field_simp

/-- `(η(4z)² η(8z)²) ∣ γ` vanishes at `i∞` for every `γ ∈ SL(2, ℤ)`. -/
theorem fFun_slash_isZeroAtImInfty (γ : SL(2, ℤ)) : IsZeroAtImInfty (fFun ∣[(2 : ℤ)] γ) := by
  have h4 := discriminant_scale_slash_isZeroAtImInfty 4 γ
  have h8 := discriminant_scale_slash_isZeroAtImInfty 8 γ
  have hprod : Tendsto (fun z => ((fFun ∣[(2 : ℤ)] γ) z) ^ 12) atImInfty (𝓝 0) := by
    have := (h4.mul h8).const_mul (((4 : ℂ) ^ 11 * 8 ^ 11)⁻¹)
    simp only [mul_zero] at this
    refine this.congr fun z => ?_
    rw [fFun_slash_pow]
  unfold IsZeroAtImInfty ZeroAtFilter
  rw [tendsto_zero_iff_norm_tendsto_zero] at hprod ⊢
  have h := hprod.rpow_const (p := (1 / 12 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h
  refine h.congr fun z => ?_
  rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- `η(4z)² η(8z)²` is holomorphic on the upper half-plane. -/
theorem fFun_mdifferentiable : MDiff fFun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z : ℂ => η (4 * z) ^ 2 * η (8 * z) ^ 2) upperHalfPlaneSet := by
    intro z hz
    have h4 : (4 * z) ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet] using hz
    have h8 : (8 * z) ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet] using hz
    have d4 : DifferentiableAt ℂ (fun z : ℂ => η (4 * z)) z :=
      (differentiableAt_eta_of_mem_upperHalfPlaneSet h4).comp z (by fun_prop)
    have d8 : DifferentiableAt ℂ (fun z : ℂ => η (8 * z)) z :=
      (differentiableAt_eta_of_mem_upperHalfPlaneSet h8).comp z (by fun_prop)
    exact ((d4.pow 2).mul (d8.pow 2)).differentiableWithinAt
  refine h.congr fun z hz => ?_
  simp [fFun, ofComplex_apply_of_im_pos hz]

end Modularity32
