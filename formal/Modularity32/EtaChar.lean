import Mathlib
import Modularity32.Form

/-!
# The transformation law of `η²` and the invariance of `η(4z)² η(8z)²` under `Γ₀(32)`
-/

namespace Modularity32

open UpperHalfPlane ModularForm Complex Matrix Function
open scoped MatrixGroups Real ModularGroup

/-- `η²` on the upper half-plane. -/
noncomputable def hFun (z : ℍ) : ℂ := η (z : ℂ) ^ 2

/-- The primitive twelfth root of unity `exp(2πi/12)`. -/
noncomputable def zeta12 : ℂ := cexp (2 * π * I / 12)

theorem zeta12_pow_three : zeta12 ^ 3 = I := by
  rw [zeta12, ← Complex.exp_natCast_mul]
  rw [show ((3 : ℕ) : ℂ) * (2 * π * I / 12) = π / 2 * I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem zeta12_pow_twelve : zeta12 ^ 12 = 1 := by
  rw [show 12 = 3 * 4 by norm_num, pow_mul, zeta12_pow_three, I_pow_four]

theorem zeta12_pow_nine : zeta12 ^ 9 = -I := by
  rw [show 9 = 3 * 3 by norm_num, pow_mul, zeta12_pow_three, pow_succ, I_sq]; ring

theorem zeta12_pow_val_add (u v : ZMod 12) :
    zeta12 ^ (u + v).val = zeta12 ^ u.val * zeta12 ^ v.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ zeta12_pow_twelve]

theorem csqrt_sq {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_natCast_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z by push_cast; ring, exp_log hz]

theorem hFun_slash_S : hFun ∣[(1 : ℤ)] ModularGroup.S = zeta12 ^ 9 • hFun := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, zeta12_pow_nine]
  have he : η (-(↑z)⁻¹) = (sqrt I)⁻¹ * (sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.coe_im_pos
  have hz := ne_zero z
  have key : hFun (mk (-z : ℂ)⁻¹ z.im_inv_neg_coe_pos) = I⁻¹ * ((z : ℂ) * η z ^ 2) := by
    change η ((-(z : ℂ))⁻¹) ^ 2 = _
    rw [inv_neg, he, mul_pow, mul_pow, inv_pow, csqrt_sq hz, csqrt_sq I_ne_zero]
  rw [key, ModularGroup.denom_S]
  simp only [hFun, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg, zpow_one, inv_I]
  field_simp

theorem eta_one_add_sq (w : ℂ) : η (1 + w) ^ 2 = zeta12 * η w ^ 2 := by
  have hq : ∀ n, eta_q n (1 + w) = eta_q n w := by
    intro n
    rw [eta_q_eq_pow, eta_q_eq_pow]
    congr 1
    rw [mul_add, Complex.exp_add]; simp
  have h24 : Periodic.qParam 24 (1 + w) ^ 2 = zeta12 * Periodic.qParam 24 w ^ 2 := by
    simp only [Periodic.qParam, zeta12, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  unfold ModularForm.eta
  simp only [hq]
  rw [mul_pow, h24]
  ring

theorem hFun_slash_T : hFun ∣[(1 : ℤ)] ModularGroup.T = zeta12 ^ 1 • hFun := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, pow_one]
  have hd : denom ModularGroup.T z = 1 := by simp [ModularGroup.T, denom]
  rw [hd]
  simp only [hFun, Pi.smul_apply, smul_eq_mul, coe_vadd]
  rw [show (((1 : ℝ) : ℂ) + (z : ℂ)) = 1 + z by simp, eta_one_add_sq]
  simp

/-! ## The character of `η²` -/

/-- The exponent of the character of `η²`, as a function of the entries modulo 12. -/
def etaPhi (a b c d : ZMod 12) : ZMod 12 :=
  (1 - c * c) * (b * d + 3 * (c - 1) * d + c + 3) + c * (a + d - 3)

theorem phi_S : ∀ a b c d : ZMod 12, a * d - b * c = 1 →
    etaPhi b (-a) d (-c) = etaPhi a b c d + 9 := by decide +kernel

theorem phi_T : ∀ a b c d : ZMod 12, a * d - b * c = 1 →
    etaPhi a (a + b) c (c + d) = etaPhi a b c d + 1 := by decide +kernel

theorem phi_level : ∀ a b c d : ZMod 12, a * d - 32 * b * c = 1 →
    etaPhi a (4 * b) (8 * c) d + etaPhi a (8 * b) (4 * c) d = 0 := by decide +kernel

/-- The exponent of the character of `η²` on `SL(2, ℤ)`. -/
def phiSL (γ : SL(2, ℤ)) : ZMod 12 :=
  etaPhi ((γ 0 0 : ℤ) : ZMod 12) ((γ 0 1 : ℤ) : ZMod 12) ((γ 1 0 : ℤ) : ZMod 12)
    ((γ 1 1 : ℤ) : ZMod 12)

theorem det_cast (γ : SL(2, ℤ)) :
    ((γ 0 0 : ℤ) : ZMod 12) * ((γ 1 1 : ℤ) : ZMod 12) -
      ((γ 0 1 : ℤ) : ZMod 12) * ((γ 1 0 : ℤ) : ZMod 12) = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod 12) h

theorem phiSL_mul_S (γ : SL(2, ℤ)) : phiSL (γ * ModularGroup.S) = phiSL γ + 9 := by
  have h := phi_S _ _ _ _ (det_cast γ)
  simpa [phiSL, SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
    Fin.sum_univ_two] using h

theorem phiSL_mul_T (γ : SL(2, ℤ)) : phiSL (γ * ModularGroup.T) = phiSL γ + 1 := by
  have h := phi_T _ _ _ _ (det_cast γ)
  simpa [phiSL, SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.mul_apply,
    Fin.sum_univ_two] using h

theorem slash_right_cancel {F G : ℍ → ℂ} (y : SL(2, ℤ))
    (h : F ∣[(1 : ℤ)] y = G ∣[(1 : ℤ)] y) : F = G := by
  have h2 := congrArg (fun f => f ∣[(1 : ℤ)] y⁻¹) h
  simpa [← SlashAction.slash_mul] using h2

/-- One generator step, in both directions. -/
theorem step (y : SL(2, ℤ)) (c : ZMod 12)
    (hy : hFun ∣[(1 : ℤ)] y = zeta12 ^ c.val • hFun)
    (hφ : ∀ x, phiSL (x * y) = phiSL x + c) (w : SL(2, ℤ)) :
    hFun ∣[(1 : ℤ)] (w * y) = zeta12 ^ (phiSL (w * y)).val • hFun ↔
      hFun ∣[(1 : ℤ)] w = zeta12 ^ (phiSL w).val • hFun := by
  have e : (zeta12 ^ (phiSL w).val • hFun) ∣[(1 : ℤ)] y =
      zeta12 ^ (phiSL (w * y)).val • hFun := by
    rw [SL_smul_slash, hy, smul_smul, hφ, zeta12_pow_val_add]
  constructor
  · intro h
    apply slash_right_cancel y
    rw [e, ← h, SlashAction.slash_mul]
  · intro h
    rw [SlashAction.slash_mul, h, e]

/-- The transformation law of `η²` under all of `SL(2, ℤ)`:
`η(γz)² = ζ₁₂^{φ(γ)} (cz + d) η(z)²`. -/
theorem hFun_slash (γ : SL(2, ℤ)) :
    hFun ∣[(1 : ℤ)] γ = zeta12 ^ (phiSL γ).val • hFun := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  have hS := step ModularGroup.S 9 (by rw [show (9 : ZMod 12).val = 9 from rfl]; exact hFun_slash_S) phiSL_mul_S
  have hT := step ModularGroup.T 1 (by rw [show (1 : ZMod 12).val = 1 from rfl]; exact hFun_slash_T) phiSL_mul_T
  induction hmem using Subgroup.closure_induction_right with
  | one =>
    have : phiSL 1 = 0 := by simp [phiSL, etaPhi]
    simp [this]
  | mul_right x hx y hy ih =>
    rcases hy with rfl | rfl
    · exact (hS x).mpr ih
    · exact (hT x).mpr ih
  | mul_inv_cancel x hx y hy ih =>
    rcases hy with rfl | rfl
    · apply (hS _).mp; simpa using ih
    · apply (hT _).mp; simpa using ih

/-! ## Level 32 -/

theorem smul_scale (N : ℤ) (g g' : SL(2, ℤ)) (z z' : ℍ) (hz : (z' : ℂ) = N * z)
    (h00 : g' 0 0 = g 0 0) (h01 : g' 0 1 = N * g 0 1) (h10 : g 1 0 = N * g' 1 0)
    (h11 : g' 1 1 = g 1 1) :
    ((g' • z' : ℍ) : ℂ) = N * ((g • z : ℍ) : ℂ) ∧ denom g' z' = denom g z := by
  constructor
  · rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, h00, h01, h10, h11, hz]
    simp only [eq_intCast, Int.cast_mul, ofReal_intCast, ofReal_mul]
    rw [show (N : ℂ) * (g' 1 0 : ℤ) * z + (g 1 1 : ℤ) = (g' 1 0 : ℤ) * (N * z) + (g 1 1 : ℤ) by
      ring]
    ring
  · simp only [denom, hz]
    simp [h10, h11]
    ring

theorem hFun_smul (γ : SL(2, ℤ)) (z : ℍ) :
    hFun (γ • z) = zeta12 ^ (phiSL γ).val * hFun z * denom γ z := by
  have h := congrFun (hFun_slash γ) z
  rw [SL_slash_apply] at h
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  simp only [Pi.smul_apply, smul_eq_mul, _root_.zpow_neg, zpow_one] at h
  field_simp at h
  rw [h]; ring

/-- `η(4z)² η(8z)²` is invariant under the weight 2 action of `Γ₀(32)`. -/
theorem fFun_slash_of_mem_Gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 32) :
    fFun ∣[(2 : ℤ)] γ = fFun := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨c0, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 32).mp hγ
  have hc' : γ 1 0 = 32 * c0 := by exact_mod_cast hc
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rwa [Matrix.det_fin_two] at h
  let γ4 : SL(2, ℤ) := ⟨!![γ 0 0, 4 * γ 0 1; 8 * c0, γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc'] at hdet; linarith⟩
  let γ8 : SL(2, ℤ) := ⟨!![γ 0 0, 8 * γ 0 1; 4 * c0, γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [hc'] at hdet; linarith⟩
  have hsum : phiSL γ4 + phiSL γ8 = 0 := by
    have hd12 : ((γ 0 0 : ℤ) : ZMod 12) * ((γ 1 1 : ℤ) : ZMod 12) -
        32 * ((γ 0 1 : ℤ) : ZMod 12) * ((c0 : ℤ) : ZMod 12) = 1 := by
      have : γ 0 0 * γ 1 1 - 32 * γ 0 1 * c0 = 1 := by rw [hc'] at hdet; linarith
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 12) this
    have h := phi_level _ _ _ _ hd12
    simpa [phiSL, γ4, γ8] using h
  ext z
  let z4 : ℍ := mk (4 * (z : ℂ)) (by simpa using z.im_pos)
  let z8 : ℍ := mk (8 * (z : ℂ)) (by simpa using z.im_pos)
  obtain ⟨e4, d4⟩ := smul_scale 4 γ γ4 z z4 (by simp [z4]) (by simp [γ4]) (by simp [γ4])
    (by simp [γ4, hc']; ring) (by simp [γ4])
  obtain ⟨e8, d8⟩ := smul_scale 8 γ γ8 z z8 (by simp [z8]) (by simp [γ8]) (by simp [γ8])
    (by simp [γ8, hc']; ring) (by simp [γ8])
  have h4 := hFun_smul γ4 z4
  have h8 := hFun_smul γ8 z8
  rw [d4] at h4
  rw [d8] at h8
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have hz1 : zeta12 ^ (phiSL γ4).val * zeta12 ^ (phiSL γ8).val = 1 := by
    rw [← zeta12_pow_val_add, hsum]; simp
  have hf : fFun (γ • z) = hFun (γ4 • z4) * hFun (γ8 • z8) := by
    simp only [fFun, hFun, e4, e8]; push_cast; rfl
  have hf0 : fFun z = hFun z4 * hFun z8 := rfl
  rw [SL_slash_apply, hf, h4, h8, hf0]
  simp only [_root_.zpow_neg]
  rw [show (zeta12 ^ (phiSL γ4).val * hFun z4 * denom γ z *
      (zeta12 ^ (phiSL γ8).val * hFun z8 * denom γ z)) =
      (zeta12 ^ (phiSL γ4).val * zeta12 ^ (phiSL γ8).val) * (hFun z4 * hFun z8) *
        denom γ z ^ (2 : ℤ) by rw [zpow_ofNat]; ring, hz1]
  field_simp

end Modularity32
