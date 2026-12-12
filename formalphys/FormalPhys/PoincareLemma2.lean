import FormalPhys.PoincareVector

/-!
# The Poincaré lemma for 2-forms: closed 2-forms have potentials

A 2-form on a finite-dimensional real normed space `E` is `Φ : E → (E →L E →L F)`,
antisymmetric (`Antisym`), and closed when
`D_a Φ(b, c) − D_b Φ(a, c) + D_c Φ(a, b) = 0` (`Closed2`, i.e. `dΦ = 0` in
`DifferentialForms.lean`).

* `potA Φ x v = ∫₀¹ t Φ(t x)(x, v) dt` is the radial homotopy potential, a 1-form;
* `hasFDerivAt_potA`: it is differentiable, by differentiation under the integral sign;
* `dfderiv_antisym`: derivatives of antisymmetric forms are antisymmetric;
* `poincare2`: **`d(potA Φ) = Φ`** for every closed `C¹` 2-form: the integrand of `d(pot2 Φ)`
  is `d/dt[t² Φ(tx)]` by closedness and antisymmetry.

Physics: the homogeneous Maxwell equation `dF = 0` (in particular `∇·B = 0` with Faraday's law)
is not only implied by `F = dA` (`DifferentialForms.bianchi`) but implies the existence of a
4-potential `A` with `F = dA`.
-/

noncomputable section

open Set Metric intervalIntegral FormalPhys.PoincareVector

namespace FormalPhys.PoincareLemma2

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Antisymmetric 2-forms. -/
def Antisym (Φ : E → E →L[ℝ] E →L[ℝ] F) : Prop := ∀ x a b, Φ x a b = -Φ x b a

/-- Closed 2-forms: `dΦ = 0`. -/
def Closed2 (Φ : E → E →L[ℝ] E →L[ℝ] F) : Prop :=
  ∀ x a b c, fderiv ℝ Φ x a b c - fderiv ℝ Φ x b a c + fderiv ℝ Φ x c a b = 0

/-- `y ↦ Φ(y)(·, v)`, a 1-form for each fixed `v`. -/
def Av (Φ : E → E →L[ℝ] E →L[ℝ] F) (v : E) (y : E) : E →L[ℝ] F := (Φ y).flip v

/-- The radial potential `A(x)(v) = ∫₀¹ t Φ(t x)(x, v) dt`. -/
def potA (Φ : E → E →L[ℝ] E →L[ℝ] F) (x v : E) : F := ∫ t in (0 : ℝ)..1, t • G (Av Φ v) x t

variable {Φ : E → E →L[ℝ] E →L[ℝ] F}

theorem dfderiv_antisym (hΦ : ContDiff ℝ 1 Φ) (hA : Antisym Φ) (x w a b : E) :
    fderiv ℝ Φ x w a b = -fderiv ℝ Φ x w b a := by
  have hd := (hΦ.differentiable le_rfl x).hasFDerivAt
  have h1 := (hd.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have h2 := (hd.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const a x)
  have e : (fun y => Φ y a b) = fun y => -Φ y b a := funext fun y => hA y a b
  have k1 : fderiv ℝ (fun y => Φ y a b) x w = fderiv ℝ Φ x w a b := by rw [h1.fderiv]; simp
  have k2 : fderiv ℝ (fun y => Φ y b a) x w = fderiv ℝ Φ x w b a := by rw [h2.fderiv]; simp
  have k3 : fderiv ℝ (fun y => Φ y a b) x w = -fderiv ℝ (fun y => Φ y b a) x w := by
    rw [e, fderiv_neg]; rfl
  rw [← k1, ← k2, k3]

/-- `L ↦ L(·, v)` as a continuous linear map. -/
def flipApply (v : E) : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) v).comp
    (ContinuousLinearMap.flipₗᵢ ℝ E E F).toContinuousLinearEquiv.toContinuousLinearMap

theorem Av_eq (v : E) : Av Φ v = fun y => flipApply v (Φ y) := rfl

theorem contDiff_Av (hΦ : ContDiff ℝ 1 Φ) (v : E) : ContDiff ℝ 1 (Av Φ v) := by
  rw [Av_eq]; exact (flipApply v).contDiff.comp hΦ

theorem fderiv_Av (hΦ : ContDiff ℝ 1 Φ) (v y w a : E) :
    fderiv ℝ (Av Φ v) y w a = fderiv ℝ Φ y w a v := by
  have h := (flipApply (F := F) v).hasFDerivAt.comp y (hΦ.differentiable le_rfl y).hasFDerivAt
  rw [Av_eq, show (fun y => flipApply v (Φ y)) = ⇑(flipApply (F := F) v) ∘ Φ from rfl, h.fderiv]
  rfl

theorem hasFDerivAt_potA (hΦ : ContDiff ℝ 1 Φ) (v x : E) :
    HasFDerivAt (fun y => potA Φ y v) (∫ t in (0 : ℝ)..1, t • G' (Av Φ v) x t) x := by
  have hAv := contDiff_Av hΦ v
  have hcG := continuous_G' hAv
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hcG.continuousOn
  have hGc : ∀ y, Continuous fun t : ℝ => t • G (Av Φ v) y t := fun y => by
    unfold G
    exact continuous_id.smul
      ((hAv.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)
  have hG'c : Continuous fun t : ℝ => t • G' (Av Φ v) x t :=
    continuous_id.smul (hcG.comp (continuous_const.prod_mk continuous_id))
  have hbound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Ι (0 : ℝ) 1 →
      ∀ y ∈ ball x 1, ‖t • G' (Av Φ v) y t‖ ≤ C := by
    refine Filter.Eventually.of_forall fun t ht y hy => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
    have hb : ‖G' (Av Φ v) y t‖ ≤ C := hC (y, t) ⟨ball_subset_closedBall hy, ht'⟩
    refine (norm_smul_le t (G' (Av Φ v) y t)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ht'.1]
    have hn := norm_nonneg (G' (Av Φ v) y t)
    nlinarith [ht'.2]
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le one_pos
    (Filter.Eventually.of_forall fun y => (hGc y).aestronglyMeasurable)
    ((hGc x).intervalIntegrable _ _) hG'c.aestronglyMeasurable hbound intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ y _ => (hasFDerivAt_G hAv y t).const_smul t)

/-- **Poincaré lemma for 2-forms**: `dA = Φ`, i.e. `D_u A(v) − D_v A(u) = Φ(u, v)`. -/
theorem poincare2 (hΦ : ContDiff ℝ 1 Φ) (hA : Antisym Φ) (hc : Closed2 Φ) (x u v : E) :
    fderiv ℝ (fun y => potA Φ y v) x u - fderiv ℝ (fun y => potA Φ y u) x v = Φ x u v := by
  rw [(hasFDerivAt_potA hΦ v x).fderiv, (hasFDerivAt_potA hΦ u x).fderiv]
  have hI : ∀ w, Continuous fun t : ℝ => t • G' (Av Φ w) x t := fun w =>
    continuous_id.smul ((continuous_G' (contDiff_Av hΦ w)).comp (continuous_const.prod_mk continuous_id))
  rw [ContinuousLinearMap.intervalIntegral_apply ((hI v).intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply ((hI u).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (((hI v).clm_apply continuous_const).intervalIntegrable _ _)
      (((hI u).clm_apply continuous_const).intervalIntegrable _ _)]
  have hh : ∀ t, HasDerivAt (fun s : ℝ => (s ^ 2) • Φ (s • x) u v)
      ((t • G' (Av Φ v) x t) u - (t • G' (Av Φ u) x t) v) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Φ (s • x)) (fderiv ℝ Φ (t • x) x) t := by
      have := (hΦ.differentiable le_rfl (t • x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const x)
      simpa using this
    have h2 := (hasDerivAt_pow 2 t).smul
      ((h1.clm_apply (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t v))
    convert h2 using 1
    simp only [G', ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.flip_apply, fderiv_Av hΦ, map_zero, add_zero]
    have hav : ∀ w a, Av Φ w (t • x) a = Φ (t • x) a w := fun _ _ => rfl
    rw [hav, hav]
    have hcl := hc (t • x) x u v
    have e2 : fderiv ℝ Φ (t • x) v x u =
        fderiv ℝ Φ (t • x) u x v - fderiv ℝ Φ (t • x) x u v := by
      apply sub_eq_zero.mp
      rw [show fderiv ℝ Φ (t • x) v x u - (fderiv ℝ Φ (t • x) u x v - fderiv ℝ Φ (t • x) x u v) =
        fderiv ℝ Φ (t • x) x u v - fderiv ℝ Φ (t • x) u x v + fderiv ℝ Φ (t • x) v x u by abel]
      exact hcl
    rw [e2, hA (t • x) v u]
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    rw [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, show ((2 : ℕ) : ℝ) * t = t + t by push_cast; ring,
      sq, add_smul]
    abel
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    ((((hI v).clm_apply continuous_const).sub
      ((hI u).clm_apply continuous_const)).intervalIntegrable _ _)]
  simp

end FormalPhys.PoincareLemma2
