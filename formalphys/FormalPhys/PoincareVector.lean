import Mathlib

/-!
# The Poincaré lemma for vector-valued 1-forms

On a finite-dimensional real normed space `E` (spacetime, or a star-shaped chart), a `C¹` 1-form
`A : E → (E →L F)` is closed if `D_u A(v) = D_v A(u)` (`Closed1`; equivalently `dA = 0` in
`DifferentialForms.lean`).

* `pot A x = ∫₀¹ A(t x) x dt` is the radial homotopy potential;
* `hasFDerivAt_G`: `D_y[A(t y) y] = t D A(t y)(·)(y) + A(t y)`;
* `poincare1`: **`d(pot A) = A`** for every closed `C¹` 1-form: closed 1-forms are exact
  (differentiation under the integral sign, then `t DA(tx)(x) + A(tx) = d/dt[t A(tx)]` by
  closedness and the fundamental theorem of calculus);
* `exact_iff_closed`: a `C¹` 1-form is a gradient iff it is closed (the converse by Schwarz).

In physics: a curl-free static field is a gradient, `E = −∇φ` (electrostatic potential), and a
force field with symmetric Jacobian is conservative.
-/

noncomputable section

open Set Metric intervalIntegral

namespace FormalPhys.PoincareVector

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A closed 1-form: `D_u A(v) = D_v A(u)`. -/
def Closed1 (A : E → E →L[ℝ] F) : Prop := ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u

/-- The radial potential `∫₀¹ A(t x) x dt`. -/
def pot (A : E → E →L[ℝ] F) (x : E) : F := ∫ t in (0 : ℝ)..1, A (t • x) x

def G (A : E → E →L[ℝ] F) (y : E) (t : ℝ) : F := A (t • y) y

def G' (A : E → E →L[ℝ] F) (y : E) (t : ℝ) : E →L[ℝ] F :=
  t • (fderiv ℝ A (t • y)).flip y + A (t • y)

variable {A : E → E →L[ℝ] F}

theorem hasFDerivAt_G (hA : ContDiff ℝ 1 A) (y : E) (t : ℝ) :
    HasFDerivAt (fun y => G A y t) (G' A y t) y := by
  have hc : HasFDerivAt (fun y => A (t • y)) ((fderiv ℝ A (t • y)).comp (t • ContinuousLinearMap.id ℝ E)) y :=
    (hA.differentiable le_rfl (t • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul t)
  have h := hc.clm_apply (hasFDerivAt_id y)
  convert h using 1
  ext v
  simp [G', map_smul]
  abel

theorem continuous_G' (hA : ContDiff ℝ 1 A) :
    Continuous fun p : E × ℝ => G' A p.1 p.2 := by
  have hD : Continuous (fderiv ℝ A) := hA.continuous_fderiv le_rfl
  have hA0 : Continuous A := hA.continuous
  have h1 : Continuous fun p : E × ℝ => (fderiv ℝ A (p.2 • p.1)).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E F).continuous.comp (hD.comp (continuous_snd.smul continuous_fst))
  unfold G'
  exact (continuous_snd.smul (h1.clm_apply continuous_fst)).add
    (hA0.comp (continuous_snd.smul continuous_fst))

/-- **Poincaré lemma**: every closed `C¹` 1-form is the differential of its radial potential. -/
theorem poincare1 (hA : ContDiff ℝ 1 A) (hc : Closed1 A) (x : E) :
    HasFDerivAt (pot A) (A x) x := by
  have hcG := continuous_G' hA
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hcG.continuousOn
  have hGc : ∀ y, Continuous (G A y) := fun y => by
    unfold G; exact (hA.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := G A) (F' := G' A) (x₀ := x)
    (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun y => (hGc y).aestronglyMeasurable)
    ((hGc x).intervalIntegrable _ _)
    ((hcG.comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht y hy => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      exact hC (y, t) ⟨ball_subset_closedBall hy, ht'⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ y _ => hasFDerivAt_G hA y t)
  have hval : ∫ t in (0 : ℝ)..1, G' A x t = A x := by
    have hint : IntervalIntegrable (G' A x) MeasureTheory.volume 0 1 :=
      (hcG.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _
    ext v
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    have hh : ∀ t, HasDerivAt (fun s : ℝ => s • A (s • x) v)
        (G' A x t v) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => A (s • x)) (fderiv ℝ A (t • x) x) t := by
        have := (hA.differentiable le_rfl (t • x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).smul_const x)
        simpa using this
      have h2 := (hasDerivAt_id t).smul (h1.clm_apply (hasDerivAt_const t v))
      convert h2 using 1
      simp only [G', ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.flip_apply, id_eq, one_smul, map_zero, add_zero]
      rw [hc]
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
      ((hcG.comp (continuous_const.prod_mk continuous_id)).clm_apply continuous_const
        |>.intervalIntegrable _ _)]
    simp
  rw [hval] at hderiv
  exact hderiv

/-- A `C¹` 1-form is exact iff it is closed. -/
theorem exact_iff_closed (hA : ContDiff ℝ 1 A) :
    (∃ f : E → F, ∀ x, HasFDerivAt f (A x) x) ↔ Closed1 A := by
  constructor
  · rintro ⟨f, hf⟩ x u v
    have := second_derivative_symmetric hf
      ((hA.differentiable le_rfl x).hasFDerivAt) u v
    exact this
  · intro hc
    exact ⟨pot A, poincare1 hA hc⟩

end FormalPhys.PoincareVector
