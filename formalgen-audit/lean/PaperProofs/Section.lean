/-
Why the rigidity of a radially graded wall is B = π ∫ E(r) r³ dr.

The bending rigidity of a section about the x-axis is ∫∫ E y² dA. For an annulus
r_i ≤ ρ ≤ r_o whose modulus depends only on the radius ρ = √(x² + y²), polar
coordinates turn this into (∫_{r_i}^{r_o} E(r) r³ dr)(∫_{−π}^{π} sin²θ dθ), and the
angular factor is π. FormalGen's `B_g = pi * J3` relies on exactly this step.
-/
import Mathlib

open Real MeasureTheory Set

noncomputable section

namespace PaperProofs

/-- Radius of a point of the plane (Euclidean, not the sup norm of `ℝ × ℝ`). -/
def radius (p : ℝ × ℝ) : ℝ := √(p.1 ^ 2 + p.2 ^ 2)

/-- The annular wall r_i ≤ ρ ≤ r_o. -/
def annulus (ri ro : ℝ) : Set (ℝ × ℝ) := {p | ri ≤ radius p ∧ radius p ≤ ro}

/-- Bending rigidity about the x-axis: ∫∫_wall E(ρ) y² dA. -/
def sectionRigidity (E : ℝ → ℝ) (ri ro : ℝ) : ℝ :=
  ∫ p, (annulus ri ro).indicator (fun p => E (radius p) * p.2 ^ 2) p

theorem radius_polar {r θ : ℝ} (hr : 0 < r) : radius (r * cos θ, r * sin θ) = r := by
  simp only [radius]
  rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) by ring,
    cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]

theorem integral_sin_sq_full : ∫ θ in Ioo (-π) π, sin θ ^ 2 = π := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_sin_sq]
  simp

theorem sectionRigidity_eq (E : ℝ → ℝ) (ri ro : ℝ) (h0 : 0 < ri) (h : ri ≤ ro) :
    sectionRigidity E ri ro = π * ∫ r in ri..ro, E r * r ^ 3 := by
  unfold sectionRigidity
  rw [← integral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target,
      p.1 • (annulus ri ro).indicator (fun p => E (radius p) * p.2 ^ 2) (polarCoord.symm p) =
        (Icc ri ro).indicator (fun r => E r * r ^ 3) p.1 * sin p.2 ^ 2 := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    simp only [mem_Ioi] at hr
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases hm : r ∈ Icc ri ro
    · have : (r * cos θ, r * sin θ) ∈ annulus ri ro := by
        simp only [annulus, mem_setOf_eq, radius_polar hr]; exact hm
      rw [indicator_of_mem this, indicator_of_mem hm, radius_polar hr]
      ring
    · have : (r * cos θ, r * sin θ) ∉ annulus ri ro := by
        simp only [annulus, mem_setOf_eq, radius_polar hr]; exact hm
      rw [indicator_of_not_mem this, indicator_of_not_mem hm]
      ring
  rw [setIntegral_congr (polarCoord.open_target.measurableSet) hpt, polarCoord_target,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (μ := volume) (ν := volume)
      ((Icc ri ro).indicator (fun r => E r * r ^ 3)) (fun θ => sin θ ^ 2),
    integral_sin_sq_full,
    setIntegral_indicator measurableSet_Icc,
    show Ioi (0 : ℝ) ∩ Icc ri ro = Icc ri ro from inter_eq_right.mpr
      (fun x hx => mem_Ioi.mpr (lt_of_lt_of_le h0 hx.1)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  ring

end PaperProofs

end
