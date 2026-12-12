import Mathlib

/-!
# The Lorentz-invariant measure on the mass hyperbola

States of a particle of mass `m > 0` in `1+1` dimensions are wave functions on the mass
shell `E² − p² = m²`, `E = ω p = √(m² + p²)`. Unitarity of the induced representation
requires a Lorentz-invariant measure there, and the invariant measure is `dp / ω p`.

* `boost`: the boost of rapidity `φ` acting on the momentum of a mass-shell point,
  `p ↦ p cosh φ + ω p sinh φ`, with `ω_boost`: the energy transforms as
  `ω (boost p) = ω p cosh φ + p sinh φ`, so the boost stays on the mass shell.
* `boost_sinh`: in the rapidity coordinate `p = m sinh y` a boost is the translation
  `y ↦ y + φ`.
* `measure_rapidity`: `∫ g p / ω p dp = ∫ g (m sinh y) dy`, by the change of variables
  `p = m sinh y` (`dp = m cosh y dy = ω dy`).
* `invariant_measure`: **Lorentz invariance**,
  `∫ g (boost φ p) / ω p dp = ∫ g p / ω p dp` for every `g` and every rapidity.
* `boost_add`: boosts compose by adding rapidities.
-/

noncomputable section

open Real MeasureTheory

namespace FormalPhys.LorentzMeasure

variable {m : ℝ}

/-- The energy on the mass shell. -/
def ω (m p : ℝ) : ℝ := √(m ^ 2 + p ^ 2)

/-- A boost of rapidity `φ` acting on the spatial momentum of a mass-shell point. -/
def boost (m φ p : ℝ) : ℝ := p * cosh φ + ω m p * sinh φ

lemma ω_sinh (hm : 0 < m) (y : ℝ) : ω m (m * sinh y) = m * cosh y := by
  unfold ω
  rw [show m ^ 2 + (m * sinh y) ^ 2 = (m * cosh y) ^ 2 by rw [mul_pow, mul_pow, cosh_sq]; ring]
  exact Real.sqrt_sq (by positivity)

lemma ω_pos (hm : 0 < m) (p : ℝ) : 0 < ω m p := Real.sqrt_pos.2 (by positivity)

/-- In the rapidity coordinate, a boost is a translation. -/
theorem boost_sinh (hm : 0 < m) (φ y : ℝ) : boost m φ (m * sinh y) = m * sinh (y + φ) := by
  unfold boost; rw [ω_sinh hm, sinh_add]; ring

/-- Every momentum has a rapidity. -/
lemma exists_rapidity (hm : 0 < m) (p : ℝ) : ∃ y, m * sinh y = p :=
  ⟨arsinh (p / m), by rw [sinh_arsinh]; field_simp⟩

/-- The boosted energy: `ω (boost p) = ω p cosh φ + p sinh φ`. -/
theorem ω_boost (hm : 0 < m) (φ p : ℝ) :
    ω m (boost m φ p) = ω m p * cosh φ + p * sinh φ := by
  obtain ⟨y, rfl⟩ := exists_rapidity hm p
  rw [boost_sinh hm, ω_sinh hm, ω_sinh hm, cosh_add]; ring

/-- Boosts compose by adding rapidities. -/
theorem boost_add (hm : 0 < m) (φ ψ p : ℝ) :
    boost m φ (boost m ψ p) = boost m (φ + ψ) p := by
  obtain ⟨y, rfl⟩ := exists_rapidity hm p
  rw [boost_sinh hm, boost_sinh hm, boost_sinh hm, add_assoc, add_comm ψ φ]

/-- The invariant measure in rapidity coordinates: `dp / ω = dy`. -/
theorem measure_rapidity (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ p, g p / ω m p = ∫ y, g (m * sinh y) := by
  have himage : (fun y => m * sinh y) '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.eq_univ_of_forall fun p => exists_rapidity hm p
  have hderiv : ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun y => m * sinh y) (m * cosh y) Set.univ y :=
    fun y _ => ((hasDerivAt_sinh y).const_mul m).hasDerivWithinAt
  have hinj : Set.InjOn (fun y => m * sinh y) Set.univ := fun a _ b _ h =>
    sinh_injective (mul_left_cancel₀ hm.ne' h)
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj
    (fun p => g p / ω m p)
  rw [himage, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext y
  rw [ω_sinh hm, abs_of_pos (by positivity), smul_eq_mul]
  have : m * cosh y ≠ 0 := by positivity
  field_simp

/-- **Lorentz invariance of `dp / ω`.** -/
theorem invariant_measure (hm : 0 < m) (φ : ℝ) (g : ℝ → ℝ) :
    ∫ p, g (boost m φ p) / ω m p = ∫ p, g p / ω m p := by
  rw [measure_rapidity hm (fun p => g (boost m φ p)), measure_rapidity hm g]
  simp only [boost_sinh hm]
  exact integral_add_right_eq_self (fun y => g (m * sinh y)) φ

end FormalPhys.LorentzMeasure
