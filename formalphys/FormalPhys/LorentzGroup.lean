import Mathlib

/-!
# The Lorentz group in 1+1 dimensions

Boosts `Λ(η) = [[cosh η, sinh η], [sinh η, cosh η]]` with rapidity `η`, Minkowski metric
`g = diag(1, −1)`.

* each boost is a Lorentz transformation: `Λᵀ g Λ = g`;
* boosts compose by **adding rapidities**: `Λ(η) Λ(ζ) = Λ(η + ζ)`, `Λ(0) = 1`, so
  `η ↦ Λ(η)` is a group homomorphism from `(ℝ, +)`, with inverse `Λ(−η)`;
* velocities `v = tanh η` therefore compose by `(u + v)/(1 + uv)`;
* every boost has determinant 1 (proper, orthochronous: `cosh η ≥ 1`).
-/

open Real Matrix

noncomputable section

namespace FormalPhys.LorentzGroup

def boost (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cosh η, sinh η; sinh η, cosh η]

def minkowski : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem boost_transpose (η : ℝ) : (boost η)ᵀ = boost η := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Boosts preserve the Minkowski metric. -/
theorem boost_preserves_metric (η : ℝ) : (boost η)ᵀ * minkowski * boost η = minkowski := by
  have h := cosh_sq_sub_sinh_sq η
  rw [boost_transpose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost, minkowski, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]

/-- Rapidities add under composition. -/
theorem boost_add (η ζ : ℝ) : boost η * boost ζ = boost (η + ζ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost, Matrix.mul_apply, Fin.sum_univ_two, cosh_add, sinh_add] <;> ring

theorem boost_zero : boost 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boost]

theorem boost_inverse (η : ℝ) : boost η * boost (-η) = 1 := by
  rw [boost_add, add_neg_cancel, boost_zero]

/-- `η ↦ Λ(η)` as a monoid homomorphism from `Multiplicative ℝ`. -/
def boostHom : Multiplicative ℝ →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun η := boost (Multiplicative.toAdd η)
  map_one' := boost_zero
  map_mul' _ _ := (boost_add _ _).symm

theorem boost_det (η : ℝ) : (boost η).det = 1 := by
  simp [boost, Matrix.det_fin_two]; nlinarith [cosh_sq_sub_sinh_sq η]

/-- Velocity addition from rapidity addition: `tanh(η+ζ) = (tanh η + tanh ζ)/(1 + tanh η tanh ζ)`. -/
theorem velocity_composition (η ζ : ℝ) :
    tanh (η + ζ) = (tanh η + tanh ζ) / (1 + tanh η * tanh ζ) := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  have : cosh η * cosh ζ + sinh η * sinh ζ ≠ 0 := by
    rw [← cosh_add]; exact (cosh_pos _).ne'
  field_simp
  ring

end FormalPhys.LorentzGroup
