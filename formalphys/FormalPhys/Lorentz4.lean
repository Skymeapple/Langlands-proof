import Mathlib

/-!
# The Lorentz group in 3+1 dimensions, and relativistic collisions

Minkowski metric `η = diag(1, −1, −1, −1)`; `Λ` is a Lorentz transformation when
`Λᵀ η Λ = η`.

* Lorentz transformations are closed under products, contain `1`, and each has the
  two-sided inverse `η Λᵀ η`, which is again Lorentz: they form a group;
* boosts along `x` and rotations about `z` are Lorentz transformations;
* Lorentz transformations preserve the invariant `p·ηp = E² − |p|²` of every four-vector;
* **collisions**: a beam particle of energy `E` on a fixed target of the same mass `m`
  has `s = 2m² + 2mE`; producing final states of total mass `M` needs
  `E ≥ (M² − 2m²)/(2m)`. Antiproton production `pp → ppp p̄` needs `E ≥ 7m`.
-/

open Matrix Real

noncomputable section

namespace FormalPhys.Lorentz4

def η4 : Matrix (Fin 4) (Fin 4) ℝ := diagonal (fun i => if i = 0 then 1 else -1)

def IsLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * η4 * Λ = η4

theorem η4_sq : η4 * η4 = 1 := by
  rw [η4, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  split_ifs <;> norm_num

theorem isLorentz_one : IsLorentz 1 := by simp [IsLorentz]

theorem isLorentz_mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsLorentz A) (hB : IsLorentz B) :
    IsLorentz (A * B) := by
  unfold IsLorentz at *
  rw [transpose_mul, show Bᵀ * Aᵀ * η4 * (A * B) = Bᵀ * (Aᵀ * η4 * A) * B by
    simp only [Matrix.mul_assoc], hA, hB]

/-- The inverse of a Lorentz transformation is `η Λᵀ η`, two-sided. -/
theorem lorentz_inverse {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) :
    (η4 * Λᵀ * η4) * Λ = 1 ∧ Λ * (η4 * Λᵀ * η4) = 1 := by
  have hl : (η4 * Λᵀ * η4) * Λ = 1 := by
    rw [show η4 * Λᵀ * η4 * Λ = η4 * (Λᵀ * η4 * Λ) by simp only [Matrix.mul_assoc], h, η4_sq]
  exact ⟨hl, Matrix.mul_eq_one_comm.mp hl⟩

theorem transpose_η4 : η4ᵀ = η4 := by simp [η4]

/-- The inverse is again Lorentz. -/
theorem isLorentz_inv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) :
    IsLorentz (η4 * Λᵀ * η4) := by
  have hr := (lorentz_inverse h).2
  unfold IsLorentz
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_η4]
  have e : η4 * (Λ * η4) * η4 = η4 * Λ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, η4_sq, Matrix.mul_one]
  rw [e, Matrix.mul_assoc η4 Λ, hr, Matrix.mul_one]

/-- The Lorentz group as a submonoid in which every element has a Lorentz inverse. -/
def lorentzMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {Λ | IsLorentz Λ}
  one_mem' := isLorentz_one
  mul_mem' := isLorentz_mul

/-- Entrywise form of `Λᵀ η Λ`. -/
theorem lorentz_entry (Λ : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (Λᵀ * η4 * Λ) i j = ∑ k, Λ k i * (if k = 0 then 1 else -1) * Λ k j := by
  rw [Matrix.mul_apply]; congr 1; funext k
  simp only [η4, Matrix.mul_diagonal, transpose_apply]

def boostX (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![cosh φ, sinh φ, 0, 0; sinh φ, cosh φ, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

def rotZ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, cos θ, -sin θ, 0; 0, sin θ, cos θ, 0; 0, 0, 0, 1]

theorem boostX_lorentz (φ : ℝ) : IsLorentz (boostX φ) := by
  have h := cosh_sq_sub_sinh_sq φ
  unfold IsLorentz
  ext i j; rw [lorentz_entry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [boostX, η4, diagonal_apply, Matrix.vecHead, Matrix.vecTail] <;> nlinarith [h]

theorem rotZ_lorentz (θ : ℝ) : IsLorentz (rotZ θ) := by
  have h := sin_sq_add_cos_sq θ
  unfold IsLorentz
  ext i j; rw [lorentz_entry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [rotZ, η4, diagonal_apply, Matrix.vecHead, Matrix.vecTail] <;> nlinarith [h]

/-- Lorentz transformations preserve the invariant mass `p·ηp`. -/
theorem invariant_preserved {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) (p : Fin 4 → ℝ) :
    (Λ *ᵥ p) ⬝ᵥ (η4 *ᵥ (Λ *ᵥ p)) = p ⬝ᵥ (η4 *ᵥ p) := by
  calc (Λ *ᵥ p) ⬝ᵥ (η4 *ᵥ (Λ *ᵥ p)) = (p ᵥ* Λᵀ) ⬝ᵥ (η4 *ᵥ (Λ *ᵥ p)) := by
        rw [vecMul_transpose]
    _ = p ⬝ᵥ (Λᵀ *ᵥ (η4 *ᵥ (Λ *ᵥ p))) := by rw [← dotProduct_mulVec]
    _ = p ⬝ᵥ ((Λᵀ * η4 * Λ) *ᵥ p) := by rw [mulVec_mulVec, mulVec_mulVec]
    _ = p ⬝ᵥ (η4 *ᵥ p) := by rw [h]

/-- Fixed-target invariant: with `E² − P² = m²` (beam) and a target at rest,
`s = (E + m)² − P² = 2m² + 2mE`. -/
theorem fixed_target_s (m E P : ℝ) (h : E ^ 2 - P ^ 2 = m ^ 2) :
    (E + m) ^ 2 - P ^ 2 = 2 * m ^ 2 + 2 * m * E := by nlinarith [h]

/-- Production threshold: `s ≥ M²` iff `E ≥ (M² − 2m²)/(2m)`. -/
theorem threshold (m E M : ℝ) (hm : 0 < m) :
    M ^ 2 ≤ 2 * m ^ 2 + 2 * m * E ↔ (M ^ 2 - 2 * m ^ 2) / (2 * m) ≤ E := by
  rw [div_le_iff (by positivity)]; constructor <;> intro h <;> linarith

/-- Antiproton production `pp → ppp p̄` (final mass `4m`) needs beam energy `≥ 7m`. -/
theorem antiproton_threshold (m : ℝ) (hm : 0 < m) :
    ((4 * m) ^ 2 - 2 * m ^ 2) / (2 * m) = 7 * m := by
  field_simp; ring

end FormalPhys.Lorentz4
