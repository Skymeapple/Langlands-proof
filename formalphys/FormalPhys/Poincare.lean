import FormalPhys.Lorentz4

/-!
# The Poincaré group acting on momentum-space wave functions

Wigner's spin-0 representation: a Poincaré element `(a, Λ)` (translation `a`, Lorentz `Λ`) acts
on momentum-space wave functions by

  `(U(a,Λ)ψ)(p) = e^{i⟨p,a⟩} ψ(Λ⁻¹p)`,  `⟨p,a⟩ = pᵀηa`,  `Λ⁻¹ = ηΛᵀη`.

* `rep_mul`: `U(a₁,Λ₁)U(a₂,Λ₂) = U(a₁ + Λ₁a₂, Λ₁Λ₂)`, the Poincaré group law, so `U` is a
  representation; `rep_one`: `U(0,1) = id`; `translations`: translations act by commuting
  phases;
* `pointwise_unitary`: `|U(a,Λ)ψ(p)| = |ψ(Λ⁻¹p)|`, so `U` is unitary for any
  Lorentz-invariant measure on momentum space;
* `mass_shell`: Lorentz transformations map the mass shell `⟨p,p⟩ = m²` to itself, so wave
  functions supported on one mass shell stay there: each mass gives a sub-representation
  (`mass_shell_support`).

The construction of the invariant measure on the hyperboloid and the spinning (induced)
representations are not formalized here.
-/

open Matrix Complex

namespace FormalPhys.Poincare

open FormalPhys.Lorentz4

/-- The Minkowski pairing. -/
def pair (p a : Fin 4 → ℝ) : ℝ := p ⬝ᵥ (η4 *ᵥ a)

/-- The Lorentz inverse `ηΛᵀη`. -/
def linv (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := η4 * Λᵀ * η4

/-- The momentum-space representation. -/
noncomputable def U (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℝ) → ℂ)
    (p : Fin 4 → ℝ) : ℂ :=
  exp (I * pair p a) * ψ (linv Λ *ᵥ p)

theorem linv_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) : linv (A * B) = linv B * linv A := by
  simp only [linv, transpose_mul]
  rw [show η4 * Bᵀ * η4 * (η4 * Aᵀ * η4) = η4 * Bᵀ * (η4 * η4) * Aᵀ * η4 by
    simp only [Matrix.mul_assoc], η4_sq]
  simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem linv_one : linv 1 = 1 := by simp [linv, η4_sq]

/-- Moving a Lorentz matrix across the pairing: `⟨p, Λa⟩ = ⟨Λ⁻¹p, a⟩`. -/
theorem pair_move (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p a : Fin 4 → ℝ) :
    pair p (Λ *ᵥ a) = pair (linv Λ *ᵥ p) a := by
  simp only [pair, linv]
  conv_rhs => rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  rw [mulVec_mulVec]
  congr 2
  rw [transpose_mul, transpose_mul, transpose_η4, transpose_transpose]
  simp only [Matrix.mul_assoc, η4_sq, Matrix.mul_one]

/-- **The Poincaré group law:** `U(a₁,Λ₁) U(a₂,Λ₂) = U(a₁ + Λ₁a₂, Λ₁Λ₂)`. -/
theorem rep_mul (a₁ a₂ : Fin 4 → ℝ) (Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℝ) → ℂ) :
    U a₁ Λ₁ (U a₂ Λ₂ ψ) = U (a₁ + Λ₁ *ᵥ a₂) (Λ₁ * Λ₂) ψ := by
  funext p
  simp only [U, linv_mul, ← mulVec_mulVec]
  have hp : pair p (a₁ + Λ₁ *ᵥ a₂) = pair p a₁ + pair (linv Λ₁ *ᵥ p) a₂ := by
    rw [← pair_move]; simp only [pair, mulVec_add, dotProduct_add]
  rw [hp]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

theorem rep_one (ψ : (Fin 4 → ℝ) → ℂ) : U 0 1 ψ = ψ := by
  funext p; simp [U, pair, linv_one]

/-- Translations act by commuting phases. -/
theorem translations (a b : Fin 4 → ℝ) (ψ : (Fin 4 → ℝ) → ℂ) :
    U a 1 (U b 1 ψ) = U (a + b) 1 ψ ∧ U a 1 (U b 1 ψ) = U b 1 (U a 1 ψ) := by
  have h1 := rep_mul a b 1 1 ψ
  have h2 := rep_mul b a 1 1 ψ
  simp only [one_mulVec, Matrix.mul_one] at h1 h2
  exact ⟨h1, by rw [h1, h2, add_comm]⟩

/-- **Unitarity, pointwise:** `|U(a,Λ)ψ(p)| = |ψ(Λ⁻¹p)|`. -/
theorem pointwise_unitary (a : Fin 4 → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℝ) → ℂ)
    (p : Fin 4 → ℝ) : abs (U a Λ ψ p) = abs (ψ (linv Λ *ᵥ p)) := by
  simp only [U]
  rw [show I * (pair p a : ℂ) = ((pair p a : ℝ) : ℂ) * I by ring, _root_.map_mul,
    abs_exp_ofReal_mul_I, one_mul]

/-- **Lorentz transformations preserve every mass shell.** -/
theorem mass_shell {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) (p : Fin 4 → ℝ) :
    pair (linv Λ *ᵥ p) (linv Λ *ᵥ p) = pair p p :=
  invariant_preserved (isLorentz_inv h) p

/-- Wave functions supported on the mass shell `⟨p,p⟩ = m²` stay on it. -/
theorem mass_shell_support {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) (a : Fin 4 → ℝ)
    (m : ℝ) (ψ : (Fin 4 → ℝ) → ℂ) (hψ : ∀ p, pair p p ≠ m ^ 2 → ψ p = 0) :
    ∀ p, pair p p ≠ m ^ 2 → U a Λ ψ p = 0 := by
  intro p hp
  simp only [U]
  rw [hψ _ (by rw [mass_shell h]; exact hp), mul_zero]

end FormalPhys.Poincare
