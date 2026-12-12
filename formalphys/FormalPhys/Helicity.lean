import FormalPhys.LittleGroup

/-!
# The massless little group `E(2)` and Wigner's helicity representations

For the light-like momentum `k = (1, 0, 0, 1)` the little group contains the rotations
`R(θ)` about the `z`-axis and Wigner's null rotations `S(α, β)` (`LittleGroup.lean`).
Writing `E(θ, α, β) = S(α, β) R(θ)`:

* `rotZ_add`: `R(θ₁) R(θ₂) = R(θ₁ + θ₂)`;
* `E_mul`: **the group law of `E(2)`**, the Euclidean group of the plane:
  `E(θ₁, a₁) E(θ₂, a₂) = E(θ₁ + θ₂, a₁ + R(θ₁) a₂)`;
* `E_lorentz`, `E_fixes`: every `E(θ, α, β)` is a Lorentz transformation fixing `k`;
* `E_inj`: the parameters are determined by the matrix (`α`, `β`, `cos θ`, `sin θ`);
* `helicity`, `helicity_well_defined`, `helicity_mul`, `helicity_null`: for each integer
  helicity `h`, `E(θ, α, β) ↦ e^{ihθ}` is a well-defined one-dimensional unitary
  representation of `E(2)` on which the null rotations act trivially: Wigner's finite
  "helicity" representations of the massless little group (half-integer `h` need the
  double cover `SL(2, ℂ)`).
-/

noncomputable section

open Matrix Real

namespace FormalPhys.Helicity

open FormalPhys.Lorentz4 FormalPhys.LittleGroup

theorem rotZ_add (a b : ℝ) : rotZ a * rotZ b = rotZ (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_four, cos_add, sin_add, Matrix.vecHead,
      Matrix.vecTail] <;> ring

/-- An element of the massless little group. -/
def E (θ α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := S α β * rotZ θ

/-- **The group law of `E(2)`.** -/
theorem E_mul (θ₁ α₁ β₁ θ₂ α₂ β₂ : ℝ) :
    E θ₁ α₁ β₁ * E θ₂ α₂ β₂ =
      E (θ₁ + θ₂) (α₁ + (α₂ * cos θ₁ - β₂ * sin θ₁)) (β₁ + (α₂ * sin θ₁ + β₂ * cos θ₁)) := by
  unfold E
  calc S α₁ β₁ * rotZ θ₁ * (S α₂ β₂ * rotZ θ₂)
      = S α₁ β₁ * (rotZ θ₁ * S α₂ β₂) * rotZ θ₂ := by simp only [Matrix.mul_assoc]
    _ = S α₁ β₁ * (S (α₂ * cos θ₁ - β₂ * sin θ₁) (α₂ * sin θ₁ + β₂ * cos θ₁) * rotZ θ₁)
          * rotZ θ₂ := by rw [rotZ_intertwine]
    _ = (S α₁ β₁ * S (α₂ * cos θ₁ - β₂ * sin θ₁) (α₂ * sin θ₁ + β₂ * cos θ₁))
          * (rotZ θ₁ * rotZ θ₂) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [null_add, rotZ_add]

theorem E_fixes (θ α β : ℝ) : E θ α β *ᵥ kNull = kNull := by
  rw [E, ← Matrix.mulVec_mulVec, rotZ_fixes, null_fixes]

theorem E_lorentz (θ α β : ℝ) : IsLorentz (E θ α β) := by
  unfold IsLorentz E
  have h1 := null_lorentz α β
  have h2 := rotZ_lorentz θ
  unfold IsLorentz at h1 h2
  rw [Matrix.transpose_mul]
  calc (rotZ θ)ᵀ * (S α β)ᵀ * η4 * (S α β * rotZ θ)
      = (rotZ θ)ᵀ * ((S α β)ᵀ * η4 * S α β) * rotZ θ := by simp only [Matrix.mul_assoc]
    _ = η4 := by rw [h1, h2]

/-- The parameters are determined by the matrix. -/
theorem E_inj {θ α β θ' α' β' : ℝ} (h : E θ α β = E θ' α' β') :
    α = α' ∧ β = β' ∧ cos θ = cos θ' ∧ sin θ = sin θ' := by
  have e : ∀ i j, E θ α β i j = E θ' α' β' i j := fun i j => by rw [h]
  have h10 := e 1 0
  have h20 := e 2 0
  have h11 := e 1 1
  have h21 := e 2 1
  simp [E, S, rotZ, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
    at h10 h20 h11 h21
  exact ⟨h10, h20, h11, h21⟩

/-- The helicity-`h` character. -/
def helicity (h : ℤ) (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I) ^ h

lemma exp_eq (θ : ℝ) : Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Well defined on the group**: equal matrices give equal phases. -/
theorem helicity_well_defined (h : ℤ) {θ α β θ' α' β' : ℝ} (hE : E θ α β = E θ' α' β') :
    helicity h θ = helicity h θ' := by
  obtain ⟨-, -, hc, hs⟩ := E_inj hE
  unfold helicity
  rw [exp_eq, exp_eq, hc, hs]

/-- **A representation**: the phase of a product is the product of the phases. -/
theorem helicity_mul (h : ℤ) (θ₁ θ₂ : ℝ) :
    helicity h (θ₁ + θ₂) = helicity h θ₁ * helicity h θ₂ := by
  unfold helicity
  rw [← mul_zpow, ← Complex.exp_add]
  push_cast; ring_nf

/-- Null rotations act trivially (`θ = 0`). -/
theorem helicity_null (h : ℤ) : helicity h 0 = 1 := by simp [helicity]

/-- The representation is unitary: `|e^{ihθ}| = 1`. -/
theorem helicity_unitary (h : ℤ) (θ : ℝ) : Complex.abs (helicity h θ) = 1 := by
  unfold helicity
  rw [map_zpow₀, Complex.abs_exp_ofReal_mul_I, _root_.one_zpow]

end FormalPhys.Helicity
