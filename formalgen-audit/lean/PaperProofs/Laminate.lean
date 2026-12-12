/-
Independent Lean proofs of the laminate results behind the FormalGen
sunflower–bamboo design (arXiv:2611.41809, Fig. 3 and Supplementary Table 2).

Nothing here is imported from FormalGen's generated certificates. The
laws are restated from classical laminate theory (Jones, *Mechanics of
Composite Materials*, 2nd ed., §2.6 and §4.3) and the design values come
from `examples/sunflower_bamboo/point.json`.
-/
import Mathlib

open Real

noncomputable section

namespace PaperProofs

/-! ## Transformed reduced stiffness of a lamina rotated by θ (c = cos θ, s = sin θ) -/

def Qb11 (Q11 Q12 Q22 Q66 c s : ℝ) : ℝ := Q11 * c ^ 4 + 2 * (Q12 + 2 * Q66) * s ^ 2 * c ^ 2 + Q22 * s ^ 4
def Qb12 (Q11 Q12 Q22 Q66 c s : ℝ) : ℝ := (Q11 + Q22 - 4 * Q66) * s ^ 2 * c ^ 2 + Q12 * (s ^ 4 + c ^ 4)
def Qb22 (Q11 Q12 Q22 Q66 c s : ℝ) : ℝ := Q11 * s ^ 4 + 2 * (Q12 + 2 * Q66) * s ^ 2 * c ^ 2 + Q22 * c ^ 4

/-- The "53°" fiber angle of the paper is θ = arctan(4/3): cos θ = 3/5. -/
theorem cos_arctan_four_thirds : cos (arctan (4 / 3)) = 3 / 5 := by
  rw [cos_arctan, show (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

theorem sin_arctan_four_thirds : sin (arctan (4 / 3)) = 4 / 5 := by
  rw [sin_arctan, show (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- With θ = arctan(4/3) the rotation formulas give the coefficients FormalGen uses
(`Qb11_D`, `Qb12_D`, `Qb22_D` in `reference.json`). -/
theorem Qb_at_53 (Q11 Q12 Q22 Q66 : ℝ) :
    Qb11 Q11 Q12 Q22 Q66 (cos (arctan (4 / 3))) (sin (arctan (4 / 3)))
        = (81 * Q11 + 288 * (Q12 + 2 * Q66) + 256 * Q22) / 625 ∧
    Qb12 Q11 Q12 Q22 Q66 (cos (arctan (4 / 3))) (sin (arctan (4 / 3)))
        = (144 * (Q11 + Q22 - 4 * Q66) + 337 * Q12) / 625 ∧
    Qb22 Q11 Q12 Q22 Q66 (cos (arctan (4 / 3))) (sin (arctan (4 / 3)))
        = (256 * Q11 + 288 * (Q12 + 2 * Q66) + 81 * Q22) / 625 := by
  rw [cos_arctan_four_thirds, sin_arctan_four_thirds]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Qb11, Qb12, Qb22] <;> ring

/-- At θ = 0 the lamina is unrotated (`Qb11_A = Q11`, ...). -/
theorem Qb_at_0 (Q11 Q12 Q22 Q66 : ℝ) :
    Qb11 Q11 Q12 Q22 Q66 (cos 0) (sin 0) = Q11 ∧
    Qb12 Q11 Q12 Q22 Q66 (cos 0) (sin 0) = Q12 ∧
    Qb22 Q11 Q12 Q22 Q66 (cos 0) (sin 0) = Q22 := by
  simp [Qb11, Qb12, Qb22]

/-! ## Axial modulus of the bonded wall with zero hoop resultant -/

/-- In-plane laminate law N = A ε with no hoop resultant (N₂ = 0): the hoop strain
relaxes to ε₂ = −(A₁₂/A₂₂) ε₁ and the axial resultant is (A₁₁ − A₁₂²/A₂₂) ε₁. -/
theorem zero_hoop_resultant (A11 A12 A22 e1 e2 : ℝ) (hA : A22 ≠ 0)
    (hN2 : A12 * e1 + A22 * e2 = 0) :
    e2 = -(A12 / A22) * e1 ∧ A11 * e1 + A12 * e2 = (A11 - A12 ^ 2 / A22) * e1 := by
  have he2 : e2 = -(A12 / A22) * e1 := by
    field_simp; linarith
  refine ⟨he2, ?_⟩
  rw [he2]; field_simp; ring

/-- Rule of mixtures for the bonded wall: A = (1 − V) M + V Q̄, with the isotropic
matrix M₁₁ = M₂₂ = E/(1 − ν²), M₁₂ = ν E/(1 − ν²). When the lamina has matched
Poisson coupling Q̄₁₂ = ν Q̄₂₂, the effective modulus A₁₁ − A₁₂²/A₂₂ is affine in V and
equals FormalGen's `E_o = E_m + V_o (Q̄₁₁ − ν² Q̄₂₂ − E_m)`. -/
theorem wall_modulus_matched (Em nu V q11 q12 q22 : ℝ)
    (hnu : 1 - nu ^ 2 ≠ 0) (hmatch : q12 = nu * q22)
    (hA22 : (1 - V) * (Em / (1 - nu ^ 2)) + V * q22 ≠ 0) :
    let A11 := (1 - V) * (Em / (1 - nu ^ 2)) + V * q11
    let A12 := (1 - V) * (nu * Em / (1 - nu ^ 2)) + V * q12
    let A22 := (1 - V) * (Em / (1 - nu ^ 2)) + V * q22
    A11 - A12 ^ 2 / A22 = Em + V * (q11 - nu ^ 2 * q22 - Em) := by
  intro A11 A12 A22
  have h12 : A12 = nu * A22 := by
    simp only [A12, A22, hmatch]; field_simp; ring
  have hsq : A12 ^ 2 / A22 = nu ^ 2 * A22 := by
    rw [h12]; field_simp; ring
  rw [hsq]
  simp only [A11, A22]
  field_simp
  ring

/-! ## The design point of `point.json` -/

/-- Unidirectional flax/epoxy lamina, E₁ = 20 GPa, E₂ = 4 GPa, ν₁₂ = 0.3. -/
def E1 : ℝ := 20000000000
def E2 : ℝ := 4000000000
def nu12 : ℝ := 3 / 10
def Q11 : ℝ := E1 / (1 - nu12 ^ 2 * E2 / E1)
def Q12 : ℝ := nu12 * E2 / (1 - nu12 ^ 2 * E2 / E1)
def Q22 : ℝ := E2 / (1 - nu12 ^ 2 * E2 / E1)
/-- `G12 = 2887.879... MPa` in `point.json` is exactly this rational. -/
def Q66 : ℝ := 55300000000000 / 19149
def Em : ℝ := 1500000000
def num : ℝ := 3 / 10
def Vo : ℝ := 1 / 2
def ri : ℝ := 2 / 100
def rw : ℝ := 3 / 100
def ro : ℝ := 4 / 100

theorem Q_values : Q11 = 10000000000000 / 491 ∧ Q12 = 600000000000 / 491 ∧
    Q22 = 2000000000000 / 491 := by
  simp only [Q11, Q12, Q22, E1, E2, nu12]; norm_num

/-- `G12` is not a free material constant: it is the value that makes the matched
coupling hold at 53°. The paper's "matched coupling holds only at the two fiber
states" is this equation. -/
theorem Q66_forces_matched_coupling (G : ℝ) :
    Qb12 Q11 Q12 Q22 G (3 / 5) (4 / 5) = num * Qb22 Q11 Q12 Q22 G (3 / 5) (4 / 5) ↔
      G = Q66 := by
  obtain ⟨h1, h2, h3⟩ := Q_values
  simp only [Qb12, Qb22, h1, h2, h3, num, Q66]
  constructor <;> intro h <;> linarith

theorem matched_coupling_both_states :
    Qb12 Q11 Q12 Q22 Q66 (3 / 5) (4 / 5) = num * Qb22 Q11 Q12 Q22 Q66 (3 / 5) (4 / 5) ∧
    Qb12 Q11 Q12 Q22 Q66 1 0 = num * Qb22 Q11 Q12 Q22 Q66 1 0 := by
  obtain ⟨h1, h2, h3⟩ := Q_values
  simp only [Qb12, Qb22, h1, h2, h3, num, Q66]; norm_num

/-- Wall moduli of the two states. The paper states 10.75 GPa at 0°. -/
def EoD : ℝ := Em + Vo * (Qb11 Q11 Q12 Q22 Q66 (3 / 5) (4 / 5) - num ^ 2 * Qb22 Q11 Q12 Q22 Q66 (3 / 5) (4 / 5) - Em)
def EoA : ℝ := Em + Vo * (Qb11 Q11 Q12 Q22 Q66 1 0 - num ^ 2 * Qb22 Q11 Q12 Q22 Q66 1 0 - Em)

theorem Eo_values : EoD = 1950250000000 / 491 ∧ EoA = 10750000000 := by
  obtain ⟨h1, h2, h3⟩ := Q_values
  simp only [EoD, EoA, Qb11, Qb22, h1, h2, h3, num, Q66, Em, Vo]; norm_num

end PaperProofs

end
