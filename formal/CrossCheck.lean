import Challenge
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-!
# Cross-check against Mathlib's own definition of the points of an elliptic curve

`Challenge.pointCount` counts solutions of an equation by hand.  Mathlib has an independent
definition: `WeierstrassCurve.Affine.Point`, the nonsingular points of a Weierstrass curve
together with the point at infinity.  For every prime `p ≠ 11` the two counts agree.
-/

namespace Modularity11a

open WeierstrassCurve

/-- The curve 11a3 as a Mathlib Weierstrass curve over `ZMod p`:
`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` with `(a₁, a₂, a₃, a₄, a₆) = (0, −1, 1, 0, 0)`. -/
def curve (p : ℕ) : WeierstrassCurve (ZMod p) := ⟨0, -1, 1, 0, 0⟩

theorem curve_Δ (p : ℕ) : (curve p).Δ = -11 := by
  simp [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem curve_Δ_ne_zero {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) : (curve p).Δ ≠ 0 := by
  rw [curve_Δ, neg_ne_zero]
  intro h
  have h' : ((11 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h')

theorem curve_equation (p : ℕ) (x y : ZMod p) :
    (curve p).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [Affine.equation_iff]
  simp [curve]
  constructor <;> intro h <;> linear_combination h

/-- Mathlib's points are the solutions of the equation plus one point at infinity. -/
noncomputable def pointEquiv {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) :
    (curve p).toAffine.Point ≃
      Option {P : ZMod p × ZMod p // P.2 ^ 2 + P.2 = P.1 ^ 3 - P.1 ^ 2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (curve_equation p x y).mp h.1⟩
  invFun
    | none => .zero
    | some P => .some P.1.1 P.1.2
        ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne_zero hp h11)).mp
          ((curve_equation p _ _).mpr P.2))
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- **Cross-check.** For a prime `p ≠ 11`, `pointCount p` is the number of points of the
elliptic curve over `𝔽_p` in Mathlib's sense. -/
theorem pointCount_eq_card_point {p : ℕ} (hp : p.Prime) (h11 : p ≠ 11) :
    pointCount p = Nat.card (curve p).toAffine.Point := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_congr (pointEquiv hp h11), pointCount]
  have : Finite {P : ZMod p × ZMod p // P.2 ^ 2 + P.2 = P.1 ^ 3 - P.1 ^ 2} := inferInstance
  rw [Finite.card_option]

end Modularity11a
