import Mathlib

/-!
# Gauge theory: Maxwell's field strength, gauge invariance and the Bianchi identity

Coordinate-free, in **any** real normed space `E` (spacetime of any dimension). A gauge
potential is a one-form field `A : E → (E →L[ℝ] ℝ)`; with derivative `DA` at `x`, the
field strength is the antisymmetrized derivative `F(v, w) = DA v w − DA w v` (`F = dA`).

* **gauge invariance**: replacing `A` by `A + dχ` for any twice-differentiable scalar `χ`
  leaves `F` unchanged — because second derivatives are symmetric (Schwarz);
* `F` is antisymmetric;
* **Bianchi identity** `dF = 0` (the homogeneous Maxwell equations: Gauss's law for
  magnetism and Faraday's law): the cyclic sum of the derivative of `F` vanishes.
-/

open Filter Topology

namespace FormalPhys.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Field strength from the derivative of the potential. -/
def F (DA : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : ℝ := DA v w - DA w v

theorem F_antisymm (DA : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : F DA v w = -F DA w v := by
  simp [F]

/-- **Gauge invariance**: `A ↦ A + dχ` leaves the field strength unchanged. -/
theorem gauge_invariance {x : E} (A : E → E →L[ℝ] ℝ) (DA : E →L[ℝ] E →L[ℝ] ℝ)
    (χ : E → ℝ) (dχ : E → E →L[ℝ] ℝ) (d2χ : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : HasFDerivAt A DA x) (hχ : ∀ᶠ y in 𝓝 x, HasFDerivAt χ (dχ y) y)
    (hdχ : HasFDerivAt dχ d2χ x) :
    HasFDerivAt (fun y => A y + dχ y) (DA + d2χ) x ∧ ∀ v w, F (DA + d2χ) v w = F DA v w := by
  refine ⟨hA.add hdχ, fun v w => ?_⟩
  have hs := second_derivative_symmetric_of_eventually hχ hdχ v w
  simp only [F, ContinuousLinearMap.add_apply]
  rw [hs]; ring

/-- **Bianchi identity** `∂_λ F_{μν} + ∂_μ F_{νλ} + ∂_ν F_{λμ} = 0`, where the derivative of
`F` in direction `λ` is `D²A λ μ ν − D²A λ ν μ`. -/
theorem bianchi {x : E} (A : E → E →L[ℝ] ℝ) (DA : E → E →L[ℝ] E →L[ℝ] ℝ)
    (D2A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ᶠ y in 𝓝 x, HasFDerivAt A (DA y) y) (hDA : HasFDerivAt DA D2A x) (l m n : E) :
    (D2A l m n - D2A l n m) + (D2A m n l - D2A m l n) + (D2A n l m - D2A n m l) = 0 := by
  have s := second_derivative_symmetric_of_eventually hA hDA
  rw [s l m, s l n, s m n]; ring

/-- The field strength of a pure gauge `A = dχ` vanishes identically. -/
theorem pure_gauge {x : E} (χ : E → ℝ) (dχ : E → E →L[ℝ] ℝ) (d2χ : E →L[ℝ] E →L[ℝ] ℝ)
    (hχ : ∀ᶠ y in 𝓝 x, HasFDerivAt χ (dχ y) y) (hdχ : HasFDerivAt dχ d2χ x) (v w : E) :
    F d2χ v w = 0 := by
  simp [F, second_derivative_symmetric_of_eventually hχ hdχ v w]

end FormalPhys.Gauge
