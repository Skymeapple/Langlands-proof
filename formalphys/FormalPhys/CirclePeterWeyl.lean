import Mathlib

/-!
# Peter–Weyl for the circle group `U(1)`

The Weyl/Peter–Weyl theory of a compact group says that matrix coefficients of irreducible
unitary representations form an orthonormal basis of `L²(G)` and characters of class
functions. For the abelian compact group `U(1) = ℝ/Tℤ` every irreducible representation is a
character `χ_n(x) = e^{2πinx/T}`, and Mathlib's Fourier theory gives the full theorem:

* `char_mul`, `char_zero`: `χ_n` is a group homomorphism (`χ_n(x + y) = χ_n(x) χ_n(y)`);
* `char_tensor`: `χ_m χ_n = χ_{m+n}` (fusion rules);
* `char_dual`: `χ_{−n} = χ̄_n` (the dual representation);
* `char_unitary`: `|χ_n(x)| = 1`;
* `schur_orthonormal`: **Schur orthogonality**: the `χ_n` are orthonormal in `L²(U(1))` for
  Haar measure;
* `peter_weyl`: **completeness**: they form a Hilbert basis of `L²(U(1))`;
* `plancherel`: `Σ |f̂(n)|² = ∫ |f|²`.
-/

open MeasureTheory

namespace FormalPhys.CirclePeterWeyl

variable {T : ℝ}

theorem char_mul (n : ℤ) (x y : AddCircle T) : fourier n (x + y) = fourier n x * fourier n y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  rfl

theorem char_zero (n : ℤ) : fourier n (0 : AddCircle T) = 1 := fourier_eval_zero n

theorem char_tensor (m n : ℤ) (x : AddCircle T) :
    fourier (m + n) x = fourier m x * fourier n x := fourier_add

theorem char_dual (n : ℤ) (x : AddCircle T) :
    fourier (-n) x = (starRingEnd ℂ) (fourier n x) := fourier_neg

theorem char_unitary (n : ℤ) (x : AddCircle T) : Complex.abs (fourier n x) = 1 := by
  rw [fourier_apply]; exact Circle.abs_coe _

variable [hT : Fact (0 < T)]

/-- **Schur orthogonality for `U(1)`.** -/
theorem schur_orthonormal : Orthonormal ℂ (@fourierLp T hT 2 _) := orthonormal_fourier

/-- **Peter–Weyl for `U(1)`**: the characters are a Hilbert basis of `L²`. -/
theorem peter_weyl : ⇑(@fourierBasis T hT) = @fourierLp T hT 2 _ := coe_fourierBasis

/-- Every `L²` function is the `L²` sum of its character expansion. -/
theorem expansion (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :
    HasSum (fun i => fourierCoeff f i • fourierLp 2 i) f := hasSum_fourier_series_L2 f

/-- **Plancherel.** -/
theorem plancherel (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :
    ∑' i : ℤ, ‖fourierCoeff f i‖ ^ 2 = ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

end FormalPhys.CirclePeterWeyl
