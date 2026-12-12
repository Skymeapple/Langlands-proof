import Mathlib

/-!
# The inhomogeneous Maxwell equations force charge conservation

Let `E` be any real normed space (spacetime) with a frame `e : Fin n → E`, and let the field
strength have components `F^{μν} : E → ℝ`, antisymmetric in `μ, ν` and `C²`. Writing
`∂_μ` for the derivative along `e μ`, the inhomogeneous Maxwell equations *define* the current
`J^ν = ∂_μ F^{μν}` (`current`). Then:

* `fderiv_antisymm`, `fderiv2_antisymm`: first and second derivatives inherit antisymmetry;
* `div_current`: the divergence of `J` is `Σ_{μν} ∂_ν ∂_μ F^{μν}`;
* `charge_conservation`: **`∂_ν J^ν = 0`**: symmetric second derivatives contracted with an
  antisymmetric tensor vanish. So Maxwell's equations are consistent only with a conserved
  current, independently of the metric (which only raises indices) and of coordinates
  beyond the frame.
-/

namespace FormalPhys.ChargeConservation

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The current `J^ν = Σ_μ ∂_μ F^{μν}`. -/
def current (e : Fin n → E) (D1 : Fin n → Fin n → E → E →L[ℝ] ℝ) (ν : Fin n) (x : E) : ℝ :=
  ∑ μ, D1 μ ν x (e μ)

variable {Fc : Fin n → Fin n → E → ℝ} {D1 : Fin n → Fin n → E → E →L[ℝ] ℝ}
  {D2 : Fin n → Fin n → E → E →L[ℝ] E →L[ℝ] ℝ}

theorem fderiv_antisymm (hF : ∀ μ ν, Fc μ ν = fun x => -Fc ν μ x)
    (h1 : ∀ μ ν y, HasFDerivAt (Fc μ ν) (D1 μ ν y) y) (μ ν : Fin n) (y : E) :
    D1 μ ν y = -D1 ν μ y := by
  have h := (h1 ν μ y).neg
  rw [← hF μ ν] at h
  exact (h1 μ ν y).unique h

theorem fderiv2_antisymm (hF : ∀ μ ν, Fc μ ν = fun x => -Fc ν μ x)
    (h1 : ∀ μ ν y, HasFDerivAt (Fc μ ν) (D1 μ ν y) y)
    (h2 : ∀ μ ν y, HasFDerivAt (D1 μ ν) (D2 μ ν y) y) (μ ν : Fin n) (y : E) :
    D2 μ ν y = -D2 ν μ y := by
  have h := (h2 ν μ y).neg
  have e : D1 μ ν = fun x => -D1 ν μ x := funext fun x => fderiv_antisymm hF h1 μ ν x
  rw [← e] at h
  exact (h2 μ ν y).unique h

/-- The divergence of the current. -/
theorem div_current (e : Fin n → E) (h2 : ∀ μ ν y, HasFDerivAt (D1 μ ν) (D2 μ ν y) y)
    (ν : Fin n) (x : E) :
    HasFDerivAt (current e D1 ν) (∑ μ, (ContinuousLinearMap.apply ℝ ℝ (e μ)).comp (D2 μ ν x)) x := by
  unfold current
  exact HasFDerivAt.sum fun μ _ =>
    (ContinuousLinearMap.apply ℝ ℝ (e μ)).hasFDerivAt.comp x (h2 μ ν x)

/-- **Charge conservation** `∂_ν J^ν = 0`. -/
theorem charge_conservation (e : Fin n → E) (hF : ∀ μ ν, Fc μ ν = fun x => -Fc ν μ x)
    (h1 : ∀ μ ν y, HasFDerivAt (Fc μ ν) (D1 μ ν y) y)
    (h2 : ∀ μ ν y, HasFDerivAt (D1 μ ν) (D2 μ ν y) y) (x : E) :
    ∑ ν, fderiv ℝ (current e D1 ν) x (e ν) = 0 := by
  simp_rw [(div_current e h2 _ x).fderiv, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  -- `S = Σ_{ν μ} D2_{μν}(e_ν)(e_μ)`
  set S := ∑ ν, ∑ μ, D2 μ ν x (e ν) (e μ) with hS
  have hsym : ∀ μ ν, D2 μ ν x (e ν) (e μ) = D2 μ ν x (e μ) (e ν) := fun μ ν => by
    rw [second_derivative_symmetric (h1 μ ν) (h2 μ ν x)]
  have hanti : ∀ μ ν, D2 μ ν x (e μ) (e ν) = -D2 ν μ x (e μ) (e ν) := fun μ ν => by
    rw [fderiv2_antisymm hF h1 h2 μ ν x]; rfl
  have : S = -S := by
    calc S = ∑ ν, ∑ μ, D2 μ ν x (e μ) (e ν) := by
            rw [hS]; exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => hsym μ ν
      _ = ∑ ν, ∑ μ, -D2 ν μ x (e μ) (e ν) :=
            Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => hanti μ ν
      _ = -∑ μ, ∑ ν, D2 ν μ x (e μ) (e ν) := by
            rw [Finset.sum_comm]; simp [Finset.sum_neg_distrib]
      _ = -S := by rw [hS]
  linarith

end FormalPhys.ChargeConservation
