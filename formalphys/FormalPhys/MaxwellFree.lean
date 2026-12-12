import Mathlib

/-!
# Coordinate-free Maxwell theory: `F = dA` gives `dF = 0` and gauge invariance

On any real normed space `E` (spacetime of any dimension; no coordinates and no metric are
used), let the potential be a 1-form `A : E → E →L[ℝ] ℝ` with derivative `A'` and second
derivative `A''`. The field strength is the 2-form
`F(x)(v, w) = A'(x)(v)(w) − A'(x)(w)(v)` (`F = dA`).

* `F_antisymm`: `F(v, w) = −F(w, v)`;
* `hasFDerivAt_F`: the derivative of `F(·)(v, w)` in direction `u` is
  `A''(u)(v)(w) − A''(u)(w)(v)`;
* `bianchi`: **the homogeneous Maxwell equations `dF = 0`**: the cyclic sum
  `∂_u F(v, w) + ∂_v F(w, u) + ∂_w F(u, v)` vanishes, by symmetry of second derivatives
  (`second_derivative_symmetric`). In 4-D coordinates this is `∇·B = 0` and
  Faraday's law;
* `gauge_invariance`: `A ↦ A + dχ` leaves `F` unchanged for every `C²` gauge function `χ`.
-/

namespace FormalPhys.MaxwellFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The field strength `F = dA`, built from the derivative `A'` of the potential. -/
def F (A' : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) : ℝ := A' x v w - A' x w v

theorem F_antisymm (A' : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) : F A' x v w = -F A' x w v := by
  unfold F; ring

/-- The directional derivative of the field strength. -/
theorem hasFDerivAt_F {A' : E → E →L[ℝ] E →L[ℝ] ℝ} {A'' : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (h : HasFDerivAt A' A'' x) (v w : E) :
    HasFDerivAt (fun y => F A' y v w)
      ((ContinuousLinearMap.apply ℝ ℝ w ∘L ContinuousLinearMap.apply ℝ _ v ∘L A'')
        - (ContinuousLinearMap.apply ℝ ℝ v ∘L ContinuousLinearMap.apply ℝ _ w ∘L A'')) x := by
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ w ∘L ContinuousLinearMap.apply ℝ _ v)).hasFDerivAt.comp x h
  have h2 := ((ContinuousLinearMap.apply ℝ ℝ v ∘L ContinuousLinearMap.apply ℝ _ w)).hasFDerivAt.comp x h
  exact (h1.sub h2).congr_fderiv (by ext; simp)

/-- **The Bianchi identity `dF = 0`.** -/
theorem bianchi {A : E → E →L[ℝ] ℝ} {A' : E → E →L[ℝ] E →L[ℝ] ℝ}
    {A'' : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hA : ∀ y, HasFDerivAt A (A' y) y) (hA' : HasFDerivAt A' A'' x) (u v w : E) :
    (A'' u v w - A'' u w v) + (A'' v w u - A'' v u w) + (A'' w u v - A'' w v u) = 0 := by
  have s : ∀ a b c : E, A'' a b c = A'' b a c := fun a b c => by
    rw [second_derivative_symmetric hA hA' a b]
  rw [s u v w, s v w u, s w u v]; ring

/-- The same identity stated for the derivatives of `F`. -/
theorem bianchi_F {A : E → E →L[ℝ] ℝ} {A' : E → E →L[ℝ] E →L[ℝ] ℝ}
    {A'' : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hA : ∀ y, HasFDerivAt A (A' y) y) (hA' : HasFDerivAt A' A'' x) (u v w : E) :
    fderiv ℝ (fun y => F A' y v w) x u + fderiv ℝ (fun y => F A' y w u) x v
      + fderiv ℝ (fun y => F A' y u v) x w = 0 := by
  rw [(hasFDerivAt_F hA' v w).fderiv, (hasFDerivAt_F hA' w u).fderiv,
    (hasFDerivAt_F hA' u v).fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  have := bianchi hA hA' u v w
  linarith

/-- **Gauge invariance**: `A ↦ A + dχ` does not change `F`. -/
theorem gauge_invariance {χ : E → ℝ} {χ' : E → E →L[ℝ] ℝ} {χ'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h1 : ∀ y, HasFDerivAt χ (χ' y) y) (h2 : ∀ y, HasFDerivAt χ' (χ'' y) y)
    (A' : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) :
    F (fun y => A' y + χ'' y) x v w = F A' x v w := by
  unfold F
  have := second_derivative_symmetric h1 (h2 x) v w
  simp only [ContinuousLinearMap.add_apply]
  linarith

end FormalPhys.MaxwellFree
