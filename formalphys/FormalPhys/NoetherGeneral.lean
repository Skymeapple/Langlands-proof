import Mathlib

/-!
# Noether's theorem for every one-parameter symmetry group

Configuration space: **any** real normed space `E` (finitely or infinitely many degrees of
freedom). A Lagrangian `L : E × E → ℝ` (position, velocity) and a one-parameter group of
transformations `g_ε` with generator `A` (a continuous linear map, acting on positions and
velocities alike — translations, rotations, boosts, internal symmetries).

* If `L(g_ε q, g_ε v) = L(q, v)` for all `ε`, then the infinitesimal invariance
  `DL(Aq, Av) = 0` holds;
* along any solution of the Euler–Lagrange equations (`ṗ = ∂L/∂q`, `p = ∂L/∂v`) the
  **Noether charge** `Q = p(Aq)` is conserved.

`NoetherRotation` is the special case of planar rotations; `Lagrangian.noether_energy` is the
time-translation case.
-/

open ContinuousLinearMap

noncomputable section

namespace FormalPhys.NoetherGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite invariance ⇒ infinitesimal invariance. -/
theorem infinitesimal_invariance (L : E × E → ℝ) (DL : E × E →L[ℝ] ℝ) (q v : E)
    (hL : HasFDerivAt L DL (q, v)) (g : ℝ → E →L[ℝ] E) (A : E →L[ℝ] E)
    (hg0 : g 0 = ContinuousLinearMap.id ℝ E) (hg : HasDerivAt g A 0)
    (hinv : ∀ ε, L (g ε q, g ε v) = L (q, v)) :
    DL (A q, A v) = 0 := by
  have hc : HasDerivAt (fun ε => (g ε q, g ε v)) (A q, A v) 0 :=
    (hg.clm_apply (hasDerivAt_const 0 q)).prod (hg.clm_apply (hasDerivAt_const 0 v)) |>.congr_deriv
      (by simp)
  have h0 : (fun ε => (g ε q, g ε v)) 0 = (q, v) := by simp [hg0]
  have h1 : HasDerivAt (fun ε => L (g ε q, g ε v)) (DL (A q, A v)) 0 := by
    rw [← h0] at hL; exact hL.comp_hasDerivAt 0 hc
  have h2 : HasDerivAt (fun ε => L (g ε q, g ε v)) 0 0 := by
    simp_rw [hinv]; exact hasDerivAt_const _ _
  exact h1.unique h2

/-- **Noether's theorem**: the charge `Q(t) = p(t)(A q(t))` is conserved along solutions of
the Euler–Lagrange equations whenever `A` generates a symmetry. -/
theorem noether (DL : E × E →L[ℝ] ℝ) (A : E →L[ℝ] E)
    (q v : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (t : ℝ)
    (hsym : DL (A (q t), A (v t)) = 0)
    (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt p (DL.comp (ContinuousLinearMap.inl ℝ E E)) t)
    (hp : p t = DL.comp (ContinuousLinearMap.inr ℝ E E)) :
    HasDerivAt (fun t => p t (A (q t))) 0 t := by
  have hAq : HasDerivAt (fun t => A (q t)) (A (v t)) t := A.hasFDerivAt.comp_hasDerivAt t hq
  have := hEL.clm_apply hAq
  convert this using 1
  rw [hp]
  simp only [comp_apply, inl_apply, inr_apply]
  rw [← hsym, ← map_add]
  simp

end FormalPhys.NoetherGeneral
