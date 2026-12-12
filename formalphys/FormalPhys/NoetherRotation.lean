import Mathlib

/-!
# Noether's theorem for rotational symmetry

State `z = (x, y, vx, vy) : Fin 4 → ℝ`. Rotation by angle `ε` acts on positions and
velocities together. If a differentiable Lagrangian `L` is invariant under all rotations,
then (with momenta `pₓ = ∂L/∂vx`, `p_y = ∂L/∂vy` obeying the Euler–Lagrange equations)
the angular momentum `J = x p_y − y pₓ` is conserved.

The infinitesimal invariance `DL(w) = 0` (with `w` the rotation generator) is **derived**
from invariance under finite rotations by differentiating at `ε = 0`.
-/

open Real

noncomputable section

namespace FormalPhys.NoetherRotation

/-- Rotation by `ε` of position and velocity. -/
def rot (ε : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 * cos ε - z 1 * sin ε, z 0 * sin ε + z 1 * cos ε,
    z 2 * cos ε - z 3 * sin ε, z 2 * sin ε + z 3 * cos ε]

/-- Infinitesimal generator of rotations. -/
def gen (z : Fin 4 → ℝ) : Fin 4 → ℝ := ![-z 1, z 0, -z 3, z 2]

theorem rot_deriv (z : Fin 4 → ℝ) : HasDerivAt (fun ε => rot ε z) (gen z) 0 := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun ε => z 0 * cos ε - z 1 * sin ε) (-z 1) 0
    simpa using ((hasDerivAt_cos 0).const_mul (z 0)).sub ((hasDerivAt_sin 0).const_mul (z 1))
  · show HasDerivAt (fun ε => z 0 * sin ε + z 1 * cos ε) (z 0) 0
    simpa using ((hasDerivAt_sin 0).const_mul (z 0)).add ((hasDerivAt_cos 0).const_mul (z 1))
  · show HasDerivAt (fun ε => z 2 * cos ε - z 3 * sin ε) (-z 3) 0
    simpa using ((hasDerivAt_cos 0).const_mul (z 2)).sub ((hasDerivAt_sin 0).const_mul (z 3))
  · show HasDerivAt (fun ε => z 2 * sin ε + z 3 * cos ε) (z 2) 0
    simpa using ((hasDerivAt_sin 0).const_mul (z 2)).add ((hasDerivAt_cos 0).const_mul (z 3))

theorem rot_zero (z : Fin 4 → ℝ) : rot 0 z = z := by
  funext i; fin_cases i <;> simp [rot]

/-- Finite rotational invariance implies infinitesimal invariance `DL(gen z) = 0`. -/
theorem infinitesimal_invariance (L : (Fin 4 → ℝ) → ℝ) (DL : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (z : Fin 4 → ℝ) (hL : HasFDerivAt L DL z) (hinv : ∀ ε, L (rot ε z) = L z) :
    DL (gen z) = 0 := by
  have h1 : HasDerivAt (fun ε => L (rot ε z)) (DL (gen z)) 0 := by
    have := hL
    rw [← rot_zero z] at this
    exact this.comp_hasDerivAt 0 (rot_deriv z)
  have h2 : HasDerivAt (fun ε => L (rot ε z)) 0 0 := by
    simp_rw [hinv]; exact hasDerivAt_const _ _
  exact h1.unique h2

/-- Coordinate basis vector. -/
def e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

/-- **Noether**: along a trajectory obeying Euler–Lagrange, with `DL(eₓ) = ṗₓ`,
`DL(e_y) = ṗ_y`, `DL(e_vx) = pₓ`, `DL(e_vy) = p_y`, the angular momentum
`J = x p_y − y pₓ` has zero time derivative. -/
theorem angular_momentum_conserved (L : (Fin 4 → ℝ) → ℝ) (DL : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (x y vx vy px py : ℝ → ℝ) (t : ℝ)
    (z : Fin 4 → ℝ) (hz : z = ![x t, y t, vx t, vy t])
    (hL : HasFDerivAt L DL z) (hinv : ∀ ε, L (rot ε z) = L z)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hpx : HasDerivAt px (DL (e 0)) t) (hpy : HasDerivAt py (DL (e 1)) t)
    (mx : px t = DL (e 2)) (my : py t = DL (e 3)) :
    HasDerivAt (fun t => x t * py t - y t * px t) 0 t := by
  have hgen := infinitesimal_invariance L DL z hL hinv
  have hdecomp : gen z = (-(y t)) • e 0 + (x t) • e 1 + (-(vy t)) • e 2 + (vx t) • e 3 := by
    subst hz; funext i; fin_cases i <;> simp [gen, e]
  rw [hdecomp] at hgen
  simp only [map_add, map_smul, smul_eq_mul] at hgen
  have := (hx.mul hpy).sub (hy.mul hpx)
  convert this using 1
  rw [← mx, ← my] at hgen
  linarith

end FormalPhys.NoetherRotation
