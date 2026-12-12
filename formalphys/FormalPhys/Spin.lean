import Mathlib

/-!
# Representation theory of rotations: spin 1/2 and spin 1

Angular-momentum matrices (ħ = 1) for the two smallest irreducible representations of
`su(2)`:

* spin `1/2`: `J = σ/2` (2 × 2);
* spin `1`: the standard 3 × 3 matrices.

Both satisfy the **Lie algebra** `[J_x, J_y] = i J_z` (and cyclic), and the **Casimir**
`J² = J_x² + J_y² + J_z²` equals `j(j+1)` times the identity: `3/4` and `2`. These are the
representations that build the Standard Model's `SU(2)` doublets and the photon's helicity
states; the Casimir values are the measured `j(j+1)`.
-/

open Matrix Complex

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace FormalPhys.Spin

/-- Spin-1/2. -/
def Sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1/2, 0]
def Sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I/2; I/2, 0]
def Sz : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 0; 0, -1/2]

/-- Spin-1, with `s = 1/√2`. -/
def s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem s_sq : s * s = 1/2 := by
  simp only [s, ← ofReal_mul]
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

theorem s_sq2 : s ^ 2 = 1/2 := by rw [sq, s_sq]

def Jx : Matrix (Fin 3) (Fin 3) ℂ := !![0, s, 0; s, 0, s; 0, s, 0]
def Jy : Matrix (Fin 3) (Fin 3) ℂ := !![0, -I * s, 0; I * s, 0, -I * s; 0, I * s, 0]
def Jz : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]

set_option hygiene false in
/-- Entrywise check of a matrix identity with entries in `ℚ(i, 1/√2)`. -/
macro "spin_tac" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [Sx, Sy, Sz, Jx, Jy, Jz, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.one_apply, Matrix.vecHead, Matrix.vecTail] <;>
  (try ring_nf) <;> (try simp only [I_sq, s_sq, s_sq2]) <;> (try ring_nf)))

theorem half_xy : Sx * Sy - Sy * Sx = I • Sz := by
  spin_tac
theorem half_yz : Sy * Sz - Sz * Sy = I • Sx := by
  spin_tac
theorem half_zx : Sz * Sx - Sx * Sz = I • Sy := by
  spin_tac

/-- Casimir `J² = (1/2)(1/2 + 1) = 3/4`. -/
theorem half_casimir : Sx * Sx + Sy * Sy + Sz * Sz = (3/4 : ℂ) • 1 := by
  spin_tac

theorem one_xy : Jx * Jy - Jy * Jx = I • Jz := by
  spin_tac
theorem one_yz : Jy * Jz - Jz * Jy = I • Jx := by
  spin_tac
theorem one_zx : Jz * Jx - Jx * Jz = I • Jy := by
  spin_tac

set_option maxHeartbeats 2000000 in
/-- Casimir `J² = 1(1 + 1) = 2`. -/
theorem one_casimir : Jx * Jx + Jy * Jy + Jz * Jz = (2 : ℂ) • 1 := by
  spin_tac

end FormalPhys.Spin
