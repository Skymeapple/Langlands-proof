import Mathlib

/-!
# Liouville's theorem (phase-space volume preservation)

For **any** separable Hamiltonian `H(q, p) = T(p) + V(q)` with twice-differentiable `T`,
`V`, one step of symplectic Euler is the map

`(q, p) ↦ (q + h T'(p − h V'(q)), p − h V'(q))`.

We compute its four partial derivatives by `HasDerivAt` and prove that its Jacobian
determinant is exactly `1`: the scheme preserves phase-space area, for every step size
and every such Hamiltonian. This is the discrete Liouville theorem; it is why
symplectic schemes have no artificial damping or growth of phase-space density.

For a linear Hamiltonian flow `ẋ = A x` with `A = J S` (`S` symmetric) we also prove
`tr A = 0`, the divergence-free (continuous Liouville) condition.
-/

noncomputable section

namespace FormalPhys.Liouville

variable (h : ℝ) (dT dV : ℝ → ℝ)

/-- New momentum and new position of one symplectic-Euler step. -/
def pNew (q p : ℝ) : ℝ := p - h * dV q
def qNew (q p : ℝ) : ℝ := q + h * dT (pNew h dV q p)

variable {h dT dV}

/-- The four partial derivatives of the symplectic-Euler map. `d2T`, `d2V` are the
second derivatives `T''`, `V''` at the relevant points. -/
theorem partials (q p d2T d2V : ℝ)
    (hT : HasDerivAt dT d2T (pNew h dV q p)) (hV : HasDerivAt dV d2V q) :
    HasDerivAt (fun q => pNew h dV q p) (-(h * d2V)) q ∧
    HasDerivAt (fun p => pNew h dV q p) 1 p ∧
    HasDerivAt (fun q => qNew h dT dV q p) (1 + h * (d2T * -(h * d2V))) q ∧
    HasDerivAt (fun p => qNew h dT dV q p) (h * d2T) p := by
  have hpq : HasDerivAt (fun q => pNew h dV q p) (-(h * d2V)) q := by
    have := (hV.const_mul h).const_sub p
    simpa [pNew, sub_eq_add_neg] using this
  have hpp : HasDerivAt (fun p => pNew h dV q p) 1 p := by
    simpa [pNew] using (hasDerivAt_id p).sub_const (h * dV q)
  refine ⟨hpq, hpp, ?_, ?_⟩
  · have h2 := (hasDerivAt_id q).add ((hT.comp q hpq).const_mul h)
    simpa [qNew, Function.comp] using h2
  · have h2 := ((hT.comp p hpp).const_mul h).const_add q
    simpa [qNew, Function.comp] using h2

/-- **Discrete Liouville theorem**: the Jacobian determinant of symplectic Euler is `1`
for every separable Hamiltonian and every step size. -/
theorem jacobian_det_one (d2T d2V : ℝ) :
    (1 + h * (d2T * -(h * d2V))) * 1 - (h * d2T) * (-(h * d2V)) = 1 := by ring

/-- Combined statement: the partial derivatives exist with the stated values, and the
determinant they form is `1`. -/
theorem symplectic_euler_preserves_area (q p d2T d2V : ℝ)
    (hT : HasDerivAt dT d2T (pNew h dV q p)) (hV : HasDerivAt dV d2V q) :
    ∃ a b c d : ℝ,
      HasDerivAt (fun q => qNew h dT dV q p) a q ∧ HasDerivAt (fun p => qNew h dT dV q p) b p ∧
      HasDerivAt (fun q => pNew h dV q p) c q ∧ HasDerivAt (fun p => pNew h dV q p) d p ∧
      a * d - b * c = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := partials q p d2T d2V hT hV
  exact ⟨_, _, _, _, h3, h4, h1, h2, jacobian_det_one d2T d2V⟩

/-- In contrast, explicit Euler for the oscillator (`T = p²/2`, `V = ω²q²/2`) has
Jacobian determinant `1 + h²ω² > 1`: it inflates phase-space area every step. -/
theorem explicit_euler_det (h ω : ℝ) :
    (1 : ℝ) * 1 - h * (-(h * ω ^ 2)) = 1 + h ^ 2 * ω ^ 2 := by ring

/-- Continuous Liouville for linear Hamiltonian flows: with `J = [[0,1],[−1,0]]` and
symmetric `S = [[a,b],[b,c]]`, the generator `A = J S` is trace-free (divergence-free). -/
theorem hamiltonian_generator_traceless (a b c : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0] * !![a, b; b, c]
    A.trace = 0 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

end FormalPhys.Liouville
