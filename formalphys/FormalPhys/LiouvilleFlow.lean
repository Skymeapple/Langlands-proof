import Mathlib

/-!
# Liouville's theorem for nonlinear Hamiltonian flows (infinitesimal form)

Phase space `ℝⁿ × ℝⁿ` (positions `q`, momenta `p`), **any** twice-differentiable
Hamiltonian `H` (no separability or linearity assumed). The Hamiltonian vector field is
`X = (∂H/∂p, −∂H/∂q)`; its divergence at `z` is

  `div X = Σᵢ ∂²H/∂qᵢ∂pᵢ − ∂²H/∂pᵢ∂qᵢ`,

with the derivatives read off the second derivative `D²H(z)`. We prove `div X = 0`:
Hamiltonian flow is incompressible in phase space — Liouville's theorem, the foundation of
equilibrium statistical mechanics (phase-space density is transported unchanged). The
discrete analogue (exact area preservation by symplectic Euler) is in `Liouville.lean`, and
the linear flow version (`exp(tJS)` is symplectic) in `Isometry.lean`.
-/

open Filter Topology BigOperators

noncomputable section

namespace FormalPhys.LiouvilleFlow

variable {n : ℕ}

abbrev E (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Unit displacement of `qᵢ` and of `pᵢ`. -/
def eq (i : Fin n) : E n := (Pi.single i 1, 0)
def ep (i : Fin n) : E n := (0, Pi.single i 1)

/-- Divergence of the Hamiltonian vector field, from the second derivative of `H`:
`∂_{qᵢ}(∂H/∂pᵢ) + ∂_{pᵢ}(−∂H/∂qᵢ)`. -/
def divX (D2H : E n →L[ℝ] E n →L[ℝ] ℝ) : ℝ := ∑ i, (D2H (eq i) (ep i) - D2H (ep i) (eq i))

/-- **Liouville**: the Hamiltonian vector field of any `C²` Hamiltonian is divergence-free. -/
theorem hamiltonian_divergence_free (H : E n → ℝ) (DH : E n → E n →L[ℝ] ℝ)
    (D2H : E n →L[ℝ] E n →L[ℝ] ℝ) (z : E n)
    (hH : ∀ᶠ y in 𝓝 z, HasFDerivAt H (DH y) y) (hDH : HasFDerivAt DH D2H z) :
    divX D2H = 0 := by
  unfold divX
  apply Finset.sum_eq_zero
  intro i _
  rw [second_derivative_symmetric_of_eventually hH hDH (eq i) (ep i), sub_self]

/-- The components of the vector field and their partial derivatives, for the record:
the `qᵢ`-velocity `∂H/∂pᵢ = DH(y)(epᵢ)` has derivative `D²H(·)(epᵢ)` at `z`. -/
theorem velocity_deriv (DH : E n → E n →L[ℝ] ℝ) (D2H : E n →L[ℝ] E n →L[ℝ] ℝ) (z : E n)
    (hDH : HasFDerivAt DH D2H z) (i : Fin n) :
    HasFDerivAt (fun y => DH y (ep i)) ((ContinuousLinearMap.apply ℝ ℝ (ep i)).comp D2H) z :=
  (ContinuousLinearMap.apply ℝ ℝ (ep i)).hasFDerivAt.comp z hDH

end FormalPhys.LiouvilleFlow
