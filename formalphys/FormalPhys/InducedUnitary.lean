import Mathlib

/-!
# Unitarity of induced (Wigner) representations of every spin

Wigner's construction realizes a Poincaré transformation on one-particle wave functions
`ψ : X → V` (momentum space `X` with Lorentz-invariant measure `μ`, spin space `V`) as
`(Uψ)(p) = e(p) · D(p) ψ(T p)`, where `T` is the (inverse) Lorentz action on the mass shell, `e`
the translation phase and `D(p)` the Wigner rotation (a unitary on `V`). This module proves,
for any measure-preserving `T`, unit phases and pointwise-unitary `D`, i.e. for **every spin
and both massive and massless shells** (invariance of the shell measures is proved in
`LorentzMeasure.lean` and `MasslessMeasure.lean`):

* `pointwise_norm`: `‖(Uψ)(p)‖ = ‖ψ(T p)‖`;
* `norm_preserved`: **`∫ ‖Uψ‖² dμ = ∫ ‖ψ‖² dμ`**;
* `inner_preserved`: **`∫ ⟨Uφ, Uψ⟩ dμ = ∫ ⟨φ, ψ⟩ dμ`**: the representation is unitary.
-/

open MeasureTheory

namespace FormalPhys.InducedUnitary

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The induced operator. -/
def U (e : X → ℂ) (D : X → V ≃ₗᵢ[ℂ] V) (T : X → X) (ψ : X → V) (p : X) : V :=
  e p • D p (ψ (T p))

omit [MeasurableSpace X] in
theorem pointwise_norm {e : X → ℂ} (he : ∀ p, ‖e p‖ = 1) (D : X → V ≃ₗᵢ[ℂ] V) (T : X → X)
    (ψ : X → V) (p : X) : ‖U e D T ψ p‖ = ‖ψ (T p)‖ := by
  rw [U, norm_smul, he, one_mul, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace X] in
theorem pointwise_inner {e : X → ℂ} (he : ∀ p, ‖e p‖ = 1) (D : X → V ≃ₗᵢ[ℂ] V) (T : X → X)
    (φ ψ : X → V) (p : X) :
    inner (U e D T φ p) (U e D T ψ p) = (inner (φ (T p)) (ψ (T p)) : ℂ) := by
  rw [U, U, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he]
  simp

/-- **Norm preservation.** -/
theorem norm_preserved {e : X → ℂ} (he : ∀ p, ‖e p‖ = 1) (D : X → V ≃ₗᵢ[ℂ] V)
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (ψ : X → V) :
    ∫ p, ‖U e D T ψ p‖ ^ 2 ∂μ = ∫ p, ‖ψ p‖ ^ 2 ∂μ := by
  simp_rw [pointwise_norm he]
  exact hT.integral_comp' (fun p => ‖ψ p‖ ^ 2)

/-- **Unitarity**: inner products are preserved. -/
theorem inner_preserved {e : X → ℂ} (he : ∀ p, ‖e p‖ = 1) (D : X → V ≃ₗᵢ[ℂ] V)
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (φ ψ : X → V) :
    ∫ p, (inner (U e D T φ p) (U e D T ψ p) : ℂ) ∂μ = ∫ p, (inner (φ p) (ψ p) : ℂ) ∂μ := by
  simp_rw [pointwise_inner he]
  exact hT.integral_comp' (fun p => (inner (φ p) (ψ p) : ℂ))

end FormalPhys.InducedUnitary
