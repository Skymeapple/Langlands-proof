import FormalPhys.ScalarUnitary

/-!
# Unitarity of the spinning induced representations under `z`-boosts

A massive particle of spin `s` has wave functions `ψ : ℝ³ → V` with values in the spin
space `V` (dimension `2s + 1`), and inner product `⟪ψ, χ⟫ = ∫ ⟪ψ(p), χ(p)⟫_V d³p/ω`.
The induced representation acts by
`(U_φ ψ)(p) = D(W(Λ_φ, Λ_φ⁻¹ p)) ψ(Λ_φ⁻¹ p)`,
where `W` is the Wigner rotation (`InducedRep.wigner_rotation`: it fixes the rest
momentum, so lies in `SO(3)`) and `D` is a unitary representation of the little group.
Whatever the rotations, only their *pointwise isometry* matters:

* `unitary`: for any family `R p` of linear isometries of `V`,
  `⟪U ψ, U χ⟫ = ⟪ψ, χ⟫`, where `(U ψ)(p) = R p (ψ(Λ_{−φ} p))`;
* `norm_preserved`: `∫ ‖U ψ‖² d³p/ω = ∫ ‖ψ‖² d³p/ω`.

Combined with the group law of `InducedRep.lean` (`induced_rep_mul`) this makes the
massive induced representations of every spin unitary under the boosts along `z`; for the
scalar case `R = id` it is `ScalarUnitary.unitary`.
-/

noncomputable section

open MeasureTheory RealInnerProductSpace

namespace FormalPhys.SpinUnitary

open FormalPhys.LorentzMeasure3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {m : ℝ}

/-- The spinning boost operator with spin rotations `R`. -/
def U (m φ : ℝ) (R : (ℝ × ℝ) × ℝ → V →ₗᵢ[ℝ] V) (ψ : (ℝ × ℝ) × ℝ → V) :
    (ℝ × ℝ) × ℝ → V := fun p => R p (ψ (boostZ m (-φ) p))

/-- The Lorentz-invariant inner product of spinor wave functions. -/
def inner (m : ℝ) (ψ χ : (ℝ × ℝ) × ℝ → V) : ℝ := ∫ p, ⟪ψ p, χ p⟫ / Ω m p

/-- **Unitarity** of the spinning boost operator. -/
theorem unitary (hm : 0 < m) (φ : ℝ) (R : (ℝ × ℝ) × ℝ → V →ₗᵢ[ℝ] V)
    (ψ χ : (ℝ × ℝ) × ℝ → V)
    (hint : Integrable fun p => ⟪ψ p, χ p⟫ / Ω m p)
    (hint' : Integrable fun p => ⟪ψ (boostZ m (-φ) p), χ (boostZ m (-φ) p)⟫ / Ω m p) :
    inner m (U m φ R ψ) (U m φ R χ) = inner m ψ χ := by
  unfold inner U
  simp_rw [LinearIsometry.inner_map_map]
  exact invariant_measure3 hm (-φ) (fun p => ⟪ψ p, χ p⟫) hint hint'

/-- The norm is preserved. -/
theorem norm_preserved (hm : 0 < m) (φ : ℝ) (R : (ℝ × ℝ) × ℝ → V →ₗᵢ[ℝ] V)
    (ψ : (ℝ × ℝ) × ℝ → V)
    (hint : Integrable fun p => ‖ψ p‖ ^ 2 / Ω m p)
    (hint' : Integrable fun p => ‖ψ (boostZ m (-φ) p)‖ ^ 2 / Ω m p) :
    ∫ p, ‖U m φ R ψ p‖ ^ 2 / Ω m p = ∫ p, ‖ψ p‖ ^ 2 / Ω m p := by
  unfold U
  simp_rw [LinearIsometry.norm_map]
  exact invariant_measure3 hm (-φ) (fun p => ‖ψ p‖ ^ 2) hint hint'

/-- With trivial spin rotations the operator is the scalar one. -/
theorem scalar_case (φ : ℝ) (ψ : (ℝ × ℝ) × ℝ → V) :
    U m φ (fun _ => LinearIsometry.id) ψ = fun p => ψ (boostZ m (-φ) p) := rfl

end FormalPhys.SpinUnitary
