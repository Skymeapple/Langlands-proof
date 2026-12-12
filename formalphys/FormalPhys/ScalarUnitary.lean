import FormalPhys.LorentzMeasure3

/-!
# The spin-0 Wigner representation is unitary on `L²(d³p/ω)` under `z`-boosts

The one-particle space of a scalar of mass `m > 0` carries the inner product
`⟨f, g⟩ = ∫ f(p) g(p) d³p/ω(p)`. A boost `Λ_φ` of rapidity `φ` along `z` acts by
`(U_φ f)(p) = f(Λ_φ⁻¹ p) = f(Λ_{−φ} p)`.

* `boostZ_add`, `boostZ_zero`: the `z`-boosts form a one-parameter group on the mass shell;
* `U_add`, `U_zero`, `U_inv`: `φ ↦ U_φ` is a group representation, each `U_φ` invertible;
* `unitary`: **`⟨U_φ f, U_φ g⟩ = ⟨f, g⟩`** for every `f, g` with `fg/ω` integrable
  (and its boost), from `LorentzMeasure3.invariant_measure3`;
* `norm_preserved`: in particular `‖U_φ f‖ = ‖f‖`.

Together with the invertibility `U_inv`, `U_φ` is a unitary operator: this is the
unitarity of the scalar induced representation (the trivial little-group representation
in `InducedRep.lean`) for the boost generators along `z`. Real-valued wave functions are
used; the complex case follows by splitting into real and imaginary parts.
-/

noncomputable section

open Real MeasureTheory

namespace FormalPhys.ScalarUnitary

open FormalPhys.LorentzMeasure FormalPhys.LorentzMeasure3

variable {m : ℝ}

/-- `z`-boosts compose by adding rapidities. -/
theorem boostZ_add (hm : 0 < m) (φ ψ : ℝ) (p : (ℝ × ℝ) × ℝ) :
    boostZ m φ (boostZ m ψ p) = boostZ m (φ + ψ) p := by
  obtain ⟨q, z⟩ := p
  rw [boostZ_eq, boostZ_eq, boostZ_eq, boost_add (mT_pos hm q)]

theorem boostZ_zero (p : (ℝ × ℝ) × ℝ) : boostZ m 0 p = p := by
  simp [boostZ]

/-- The boost representation on wave functions. -/
def U (m φ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ) : (ℝ × ℝ) × ℝ → ℝ := fun p => f (boostZ m (-φ) p)

theorem U_add (hm : 0 < m) (φ ψ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ) :
    U m φ (U m ψ f) = U m (φ + ψ) f := by
  funext p
  simp only [U]
  rw [boostZ_add hm]
  congr 2; ring

theorem U_zero (f : (ℝ × ℝ) × ℝ → ℝ) : U m 0 f = f := by
  funext p; simp [U, boostZ_zero]

theorem U_inv (hm : 0 < m) (φ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ) : U m φ (U m (-φ) f) = f := by
  rw [U_add hm, add_neg_cancel, U_zero]

/-- The Lorentz-invariant inner product. -/
def inner (m : ℝ) (f g : (ℝ × ℝ) × ℝ → ℝ) : ℝ := ∫ p, f p * g p / Ω m p

/-- **Unitarity** of the boost representation. -/
theorem unitary (hm : 0 < m) (φ : ℝ) (f g : (ℝ × ℝ) × ℝ → ℝ)
    (hint : Integrable fun p => f p * g p / Ω m p)
    (hint' : Integrable fun p => f (boostZ m (-φ) p) * g (boostZ m (-φ) p) / Ω m p) :
    inner m (U m φ f) (U m φ g) = inner m f g :=
  invariant_measure3 hm (-φ) (fun p => f p * g p) hint hint'

/-- The norm is preserved. -/
theorem norm_preserved (hm : 0 < m) (φ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ)
    (hint : Integrable fun p => f p * f p / Ω m p)
    (hint' : Integrable fun p => f (boostZ m (-φ) p) * f (boostZ m (-φ) p) / Ω m p) :
    inner m (U m φ f) (U m φ f) = inner m f f :=
  unitary hm φ f f hint hint'

/-- The adjoint is the inverse: `⟨U_φ f, g⟩ = ⟨f, U_{−φ} g⟩`. -/
theorem adjoint (hm : 0 < m) (φ : ℝ) (f g : (ℝ × ℝ) × ℝ → ℝ)
    (hint : Integrable fun p => f p * U m (-φ) g p / Ω m p)
    (hint' : Integrable fun p => f (boostZ m (-φ) p) * U m (-φ) g (boostZ m (-φ) p) / Ω m p) :
    inner m (U m φ f) g = inner m f (U m (-φ) g) := by
  conv_lhs => rw [← U_inv hm φ g]
  exact unitary hm φ f (U m (-φ) g) hint hint'

end FormalPhys.ScalarUnitary
