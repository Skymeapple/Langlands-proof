import FormalPhys.MasslessMeasure

/-!
# The free-field two-point function: positivity, hermiticity, covariance

For the free scalar field of mass `m`, the smeared Wightman two-point function of test
functions with mass-shell restrictions `f̂, ĝ` is
`W(f, g) = ⟨φ(f)Ω, φ(g)Ω⟩ = ∫ \overline{f̂(p)} ĝ(p) d³p/ω(p)` (up to the conventional `2`).

* `positivity`: **Wightman positivity** `W(f, f) ≥ 0` (it is real and non-negative);
* `hermiticity`: `W(g, f) = \overline{W(f, g)}`;
* `covariance`: **Lorentz covariance** `W(f∘Λ⁻¹, g∘Λ⁻¹) = W(f, g)` for boosts along `z`
  (any `m > 0`), from the invariance of `d³p/ω`, for complex-valued test functions;
* `covariance_massless`: the same for `m = 0`.
-/

noncomputable section

open MeasureTheory Complex

namespace FormalPhys.FreeTwoPoint

open FormalPhys.LorentzMeasure3 FormalPhys.MasslessMeasure

/-- Momentum space. -/
abbrev P := (ℝ × ℝ) × ℝ

/-- The smeared two-point function. -/
def W (m : ℝ) (f g : P → ℂ) : ℂ := ∫ p, (starRingEnd ℂ) (f p) * g p / (Ω m p : ℂ)

/-- **Wightman positivity.** -/
theorem positivity (m : ℝ) (f : P → ℂ) :
    W m f f = ((∫ p, Complex.normSq (f p) / Ω m p : ℝ) : ℂ) ∧
      0 ≤ ∫ p, Complex.normSq (f p) / Ω m p := by
  refine ⟨?_, integral_nonneg fun p => div_nonneg (Complex.normSq_nonneg _) (Real.sqrt_nonneg _)⟩
  calc W m f f = ∫ p, ((Complex.normSq (f p) / Ω m p : ℝ) : ℂ) := by
        unfold W
        congr 1; funext p
        rw [mul_comm, Complex.mul_conj]; push_cast; ring
    _ = _ := integral_ofReal

/-- **Hermiticity.** -/
theorem hermiticity (m : ℝ) (f g : P → ℂ) : W m g f = (starRingEnd ℂ) (W m f g) := by
  unfold W
  rw [← integral_conj]
  congr 1; funext p
  simp [map_div₀, Complex.conj_ofReal, mul_comm]

/-- Invariance of `d³p/ω` for complex-valued functions. -/
theorem invariant_complex {m : ℝ} (φ : ℝ) (h : P → ℂ)
    (hre : ∀ g : P → ℝ, Integrable (fun p => g p / Ω m p) →
      Integrable (fun p => g (boostZ m φ p) / Ω m p) →
      ∫ p, g (boostZ m φ p) / Ω m p = ∫ p, g p / Ω m p)
    (hint : Integrable fun p => h p / (Ω m p : ℂ))
    (hint' : Integrable fun p => h (boostZ m φ p) / (Ω m p : ℂ)) :
    ∫ p, h (boostZ m φ p) / (Ω m p : ℂ) = ∫ p, h p / (Ω m p : ℂ) := by
  have ire : ∀ k : P → ℂ, Integrable (fun p => k p / (Ω m p : ℂ)) →
      Integrable (fun p => (k p).re / Ω m p) := fun k hk => by
    simpa [Complex.div_ofReal_re] using hk.re
  have iim : ∀ k : P → ℂ, Integrable (fun p => k p / (Ω m p : ℂ)) →
      Integrable (fun p => (k p).im / Ω m p) := fun k hk => by
    simpa [Complex.div_ofReal_im] using hk.im
  apply Complex.ext
  · have a1 : (∫ p, h (boostZ m φ p) / (Ω m p : ℂ)).re =
        ∫ p, (h (boostZ m φ p) / (Ω m p : ℂ)).re := (integral_re hint').symm
    have a2 : (∫ p, h p / (Ω m p : ℂ)).re = ∫ p, (h p / (Ω m p : ℂ)).re :=
      (integral_re hint).symm
    rw [a1, a2]
    simp only [Complex.div_ofReal_re]
    exact hre (fun p => (h p).re) (ire h hint) (ire (fun p => h (boostZ m φ p)) hint')
  · have a1 : (∫ p, h (boostZ m φ p) / (Ω m p : ℂ)).im =
        ∫ p, (h (boostZ m φ p) / (Ω m p : ℂ)).im := (integral_im hint').symm
    have a2 : (∫ p, h p / (Ω m p : ℂ)).im = ∫ p, (h p / (Ω m p : ℂ)).im :=
      (integral_im hint).symm
    rw [a1, a2]
    simp only [Complex.div_ofReal_im]
    exact hre (fun p => (h p).im) (iim h hint) (iim (fun p => h (boostZ m φ p)) hint')

/-- **Lorentz covariance** of the massive two-point function under `z`-boosts. -/
theorem covariance {m : ℝ} (hm : 0 < m) (φ : ℝ) (f g : P → ℂ)
    (hint : Integrable fun p => (starRingEnd ℂ) (f p) * g p / (Ω m p : ℂ))
    (hint' : Integrable fun p =>
      (starRingEnd ℂ) (f (boostZ m (-φ) p)) * g (boostZ m (-φ) p) / (Ω m p : ℂ)) :
    W m (fun p => f (boostZ m (-φ) p)) (fun p => g (boostZ m (-φ) p)) = W m f g :=
  invariant_complex (-φ) (fun p => (starRingEnd ℂ) (f p) * g p)
    (fun k h1 h2 => invariant_measure3 hm (-φ) k h1 h2) hint hint'

/-- Lorentz covariance in the massless case. -/
theorem covariance_massless (φ : ℝ) (f g : P → ℂ)
    (hint : Integrable fun p => (starRingEnd ℂ) (f p) * g p / (Ω 0 p : ℂ))
    (hint' : Integrable fun p =>
      (starRingEnd ℂ) (f (boostZ 0 (-φ) p)) * g (boostZ 0 (-φ) p) / (Ω 0 p : ℂ)) :
    W 0 (fun p => f (boostZ 0 (-φ) p)) (fun p => g (boostZ 0 (-φ) p)) = W 0 f g :=
  invariant_complex (-φ) (fun p => (starRingEnd ℂ) (f p) * g p)
    (fun k h1 h2 => massless_invariant (-φ) k h1 h2) hint hint'

end FormalPhys.FreeTwoPoint
