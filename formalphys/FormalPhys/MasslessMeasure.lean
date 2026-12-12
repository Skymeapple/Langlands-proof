import FormalPhys.LorentzMeasure3

/-!
# The massless invariant measure `d³p/|p|`

For `m = 0` the energy is `|p|` and the transverse mass `|p⊥|` vanishes on the line
`p⊥ = 0`, so the fibrewise argument of `LorentzMeasure3.invariant_measure3` applies only
almost everywhere: that line is Lebesgue-null in the transverse plane.

* `mT_zero_pos`: `|p⊥| > 0` for `p⊥ ≠ 0`;
* `massless_invariant`: **`∫ g(Bp) d³p/|p| = ∫ g(p) d³p/|p|`** for every boost `B` along
  `z`, for `g/|p|` and `(g∘B)/|p|` integrable;
* `massless_unitary`: the induced operator `ψ ↦ ψ ∘ B_{−φ}` preserves
  `⟪ψ, χ⟫ = ∫ ψχ d³p/|p|` — the momentum-space carrier of the massless (photon,
  graviton, helicity) representations is boost-invariant.
-/

noncomputable section

open Real MeasureTheory

namespace FormalPhys.MasslessMeasure

open FormalPhys.LorentzMeasure FormalPhys.LorentzMeasure3

lemma mT_zero_pos {q : ℝ × ℝ} (hq : q ≠ 0) : 0 < mT 0 q := by
  unfold mT
  apply Real.sqrt_pos.2
  have : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
    by_contra h; push_neg at h; exact hq (Prod.ext h.1 h.2)
  rcases this with h | h
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity

/-- **Invariance of `d³p/|p|`** under boosts along `z`. -/
theorem massless_invariant (φ : ℝ) (g : (ℝ × ℝ) × ℝ → ℝ)
    (hint : Integrable fun p => g p / Ω 0 p)
    (hint' : Integrable fun p => g (boostZ 0 φ p) / Ω 0 p) :
    ∫ p, g (boostZ 0 φ p) / Ω 0 p = ∫ p, g p / Ω 0 p := by
  rw [Measure.volume_eq_prod] at hint hint' ⊢
  rw [integral_prod _ hint', integral_prod _ hint]
  apply integral_congr_ae
  have hnull : ∀ᵐ q : ℝ × ℝ ∂volume, q ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hnull] with q hq
  simp only [boostZ_eq, ω_eq]
  exact invariant_measure (mT_zero_pos hq) φ (fun z => g (q, z))

/-- **Unitarity** of the boost action on the massless carrier space. -/
theorem massless_unitary (φ : ℝ) (ψ χ : (ℝ × ℝ) × ℝ → ℝ)
    (hint : Integrable fun p => ψ p * χ p / Ω 0 p)
    (hint' : Integrable fun p => ψ (boostZ 0 (-φ) p) * χ (boostZ 0 (-φ) p) / Ω 0 p) :
    ∫ p, ψ (boostZ 0 (-φ) p) * χ (boostZ 0 (-φ) p) / Ω 0 p = ∫ p, ψ p * χ p / Ω 0 p :=
  massless_invariant (-φ) (fun p => ψ p * χ p) hint hint'

end FormalPhys.MasslessMeasure
