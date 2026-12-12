import FormalPhys.LorentzMeasure

/-!
# The invariant measure `d³p/ω` on the mass hyperboloid in `3+1` dimensions

Momenta are `(p⊥, p_z)` with transverse part `p⊥ = (p_x, p_y)`, and
`ω = √(m² + p_x² + p_y² + p_z²)`. A boost of rapidity `φ` along `z` leaves `p⊥` alone and
acts on `p_z` as the `1+1`-dimensional boost with the **transverse mass**
`m⊥ = √(m² + p_x² + p_y²)`.

* `ω_eq`: `ω(p) = ω_{m⊥}(p_z)`, so the `1+1`-D results apply fibrewise;
* `boostZ_energy`: the boosted energy is `ω cosh φ + p_z sinh φ`, so the boost maps the
  mass shell to itself;
* `invariant_measure3`: **Lorentz invariance of `d³p/ω` under boosts along `z`**:
  `∫ g(Bp)/ω(p) d³p = ∫ g(p)/ω(p) d³p` for integrable `g/ω` and `(g∘B)/ω`, by Fubini and
  `LorentzMeasure.invariant_measure` on each fibre. (Rotations preserve both `ω` and
  Lebesgue measure; with them, the `z`-boosts generate the proper orthochronous group.)
-/

noncomputable section

open Real MeasureTheory

namespace FormalPhys.LorentzMeasure3

open FormalPhys.LorentzMeasure

variable {m : ℝ}

/-- The transverse mass. -/
def mT (m : ℝ) (q : ℝ × ℝ) : ℝ := √(m ^ 2 + q.1 ^ 2 + q.2 ^ 2)

/-- The energy of a momentum `(p⊥, p_z)`. -/
def Ω (m : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ := √(m ^ 2 + p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2)

/-- The boost of rapidity `φ` along `z`. -/
def boostZ (m φ : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (p.1, p.2 * cosh φ + Ω m p * sinh φ)

lemma mT_pos (hm : 0 < m) (q : ℝ × ℝ) : 0 < mT m q := Real.sqrt_pos.2 (by positivity)

theorem ω_eq (q : ℝ × ℝ) (z : ℝ) : Ω m (q, z) = ω (mT m q) z := by
  unfold Ω ω mT
  rw [Real.sq_sqrt (by positivity)]

theorem boostZ_eq (φ : ℝ) (q : ℝ × ℝ) (z : ℝ) :
    boostZ m φ (q, z) = (q, boost (mT m q) φ z) := by
  unfold boostZ boost; rw [ω_eq]

/-- The boost maps the mass shell to itself: `Ω(Bp) = Ω cosh φ + p_z sinh φ`. -/
theorem boostZ_energy (hm : 0 < m) (φ : ℝ) (p : (ℝ × ℝ) × ℝ) :
    Ω m (boostZ m φ p) = Ω m p * cosh φ + p.2 * sinh φ := by
  obtain ⟨q, z⟩ := p
  rw [boostZ_eq, ω_eq, ω_eq, ω_boost (mT_pos hm q)]

/-- **Lorentz invariance of `d³p/ω`** under boosts along `z`. -/
theorem invariant_measure3 (hm : 0 < m) (φ : ℝ) (g : (ℝ × ℝ) × ℝ → ℝ)
    (hint : Integrable fun p => g p / Ω m p)
    (hint' : Integrable fun p => g (boostZ m φ p) / Ω m p) :
    ∫ p, g (boostZ m φ p) / Ω m p = ∫ p, g p / Ω m p := by
  rw [Measure.volume_eq_prod] at hint hint' ⊢
  rw [integral_prod _ hint', integral_prod _ hint]
  congr 1; funext q
  simp only [boostZ_eq, ω_eq]
  exact invariant_measure (mT_pos hm q) φ (fun z => g (q, z))

end FormalPhys.LorentzMeasure3
