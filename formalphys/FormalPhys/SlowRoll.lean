import Mathlib

/-!
# Slow-roll inflation: observables from the potential

In reduced Planck units, a potential `V(φ)` has slow-roll parameters
`ε = (V'/V)²/2`, `η = V''/V`. The mode index is `ν = 3/2 + 3ε − η` to first order, and
`n_s − 1 = 3 − 2ν` (`Inflation.lean`) gives `n_s − 1 = 2η − 6ε` (`tilt_from_potential`);
the tensor-to-scalar ratio is `r = 16ε`. The number of e-folds before the end obeys
`dN/dφ = V/V'`.

* `quadratic`: for `V = m²φ²/2`, `ε = η = 2/φ²`, `N = φ²/4` solves the e-fold equation, and
  `n_s − 1 = −2/N`, `r = 8/N`;
* `quartic`: for `V = λφ⁴/4`, `ε = 8/φ²`, `η = 12/φ²`, `N = φ²/8`, and `n_s − 1 = −3/N`,
  `r = 16/N`.
-/

open Real

namespace FormalPhys.SlowRoll

noncomputable def ε (V V' : ℝ) : ℝ := (V' / V) ^ 2 / 2
noncomputable def η (V V'' : ℝ) : ℝ := V'' / V

/-- `n_s − 1 = 3 − 2ν` with `ν = 3/2 + 3ε − η` gives `n_s − 1 = 2η − 6ε`. -/
theorem tilt_from_potential (e h : ℝ) : 3 - 2 * (3 / 2 + 3 * e - h) = 2 * h - 6 * e := by ring

/-- **Chaotic inflation `V = m²φ²/2`.** -/
theorem quadratic (m φ : ℝ) (hm : m ≠ 0) (hφ : φ ≠ 0) :
    HasDerivAt (fun φ => m ^ 2 * φ ^ 2 / 2) (m ^ 2 * φ) φ ∧
    HasDerivAt (fun φ => m ^ 2 * φ) (m ^ 2) φ ∧
    ε (m ^ 2 * φ ^ 2 / 2) (m ^ 2 * φ) = 2 / φ ^ 2 ∧
    η (m ^ 2 * φ ^ 2 / 2) (m ^ 2) = 2 / φ ^ 2 ∧
    HasDerivAt (fun φ => φ ^ 2 / 4) ((m ^ 2 * φ ^ 2 / 2) / (m ^ 2 * φ)) φ ∧
    2 * η (m ^ 2 * φ ^ 2 / 2) (m ^ 2) - 6 * ε (m ^ 2 * φ ^ 2 / 2) (m ^ 2 * φ) = -2 / (φ ^ 2 / 4) ∧
    16 * ε (m ^ 2 * φ ^ 2 / 2) (m ^ 2 * φ) = 8 / (φ ^ 2 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert ((hasDerivAt_pow 2 φ).const_mul (m ^ 2)).div_const 2 using 1; ring
  · simpa using (hasDerivAt_id φ).const_mul (m ^ 2)
  · simp only [ε]; field_simp; ring
  · simp only [η]; field_simp; ring
  · convert (hasDerivAt_pow 2 φ).div_const 4 using 1; field_simp; ring
  · simp only [ε, η]; field_simp; ring
  · simp only [ε]; field_simp; ring

/-- **Quartic inflation `V = λφ⁴/4`.** -/
theorem quartic (l φ : ℝ) (hl : l ≠ 0) (hφ : φ ≠ 0) :
    HasDerivAt (fun φ => l * φ ^ 4 / 4) (l * φ ^ 3) φ ∧
    HasDerivAt (fun φ => l * φ ^ 3) (3 * l * φ ^ 2) φ ∧
    ε (l * φ ^ 4 / 4) (l * φ ^ 3) = 8 / φ ^ 2 ∧
    η (l * φ ^ 4 / 4) (3 * l * φ ^ 2) = 12 / φ ^ 2 ∧
    HasDerivAt (fun φ => φ ^ 2 / 8) ((l * φ ^ 4 / 4) / (l * φ ^ 3)) φ ∧
    2 * η (l * φ ^ 4 / 4) (3 * l * φ ^ 2) - 6 * ε (l * φ ^ 4 / 4) (l * φ ^ 3) = -3 / (φ ^ 2 / 8) ∧
    16 * ε (l * φ ^ 4 / 4) (l * φ ^ 3) = 16 / (φ ^ 2 / 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert ((hasDerivAt_pow 4 φ).const_mul l).div_const 4 using 1; push_cast; ring
  · convert (hasDerivAt_pow 3 φ).const_mul l using 1; push_cast; ring
  · simp only [ε]; field_simp; ring
  · simp only [η]; field_simp; ring
  · convert (hasDerivAt_pow 2 φ).div_const 8 using 1; field_simp; ring
  · simp only [ε, η]; field_simp; ring
  · simp only [ε]; field_simp; ring

end FormalPhys.SlowRoll
