import Mathlib
import FormalPhys.CCR

/-!
# Coherent states: the quantum states closest to classical motion

On the Fock space of `CCR.lean`, the coherent state `|α⟩ₖ = αᵏ/√(k!)` (any `α ∈ ℂ`):

* is an **eigenvector of the annihilation operator**: `a|α⟩ = α|α⟩` (`eigen_a`);
* has a **Poisson** photon-number distribution: `|⟨k|α⟩|² = λᵏ/k!` with `λ = |α|²`, whose
  total is `e^λ` — so `e^{−|α|²/2}|α⟩` is normalized (`norm_sq_hasSum`).

These are the states of a classical light wave (laser light) in quantum optics.
-/

open BigOperators Complex

noncomputable section

namespace FormalPhys.Coherent

open FormalPhys.CCR

def coh (α : ℂ) (k : ℕ) : ℂ := α ^ k / ((Real.sqrt (k.factorial) : ℝ) : ℂ)

theorem sqrt_fact_succ (k : ℕ) :
    Real.sqrt ((k + 1).factorial) = Real.sqrt (k + 1) * Real.sqrt k.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; ring_nf

/-- **`a|α⟩ = α|α⟩`.** -/
theorem eigen_a (α : ℂ) (k : ℕ) : a (coh α) k = α * coh α k := by
  simp only [a, coh, FormalPhys.CCR.sq]
  rw [sqrt_fact_succ, pow_succ]
  have h1 : ((Real.sqrt ((k : ℕ) + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have h2 : ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  push_cast
  push_cast at h1
  field_simp
  ring

/-- Poisson weights: `|⟨k|α⟩|² = |α|^{2k}/k!`. -/
theorem prob (α : ℂ) (k : ℕ) : Complex.normSq (coh α k) = (Complex.normSq α) ^ k / k.factorial := by
  simp only [coh, map_div₀, map_pow, Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (by positivity)]

/-- **Normalization**: `Σ |⟨k|α⟩|² = e^{|α|²}`. -/
theorem norm_sq_hasSum (α : ℂ) :
    HasSum (fun k => Complex.normSq (coh α k)) (Real.exp (Complex.normSq α)) := by
  simp only [prob]
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ (Complex.normSq α)

end FormalPhys.Coherent
