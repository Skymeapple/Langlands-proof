import Mathlib

/-!
# Gibbs variational principle (equilibrium statistical mechanics)

Finite system with energies `E i`, inverse temperature `β > 0`, partition function
`Z = Σ e^{−βEᵢ}`, Gibbs distribution `pᵢ = e^{−βEᵢ}/Z`. For any probability
distribution `q`, the free-energy functional is
`F[q] = Σ qᵢEᵢ + β⁻¹ Σ qᵢ log qᵢ` (energy − T·entropy).

* Gibbs' inequality: `Σ qᵢ (log qᵢ − log pᵢ) ≥ 0` (relative entropy is nonnegative);
* **variational principle**: `F[q] ≥ −β⁻¹ log Z` for every `q`, with equality at the
  Gibbs distribution: equilibrium minimizes free energy.
-/

open BigOperators Real

noncomputable section

namespace FormalPhys.Gibbs

variable {ι : Type*} [Fintype ι]

/-- **Gibbs' inequality**: relative entropy of probability vectors is nonnegative
(with `p > 0`; terms with `qᵢ = 0` contribute `0`). -/
theorem gibbs_inequality (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : ∑ i, q i = 1) (hp1 : ∑ i, p i = 1) :
    0 ≤ ∑ i, q i * (log (q i) - log (p i)) := by
  have key : ∀ i, q i - p i ≤ q i * (log (q i) - log (p i)) := by
    intro i
    rcases (hq i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; exact (hp i).le
    · have := log_le_sub_one_of_pos (div_pos (hp i) hpos)
      rw [log_div (hp i).ne' hpos.ne'] at this
      have h2 : q i * (log (p i) - log (q i)) ≤ q i * (p i / q i - 1) :=
        mul_le_mul_of_nonneg_left this hpos.le
      have h3 : q i * (p i / q i - 1) = p i - q i := by field_simp
      linarith
  calc (0 : ℝ) = ∑ i, (q i - p i) := by rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => key i)

def Z (E : ι → ℝ) (β : ℝ) : ℝ := ∑ i, exp (-β * E i)

def gibbs (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ := exp (-β * E i) / Z E β

def F (E : ι → ℝ) (β : ℝ) (q : ι → ℝ) : ℝ := ∑ i, q i * E i + β⁻¹ * ∑ i, q i * log (q i)

theorem Z_pos [Nonempty ι] (E : ι → ℝ) (β : ℝ) : 0 < Z E β :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem gibbs_sum [Nonempty ι] (E : ι → ℝ) (β : ℝ) : ∑ i, gibbs E β i = 1 := by
  simp only [gibbs, ← Finset.sum_div]; exact div_self (Z_pos E β).ne'

theorem log_gibbs [Nonempty ι] (E : ι → ℝ) (β : ℝ) (i : ι) :
    log (gibbs E β i) = -β * E i - log (Z E β) := by
  rw [gibbs, log_div (exp_pos _).ne' (Z_pos E β).ne', log_exp]

/-- **Gibbs variational principle**: every distribution has free energy at least
`−β⁻¹ log Z`, and the excess is `β⁻¹ × relative entropy`. -/
theorem variational [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    -β⁻¹ * log (Z E β) ≤ F E β q := by
  have hrel := gibbs_inequality q (gibbs E β) hq
    (fun i => div_pos (exp_pos _) (Z_pos E β)) hq1 (gibbs_sum E β)
  simp_rw [log_gibbs] at hrel
  have expand : ∑ i, q i * (log (q i) - (-β * E i - log (Z E β))) =
      ∑ i, q i * log (q i) + β * ∑ i, q i * E i + log (Z E β) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [show ∑ i, q i * (-β * E i) = -(β * ∑ i, q i * E i) by
          rw [Finset.mul_sum]; rw [← Finset.sum_neg_distrib]; congr 1; funext i; ring,
        ← Finset.sum_mul, hq1]
    ring
  rw [expand] at hrel
  unfold F
  have hb : 0 < β⁻¹ := inv_pos.mpr hβ
  have := mul_le_mul_of_nonneg_left hrel hb.le
  rw [mul_zero] at this
  have e : β⁻¹ * (∑ i, q i * log (q i) + β * ∑ i, q i * E i + log (Z E β)) =
      β⁻¹ * ∑ i, q i * log (q i) + ∑ i, q i * E i + β⁻¹ * log (Z E β) := by
    field_simp; ring
  linarith

/-- The Gibbs distribution attains the minimum: `F[p] = −β⁻¹ log Z`. -/
theorem gibbs_minimizes [Nonempty ι] (E : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    F E β (gibbs E β) = -β⁻¹ * log (Z E β) := by
  unfold F
  simp_rw [log_gibbs]
  have hs := gibbs_sum E β
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
  have : ∑ i, gibbs E β i * (-β * E i) = -β * ∑ i, gibbs E β i * E i := by
    rw [Finset.mul_sum]; congr 1; funext i; ring
  rw [this]
  field_simp
  ring

end FormalPhys.Gibbs
