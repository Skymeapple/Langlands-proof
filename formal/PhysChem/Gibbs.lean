import Mathlib

/-! # The Gibbs variational principle for a finite system -/

namespace PhysChem

open Finset Real

variable {ι : Type*} [Fintype ι]

/-- Partition function. -/
noncomputable def Z (β : ℝ) (E : ι → ℝ) : ℝ := ∑ i, exp (-β * E i)

/-- Gibbs state. -/
noncomputable def gibbs (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ := exp (-β * E i) / Z β E

/-- Helmholtz free energy `⟨E⟩ - T S` of a distribution, with `T = 1/β` and `k_B = 1`. -/
noncomputable def helmholtz (β : ℝ) (E p : ι → ℝ) : ℝ :=
  ∑ i, p i * E i + (1 / β) * ∑ i, p i * log (p i)

theorem Z_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) : 0 < Z β E :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem gibbs_pos [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) : 0 < gibbs β E i :=
  div_pos (exp_pos _) (Z_pos β E)

theorem gibbs_sum [Nonempty ι] (β : ℝ) (E : ι → ℝ) : ∑ i, gibbs β E i = 1 := by
  simp only [gibbs, ← sum_div]
  exact div_self (Z_pos β E).ne'

theorem log_gibbs [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) :
    log (gibbs β E i) = -β * E i - log (Z β E) := by
  rw [gibbs, log_div (exp_pos _).ne' (Z_pos β E).ne', log_exp]

theorem sub_lt_mul_log {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) (h : p ≠ g) :
    p - g < p * (log p - log g) := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hg
  · have h1 : log (g / p) < g / p - 1 :=
      log_lt_sub_one_of_pos (div_pos hg hp) (by rw [Ne, div_eq_one_iff_eq hp.ne']; exact h.symm)
    rw [log_div hg.ne' hp.ne'] at h1
    have h2 : p * (g / p - 1) = g - p := by field_simp
    nlinarith [mul_lt_mul_of_pos_left h1 hp]

theorem sub_le_mul_log {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) :
    p - g ≤ p * (log p - log g) := by
  by_cases h : p = g
  · subst h; simp
  · exact (sub_lt_mul_log hp hg h).le

/-- Free energy equals its minimum plus `T` times the relative entropy to the Gibbs state. -/
theorem helmholtz_eq [Nonempty ι] {β : ℝ} (hβ : 0 < β) (E p : ι → ℝ) (hs : ∑ i, p i = 1) :
    helmholtz β E p =
      -(1 / β) * log (Z β E) + (1 / β) * ∑ i, p i * (log (p i) - log (gibbs β E i)) := by
  have : ∑ i, p i * (log (p i) - log (gibbs β E i)) =
      ∑ i, p i * log (p i) + β * ∑ i, p i * E i + (∑ i, p i) * log (Z β E) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [log_gibbs]; ring
  rw [this, hs, helmholtz]
  field_simp
  ring

/-- **Gibbs variational principle**, the inequality. -/
theorem helmholtz_ge [Nonempty ι] {β : ℝ} (hβ : 0 < β) (E p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : -(1 / β) * log (Z β E) ≤ helmholtz β E p := by
  rw [helmholtz_eq hβ E p hs]
  have h : ∑ i, (p i - gibbs β E i) ≤ ∑ i, p i * (log (p i) - log (gibbs β E i)) :=
    sum_le_sum fun i _ => sub_le_mul_log (hp i) (gibbs_pos β E i)
  rw [sum_sub_distrib, hs, gibbs_sum, sub_self] at h
  have := mul_nonneg (one_div_pos.mpr hβ).le h
  linarith

/-- **Gibbs variational principle**: the Gibbs state is the only minimiser. -/
theorem helmholtz_eq_min_iff [Nonempty ι] {β : ℝ} (hβ : 0 < β) (E p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    helmholtz β E p = -(1 / β) * log (Z β E) ↔ p = gibbs β E := by
  rw [helmholtz_eq hβ E p hs]
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h' : ∑ i, (p i - gibbs β E i) < ∑ i, p i * (log (p i) - log (gibbs β E i)) :=
      sum_lt_sum (fun i _ => sub_le_mul_log (hp i) (gibbs_pos β E i))
        ⟨i, mem_univ i, sub_lt_mul_log (hp i) (gibbs_pos β E i) hi⟩
    rw [sum_sub_distrib, hs, gibbs_sum, sub_self] at h'
    have := mul_pos (one_div_pos.mpr hβ) h'
    linarith
  · rintro rfl; simp

end PhysChem
