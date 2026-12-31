import PhysChem.ReactionNetwork

/-!
# Conservative networks without critical siphons do not drift

This statement was the survivor `conservative & no_critical_siphon => consistent` of the automatic
loop in `physics-chemistry/crn-loop`. It is proved here in its dual form: no linear function of
the concentrations is pushed one way by the reactions. (The dual form is equivalent to
"consistent" by Stiemke's lemma; see `Stiemke.lean`.)
-/

namespace PhysChem.Network

open Finset

variable {S R : Type*} [Fintype S] [Fintype R] (N : Network S R)

/-- `w` is unchanged by every reaction. -/
def IsLaw (w : S → ℝ) : Prop := ∀ r, dot w (N.tgt r) = dot w (N.src r)

/-- A siphon: every reaction producing a species of `P` also consumes one of `P`. -/
def IsSiphon (P : Set S) : Prop :=
  ∀ r, (∃ s ∈ P, N.tgt r s ≠ 0) → ∃ s ∈ P, N.src r s ≠ 0

/-- Every nonempty siphon contains the support of a nonzero nonnegative conservation law. -/
def NoCriticalSiphon : Prop :=
  ∀ P : Set S, P.Nonempty → N.IsSiphon P →
    ∃ u, N.IsLaw u ∧ (∀ s, 0 ≤ u s) ∧ (∃ s, 0 < u s) ∧ ∀ s, s ∉ P → u s = 0

variable {N}

theorem dot_sub_smul (v u : S → ℝ) (ε : ℝ) (y : S → ℕ) :
    dot (fun s => v s - ε * u s) y = dot v y - ε * dot u y := by
  simp only [dot, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- The support of a nonnegative, nonincreasing linear function is a siphon. -/
theorem support_isSiphon {v : S → ℝ} (hv : ∀ s, 0 ≤ v s)
    (hd : ∀ r, dot v (N.tgt r) ≤ dot v (N.src r)) : N.IsSiphon {s | 0 < v s} := by
  rintro r ⟨s, hs, hst⟩
  by_contra hne
  push Not at hne
  have h0 : dot v (N.src r) = 0 := sum_eq_zero fun s' _ => by
    rcases (hv s').eq_or_lt with h | h
    · rw [← h, zero_mul]
    · rw [hne s' h, Nat.cast_zero, mul_zero]
  have h1 : 0 < dot v (N.tgt r) :=
    sum_pos' (fun s' _ => mul_nonneg (hv s') (Nat.cast_nonneg _))
      ⟨s, mem_univ s, mul_pos hs (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hst))⟩
  linarith [hd r]

theorem isLaw_of_nonincreasing (hc : N.NoCriticalSiphon) :
    ∀ (n : ℕ) (v : S → ℝ), (∀ s, 0 ≤ v s) → (∀ r, dot v (N.tgt r) ≤ dot v (N.src r)) →
      (univ.filter fun s => 0 < v s).card ≤ n → N.IsLaw v := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv _ hcard r
    have h0 : ∀ s, v s = 0 := fun s => by
      by_contra h
      have hm : s ∈ univ.filter fun s => 0 < v s :=
        mem_filter.mpr ⟨mem_univ s, lt_of_le_of_ne (hv s) (Ne.symm h)⟩
      exact absurd (card_pos.mpr ⟨s, hm⟩) (by omega)
    simp [dot, h0]
  | succ n ih =>
    intro v hv hd hcard
    by_cases hP : ({s | 0 < v s} : Set S).Nonempty
    · obtain ⟨u, hu, hu0, ⟨s₁, hs₁⟩, hsupp⟩ := hc _ hP (support_isSiphon hv hd)
      obtain ⟨s₀, hs₀, hmin⟩ := exists_min_image (univ.filter fun s => 0 < u s)
        (fun s => v s / u s) ⟨s₁, mem_filter.mpr ⟨mem_univ _, hs₁⟩⟩
      have hus₀ : 0 < u s₀ := (mem_filter.mp hs₀).2
      set ε := v s₀ / u s₀
      have hvu : ∀ s, 0 ≤ v s - ε * u s := fun s => by
        rcases (hu0 s).eq_or_lt with h | h
        · rw [← h, mul_zero, sub_zero]; exact hv s
        · have := hmin s (mem_filter.mpr ⟨mem_univ s, h⟩)
          rw [le_div_iff₀ h] at this
          linarith
      have hε : 0 ≤ ε := div_nonneg (hv s₀) hus₀.le
      have hlaw := ih (fun s => v s - ε * u s) hvu
        (fun r => by rw [dot_sub_smul, dot_sub_smul, hu r]; linarith [hd r]) (by
          have hlt : (univ.filter fun s => 0 < v s - ε * u s) ⊂ univ.filter fun s => 0 < v s := by
            refine (ssubset_iff_of_subset fun s hs => ?_).mpr ⟨s₀, ?_, ?_⟩
            · rw [mem_filter] at hs ⊢
              exact ⟨hs.1, by linarith [hs.2, mul_nonneg hε (hu0 s)]⟩
            · rw [mem_filter]
              refine ⟨mem_univ _, ?_⟩
              by_contra h
              exact hus₀.ne' (hsupp s₀ h)
            · rw [mem_filter]
              rintro ⟨_, h⟩
              rw [div_mul_cancel₀ _ hus₀.ne', sub_self] at h
              exact lt_irrefl _ h
          have := card_lt_card hlt
          omega)
      intro r
      have := hlaw r
      rw [dot_sub_smul, dot_sub_smul, hu r] at this
      linarith
    · have h0 : ∀ s, v s = 0 := fun s => by
        by_contra h
        exact hP ⟨s, lt_of_le_of_ne (hv s) (Ne.symm h)⟩
      intro r
      simp [dot, h0]

/-- **No drift.** In a conservative network (some strictly positive weight `m` is conserved)
without critical siphons, a linear function that no reaction decreases is conserved by every
reaction. -/
theorem no_drift (hc : N.NoCriticalSiphon) {m : S → ℝ} (hm : ∀ s, 0 < m s) (hml : N.IsLaw m)
    {w : S → ℝ} (hw : ∀ r, dot w (N.src r) ≤ dot w (N.tgt r)) : N.IsLaw w := by
  classical
  set C := ∑ s, |w s| / m s
  have hC : ∀ s, w s ≤ C * m s := fun s => by
    have : |w s| / m s ≤ C :=
      single_le_sum (f := fun s => |w s| / m s)
        (fun s _ => div_nonneg (abs_nonneg _) (hm s).le) (mem_univ s)
    rw [div_le_iff₀ (hm s)] at this
    exact (le_abs_self _).trans this
  have e : ∀ y, dot (fun s => C * m s - w s) y = C * dot m y - dot w y := fun y => by
    simp only [dot, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  have := isLaw_of_nonincreasing hc _ (fun s => C * m s - w s)
    (fun s => by linarith [hC s]) (fun r => by rw [e, e, hml r]; linarith [hw r]) le_rfl
  intro r
  have h := this r
  rw [e, e, hml r] at h
  linarith

end PhysChem.Network
