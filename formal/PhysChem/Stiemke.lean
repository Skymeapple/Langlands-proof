import PhysChem.Siphon
import PhysChem.DeficiencyZero

/-!
# Stiemke's lemma, and "consistent" networks

With it, the survivor of the automatic loop is proved in its original form:
conservative and no critical siphon implies consistent.
-/

namespace PhysChem

open Finset

variable {S R : Type*} [Fintype S] [Fintype R]

/-- **Stiemke's lemma.** Either some linear functional is nonnegative on all the vectors `v r` and
positive on one of them, or a strictly positive combination of the vectors vanishes. -/
theorem stiemke (v : R → S → ℝ)
    (h : ∀ w : S → ℝ, (∀ r, 0 ≤ ∑ s, w s * v r s) → ∀ r, ∑ s, w s * v r s = 0) :
    ∃ a : R → ℝ, (∀ r, 0 < a r) ∧ ∀ s, ∑ r, a r * v r s = 0 := by
  classical
  let L : (R → ℝ) →ₗ[ℝ] (S → ℝ) := Fintype.linearCombination ℝ v
  have hL : ∀ a s, L a s = ∑ r, a r * v r s := fun a s => by
    simp [L, Fintype.linearCombination_apply]
  let O : Set (R → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hOc : Convex ℝ O := convex_pi fun _ _ => convex_Ioi 0
  let L' := L.rangeRestrict
  have hopen : IsOpen (L' '' O) :=
    (L'.isOpenMap_of_finiteDimensional L.surjective_rangeRestrict) O hO
  by_cases h0 : (0 : LinearMap.range L) ∈ L' '' O
  · obtain ⟨a, ha, ha0⟩ := h0
    refine ⟨a, fun r => ha r (Set.mem_univ r), fun s => ?_⟩
    rw [← hL]
    exact congrFun (congrArg Subtype.val ha0) s
  · exfalso
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (hOc.linear_image L') hopen h0
    rw [map_zero] at hf
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (f : LinearMap.range L →ₗ[ℝ] ℝ)
    have hgL : ∀ a, g (L a) = f (L' a) := fun a => LinearMap.congr_fun hg (L' a)
    have hneg : ∀ a : R → ℝ, (∀ r, 0 < a r) → g (L a) < 0 := fun a ha => by
      rw [hgL]; exact hf _ ⟨a, fun r _ => ha r, rfl⟩
    have hgs : ∀ x : S → ℝ, g x = ∑ s, g (Pi.single s 1) * x s := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [show (Pi.single s (x s) : S → ℝ) = x s • Pi.single s 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    have hLs : ∀ r, L (Pi.single r 1) = v r := fun r => by
      funext s; rw [hL, sum_eq_single r] <;> simp +contextual [Pi.single_apply]
    have hle : ∀ r, g (v r) ≤ 0 := fun r => by
      by_contra hpos
      push Not at hpos
      have h1 := hneg (fun _ => 1) fun _ => one_pos
      set d := g (L fun _ => 1)
      have hε : 0 < g (v r) / -d := div_pos hpos (neg_pos.mpr h1)
      have h2 := hneg (Pi.single r 1 + (g (v r) / -d) • fun _ => 1) fun r' => by
        have : (0 : ℝ) ≤ (Pi.single r 1 : R → ℝ) r' := by
          rw [Pi.single_apply]; split_ifs <;> norm_num
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        linarith
      rw [map_add, map_smul, map_add, map_smul, hLs, smul_eq_mul] at h2
      have : g (v r) / -d * d = -g (v r) := by field_simp [h1.ne]
      change g (v r) + g (v r) / -d * d < 0 at h2
      linarith
    have hz : ∀ r, g (v r) = 0 := fun r => by
      have := h (fun s => -g (Pi.single s 1)) (fun r => by
        have := hle r
        rw [hgs] at this
        simp only [neg_mul, sum_neg_distrib]
        linarith) r
      simp only [neg_mul, sum_neg_distrib, neg_eq_zero] at this
      rw [hgs, this]
    have h1 := hneg (fun _ => 1) fun _ => one_pos
    have : L (fun _ => 1) = ∑ r, v r := by funext s; rw [hL]; simp
    rw [this, map_sum, sum_eq_zero fun r _ => hz r] at h1
    exact lt_irrefl _ h1

namespace Network

variable (N : Network S R)

/-- A strictly positive flux vector balances every species. -/
def Consistent : Prop := ∃ a : R → ℝ, (∀ r, 0 < a r) ∧ N.BalancesSpecies a

variable {N}

/-- **Conservative and no critical siphon implies consistent.** -/
theorem consistent_of_noCriticalSiphon (hc : N.NoCriticalSiphon) {m : S → ℝ}
    (hm : ∀ s, 0 < m s) (hml : N.IsLaw m) : N.Consistent := by
  have e : ∀ (w : S → ℝ) r, ∑ s, w s * ((N.tgt r s : ℝ) - N.src r s) =
      dot w (N.tgt r) - dot w (N.src r) := fun w r => by
    simp only [dot, mul_sub, sum_sub_distrib]
  obtain ⟨a, ha, h⟩ := stiemke (fun r s => (N.tgt r s : ℝ) - N.src r s) fun w hw r => by
    rw [e, no_drift hc hm hml (fun r => by have := hw r; rw [e] at this; linarith) r, sub_self]
  exact ⟨a, ha, h⟩

/-- Consistent and deficiency zero implies weakly reversible (also found by the loop). -/
theorem weaklyReversible_of_consistent (h : N.Consistent) (hδ : N.DeficiencyZero) :
    N.WeaklyReversible := by
  obtain ⟨a, ha, hb⟩ := h
  exact weaklyReversible_of_circulation ha (hδ a hb)

end Network
end PhysChem
