import PhysChem.Stability
import PhysChem.Siphon
import PhysChem.Existence

/-!
# The global attractor conjecture without critical siphons

* `exists_lower_bound`: in a network without critical siphons, every bounded positive trajectory stays away
  from zero concentrations (persistence; Angeli, De Leenheer and Sontag).
* `ComplexBalanced.globally_attractive`: hence, if there is a complex-balanced equilibrium `c > 0` and no
  critical siphon, every positive trajectory in the class of `c` converges to `c`.
* `DeficiencyZero.globally_attractive`: for weakly reversible networks of deficiency zero without critical
  siphons, every positive trajectory converges to an equilibrium, for all positive rate constants.

For networks with critical siphons this is the open part of the conjecture (task L1).
-/

namespace PhysChem.Network

open Finset Real Set Filter Topology

variable {S R : Type*} [Fintype S] [Fintype R] {N : Network S R}

theorem mono_nonneg {y : S → ℝ} (hy : ∀ s, 0 ≤ y s) (z : S → ℕ) : 0 ≤ mono y z :=
  prod_nonneg fun s _ => pow_nonneg (hy s) _

/-- At a state where the species of `Z` are absent, a reaction that produces `s ∈ Z` from species outside
`Z` makes `s` appear. -/
theorem rhs_pos_of_not_siphon (hk : ∀ r, 0 < N.k r) {y : S → ℝ} (hy : ∀ s, 0 ≤ y s)
    (h : ¬ N.IsSiphon {s | y s = 0}) : ∃ s, y s = 0 ∧ 0 < N.rhs y s := by
  simp only [IsSiphon, not_forall] at h
  obtain ⟨r, ⟨s, hs, hst⟩, hsrc⟩ := h
  push Not at hsrc
  have hs0 : y s = 0 := hs
  refine ⟨s, hs0, sum_pos' (fun r' _ => ?_) ⟨r, mem_univ r, ?_⟩⟩
  · by_cases h0 : N.src r' s = 0
    · rw [h0, Nat.cast_zero, sub_zero]
      exact mul_nonneg (mul_nonneg (N.k_nonneg _) (mono_nonneg hy _)) (Nat.cast_nonneg _)
    · have : N.flux y r' = 0 := by
        rw [flux, mono, prod_eq_zero (mem_univ s) (by rw [hs0, zero_pow h0]), mul_zero]
      rw [this, zero_mul]
  · have h0 : N.src r s = 0 := hsrc s hs
    rw [h0, Nat.cast_zero, sub_zero]
    refine mul_pos (mul_pos (hk r) (prod_pos fun s' _ => ?_)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hst))
    rcases (hy s').eq_or_lt with h1 | h1
    · rw [hsrc s' h1.symm, pow_zero]; exact one_pos
    · exact pow_pos h1 _

/-- The set of species that vanish at a limit point of a bounded trajectory is a siphon. -/
theorem limit_isSiphon (hk : ∀ r, 0 < N.k r) {x : ℝ → S → ℝ} (hx : N.IsSolution x) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → ∀ s, x t s ≤ B) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) {y : S → ℝ}
    (hy : Tendsto (fun n => x (τ n)) atTop (𝓝 y)) : N.IsSiphon {s | y s = 0} := by
  have hτ0 : ∀ᶠ n in atTop, 0 ≤ τ n := hτ.eventually_ge_atTop 0
  have hy0 : ∀ s, 0 ≤ y s := fun s => ge_of_tendsto (tendsto_pi_nhds.mp hy s)
    (hτ0.mono fun n hn => (hx.pos _ hn s).le)
  by_contra hcon
  obtain ⟨s, hs, hpos⟩ := rhs_pos_of_not_siphon hk hy0 hcon
  -- near `y` the species `s` is produced at rate at least `d`
  set d := N.rhs y s / 2 with hd
  have hd0 : 0 < d := half_pos hpos
  have hc : Continuous fun z => N.rhs z s := (continuous_apply s).comp rhs_contDiff.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually_const_lt (show d < N.rhs y s by rw [hd]; linarith))
  -- the speed is bounded
  let P : Set (S → ℝ) := Set.pi univ fun _ => Icc 0 B
  have hPc : IsCompact P := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨L, hL⟩ := hPc.exists_bound_of_continuousOn (f := N.rhs) rhs_contDiff.continuous.continuousOn
  have hmem : ∀ t, 0 ≤ t → x t ∈ P := fun t ht s _ => ⟨(hx.pos t ht s).le, hB t ht s⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ (hmem 0 le_rfl))
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt x (N.rhs (x t)) t := fun t ht => hasDerivAt_pi.mpr (hx.deriv t ht)
  set δ := ρ / (2 * (L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hlip : ∀ a b, 0 ≤ a → a ≤ b → dist (x a) (x b) ≤ L * (b - a) := fun a b ha hab => by
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x) (f' := fun t => N.rhs (x t)) (C := L)
      (fun t ht => (hderiv t ht).hasDerivWithinAt) (fun t ht => hL _ (hmem t ht)) ha (ha.trans hab)
    rw [dist_comm, dist_eq_norm]
    rwa [Real.norm_of_nonneg (by linarith : 0 ≤ b - a)] at this
  have h1 : ∀ᶠ n in atTop, dist (x (τ n)) y < ρ / 2 := (Metric.tendsto_nhds.mp hy) _ (half_pos hρ)
  have h2 : ∀ᶠ n in atTop, x (τ n) s < d * δ := by
    have := tendsto_pi_nhds.mp hy s
    rw [hs] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and (hτ.eventually_ge_atTop δ))).exists
  have hT : 0 ≤ τ n - δ := by linarith
  have hnear : ∀ t ∈ Icc (τ n - δ) (τ n), d < N.rhs (x t) s := fun t ht => by
    refine hball ?_
    have h3 := hlip t (τ n) (hT.trans ht.1) ht.2
    have h4 : L * (τ n - t) ≤ ρ / 2 := by
      have h5 : L * (τ n - t) ≤ (L + 1) * δ :=
        mul_le_mul (by linarith) (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
      have h6 : (L + 1) * δ = ρ / 2 := by rw [hδ]; field_simp
      linarith
    linarith [dist_triangle (x t) (x (τ n)) y]
  have hmono : MonotoneOn (fun t => x t s - d * t) (Icc (τ n - δ) (τ n)) := by
    have hD : ∀ t ∈ Icc (τ n - δ) (τ n), HasDerivAt (fun t => x t s - d * t) (N.rhs (x t) s - d * 1) t :=
      fun t ht => (hx.deriv t (hT.trans ht.1) s).sub ((hasDerivAt_id t).const_mul d)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hD t (interior_subset ht)).deriv]
    linarith [hnear t (interior_subset ht)]
  have h7 := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : τ n - δ ≤ τ n)
  simp only at h7
  linarith [hx.pos _ hT s]

/-- **Persistence.** Without critical siphons a bounded positive trajectory stays away from zero. -/
theorem exists_lower_bound (hk : ∀ r, 0 < N.k r) (hN : N.NoCriticalSiphon) {x : ℝ → S → ℝ}
    (hx : N.IsSolution x) {B : ℝ} (hB : ∀ t, 0 ≤ t → ∀ s, x t s ≤ B) :
    ∃ m > 0, ∀ t, 0 ≤ t → ∀ s, m ≤ x t s := by
  by_contra hcon
  push Not at hcon
  choose τ hτ0 σ hσ using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcts : ∀ s, ContinuousOn (fun t => x t s) (Ici 0) := fun s t ht =>
    (hx.deriv t ht s).continuousAt.continuousWithinAt
  -- the times go to infinity
  have hτ : Tendsto τ atTop atTop := by
    refine tendsto_atTop.mpr fun T => ?_
    have hpos : ∃ m > 0, ∀ t ∈ Icc 0 (max T 0), ∀ s, m ≤ x t s := by
      have h1 : ∀ s, ∃ m > 0, ∀ t ∈ Icc 0 (max T 0), m ≤ x t s := fun s => by
        obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, le_max_right T 0⟩
          ((hcts s).mono Icc_subset_Ici_self)
        exact ⟨x t₀ s, hx.pos _ ht₀.1 s, fun t ht => hmin ht⟩
      choose m hm hm' using h1
      rcases isEmpty_or_nonempty S with h | h
      · exact ⟨1, one_pos, fun _ _ s => h.elim s⟩
      · obtain ⟨s₀, h₀⟩ := Finite.exists_min m
        exact ⟨m s₀, hm s₀, fun t ht s => (h₀ s).trans (hm' s t ht)⟩
    obtain ⟨m, hm, hm'⟩ := hpos
    filter_upwards [hlim.eventually_lt_const hm] with n hn
    by_contra h
    have := hm' (τ n) ⟨hτ0 n, (not_le.mp h).le.trans (le_max_left _ _)⟩ (σ n)
    linarith [hσ n]
  -- a limit point
  let P : Set (S → ℝ) := Set.pi univ fun _ => Icc 0 B
  have hPc : IsCompact P := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨y, hy, φ, hφ, hyl⟩ := hPc.tendsto_subseq (x := fun n => x (τ n)) fun n s _ =>
    ⟨(hx.pos _ (hτ0 n) s).le, hB _ (hτ0 n) s⟩
  have hsi := limit_isSiphon hk hx hB (hτ.comp hφ.tendsto_atTop) hyl
  -- some species vanishes there
  have hne : ({s | y s = 0} : Set S).Nonempty := by
    obtain ⟨s, hs⟩ : ∃ s, ∃ᶠ n in atTop, σ (φ n) = s := by
      by_contra h
      push Not at h
      have h1 : ∀ᶠ n in atTop, ∀ s, σ (φ n) ≠ s := eventually_all.mpr fun s => by
        simpa [Filter.Frequently] using h s
      obtain ⟨n, hn⟩ := h1.exists
      exact hn _ rfl
    refine ⟨s, le_antisymm ?_ (hy s trivial).1⟩
    by_contra h
    push Not at h
    have h2 := (tendsto_pi_nhds.mp hyl s).eventually_const_lt (half_lt_self h)
    have h3 := (hlim.comp hφ.tendsto_atTop).eventually_lt_const (half_pos h)
    obtain ⟨n, hn, hn2, hn3⟩ := (hs.and_eventually (h2.and h3)).exists
    have := hσ (φ n)
    rw [hn] at this
    simp only [Function.comp_apply] at hn2 hn3
    linarith
  obtain ⟨u, hu, hu0, ⟨s₁, hs₁⟩, hsupp⟩ := hN _ hne hsi
  have h4 : Tendsto (fun n => ∑ s, u s * x (τ (φ n)) s) atTop (𝓝 (∑ s, u s * y s)) :=
    tendsto_finsetSum _ fun s _ => (tendsto_pi_nhds.mp hyl s).const_mul (u s)
  have h5 : ∑ s, u s * y s = 0 := sum_eq_zero fun s _ => by
    by_cases h : y s = 0
    · rw [h, mul_zero]
    · rw [hsupp s h, zero_mul]
  have h6 : ∀ n, ∑ s, u s * x (τ (φ n)) s = ∑ s, u s * x 0 s := fun n => conserved hx u hu (hτ0 _)
  simp only [h6, h5] at h4
  have h7 := tendsto_nhds_unique h4 tendsto_const_nhds
  have h8 : 0 < ∑ s, u s * x 0 s := sum_pos' (fun s _ => mul_nonneg (hu0 s) (hx.pos 0 le_rfl s).le)
    ⟨s₁, mem_univ _, mul_pos hs₁ (hx.pos 0 le_rfl s₁)⟩
  linarith

/-- **Global attractor theorem without critical siphons.** -/
theorem ComplexBalanced.globally_attractive {c : S → ℝ} (hk : ∀ r, 0 < N.k r) (hN : N.NoCriticalSiphon)
    (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s) {x : ℝ → S → ℝ} (hx : N.IsSolution x)
    (hl : ∀ w, N.IsLaw w → ∑ s, w s * x 0 s = ∑ s, w s * c s) : Tendsto x atTop (𝓝 c) := by
  obtain ⟨m, hm, h⟩ := exists_lower_bound hk hN hx fun t ht s =>
    le_of_freeEnergy_le hc (hx.pos t ht) (freeEnergy_antitone hb hc hx self_mem_Ici ht ht) s
  exact hb.tendsto_of_persistent hk hc hx hl hm h

/-- **Deficiency zero, global version.** In a weakly reversible network of deficiency zero without critical
siphons, for any positive rate constants, every positive trajectory converges to a positive equilibrium. -/
theorem DeficiencyZero.globally_attractive (hδ : N.DeficiencyZero) (hw : N.WeaklyReversible)
    (hk : ∀ r, 0 < N.k r) (hN : N.NoCriticalSiphon) {x : ℝ → S → ℝ} (hx : N.IsSolution x) :
    ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.rhs c = 0 ∧ Tendsto x atTop (𝓝 c) := by
  obtain ⟨c₀, hc₀, hb₀⟩ := hδ.exists_complexBalanced hw hk
  obtain ⟨c, hc, ⟨a, ha⟩, horth⟩ := birch (fun r s => (N.tgt r s : ℝ) - N.src r s) hc₀ (hx.pos 0 le_rfl)
  have hb : N.ComplexBalanced c := hb₀.transfer hc₀ hc fun r => by
    have := horth r
    simp only [mul_sub, sum_sub_distrib] at this
    exact sub_eq_zero.mp this
  refine ⟨c, hc, hb.rhs_eq_zero, hb.globally_attractive hk hN hc hx fun w hw => ?_⟩
  have h1 : ∀ r, ∑ s, w s * ((N.tgt r s : ℝ) - N.src r s) = 0 := fun r => by
    have := hw r
    simp only [dot] at this
    simp only [mul_sub, sum_sub_distrib]; linarith
  refine (sub_eq_zero.mp ?_).symm
  rw [← sum_sub_distrib]
  calc _ = ∑ s, ∑ r, a r * (w s * ((N.tgt r s : ℝ) - N.src r s)) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sub, ha, mul_sum]; exact sum_congr rfl fun r _ => by ring
    _ = 0 := by
        rw [sum_comm]; exact sum_eq_zero fun r _ => by rw [← mul_sum, h1, mul_zero]

end PhysChem.Network
