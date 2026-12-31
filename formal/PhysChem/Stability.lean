import PhysChem.Trajectories

/-!
# Local asymptotic stability of complex-balanced equilibria

Let `c > 0` be complex balanced and all rate constants positive.

* `ComplexBalanced.exists_solution`: every positive state has a trajectory for all `t ≥ 0`.
* `ComplexBalanced.stable`: trajectories that start near `c` stay near `c`.
* `ComplexBalanced.tendsto_of_persistent`: a trajectory in the class of `c` that stays away from
  zero concentrations converges to `c`.
* `ComplexBalanced.locally_attractive`: hence trajectories that start near `c` in its class converge
  to `c`. That *every* positive trajectory in the class does is the global attractor conjecture.
-/

namespace PhysChem.Network

open Finset Real Set Filter Topology

variable {S R : Type*} [Fintype S] [Fintype R] {N : Network S R}

/-! ## The free energy controls the distance to `c` -/

theorem sq_sqrt_sub_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    (√x - √c) ^ 2 ≤ x * (log x - log c) - x + c := by
  have hu := sqrt_pos.mpr hx
  have hv := sqrt_pos.mpr hc
  have h1 : log x = 2 * log √x := by rw [log_sqrt hx.le]; ring
  have h2 : log c = 2 * log √c := by rw [log_sqrt hc.le]; ring
  have h3 := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at h3
  have h4 : √x ^ 2 = x := sq_sqrt hx.le
  have h5 : √c ^ 2 = c := sq_sqrt hc.le
  have h6 : √x ^ 2 * (1 - √c / √x) = √x ^ 2 - √x * √c := by field_simp
  have h7 := mul_le_mul_of_nonneg_left (show 1 - √c / √x ≤ log √x - log √c by linarith)
    (sq_nonneg √x)
  rw [h6, h4] at h7
  rw [h1, h2]
  nlinarith

theorem sq_sqrt_sub_le_freeEnergy {c x : S → ℝ} (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) (s : S) :
    (√(x s) - √(c s)) ^ 2 ≤ freeEnergy c x :=
  (sq_sqrt_sub_le (hx s) (hc s)).trans <|
    single_le_sum (f := fun s => x s * (log (x s) - log (c s)) - x s + c s)
      (fun s _ => (sq_nonneg _).trans (sq_sqrt_sub_le (hx s) (hc s))) (mem_univ s)

theorem freeEnergy_nonneg {c x : S → ℝ} (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) :
    0 ≤ freeEnergy c x :=
  sum_nonneg fun s _ => (sq_nonneg _).trans (sq_sqrt_sub_le (hx s) (hc s))

theorem freeEnergy_self (c : S → ℝ) : freeEnergy c c = 0 := by simp [freeEnergy]

theorem le_of_freeEnergy_le {c x : S → ℝ} (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) {g : ℝ}
    (h : freeEnergy c x ≤ g) (s : S) : x s ≤ ∑ t, (√(c t) + √g) ^ 2 := by
  have h1 := abs_le_sqrt ((sq_sqrt_sub_le_freeEnergy hc hx s).trans h)
  have h2 : √(x s) ≤ √(c s) + √g := by linarith [(abs_le.mp h1).2]
  calc x s = √(x s) ^ 2 := (sq_sqrt (hx s).le).symm
    _ ≤ (√(c s) + √g) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
    _ ≤ _ := single_le_sum (f := fun t => (√(c t) + √g) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s)

/-- Small free energy means close to `c`. -/
theorem exists_freeEnergy_lt {c : S → ℝ} (hc : ∀ s, 0 < c s) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x : S → ℝ, (∀ s, 0 < x s) → freeEnergy c x < η → dist x c < ε := by
  set C := ∑ s, 2 * √(c s)
  have hC : 0 ≤ C := sum_nonneg fun s _ => by positivity
  set q := min 1 (ε / (2 * (C + 1)))
  have hq : 0 < q := lt_min one_pos (by positivity)
  refine ⟨q ^ 2, by positivity, fun x hx h => (dist_pi_lt_iff hε).mpr fun s => ?_⟩
  have h1 : |√(x s) - √(c s)| ≤ q :=
    abs_le_of_sq_le_sq ((sq_sqrt_sub_le_freeEnergy hc hx s).trans h.le) hq.le
  have h2 : x s - c s = (√(x s) - √(c s)) * (√(x s) + √(c s)) := by
    nlinarith [sq_sqrt (hx s).le, sq_sqrt (hc s).le]
  have h3 : √(x s) + √(c s) ≤ C + 1 := by
    have : 2 * √(c s) ≤ C :=
      single_le_sum (f := fun s => 2 * √(c s)) (fun s _ => by positivity) (mem_univ s)
    linarith [(abs_le.mp h1).2, min_le_left 1 (ε / (2 * (C + 1)))]
  rw [Real.dist_eq, h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(x s) + √(c s))]
  calc _ ≤ q * (C + 1) := mul_le_mul h1 h3 (by positivity) hq.le
    _ ≤ ε / (2 * (C + 1)) * (C + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

theorem freeEnergy_hasDerivAt (c : S → ℝ) {x : ℝ → S → ℝ} {v : S → ℝ} {t : ℝ}
    (hp : ∀ s, 0 < x t s) (hd : ∀ s, HasDerivAt (fun τ => x τ s) (v s) t) :
    HasDerivAt (fun t => freeEnergy c (x t)) (∑ s, (log (x t s) - log (c s)) * v s) t := by
  unfold freeEnergy
  refine HasDerivAt.fun_sum fun s _ => ?_
  have hp := (hp s).ne'
  convert (((hd s).mul (((hd s).log hp).sub_const (log (c s)))).sub (hd s)).add_const (c s) using 1
  field_simp
  ring

theorem continuousOn_freeEnergy (c : S → ℝ) :
    ContinuousOn (freeEnergy c) {x : S → ℝ | ∀ s, 0 < x s} := by
  unfold freeEnergy
  refine continuousOn_finsetSum _ fun s _ => ?_
  have h : ContinuousOn (fun x : S → ℝ => x s) {x : S → ℝ | ∀ s, 0 < x s} :=
    (continuous_apply s).continuousOn
  exact ((h.mul ((h.log fun x hx => (hx s).ne').sub continuousOn_const)).sub h).add
    continuousOn_const

/-! ## Trajectories exist for all time -/

/-- For a network with a complex-balanced equilibrium, conservative or not, every positive state has
a trajectory that is positive for all `t ≥ 0`. -/
theorem ComplexBalanced.exists_solution {c x₀ : S → ℝ} (hb : N.ComplexBalanced c)
    (hc : ∀ s, 0 < c s) (h0 : ∀ s, 0 < x₀ s) : ∃ x : ℝ → S → ℝ, x 0 = x₀ ∧ N.IsSolution x := by
  set M := ∑ t, (√(c t) + √(freeEnergy c x₀)) ^ 2 + 1
  have hM : 0 ≤ M := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  obtain ⟨⟨K, hK⟩, L, hL⟩ := N.clipped_lipschitz_bounded hM
  obtain ⟨x, hx0, hx⟩ := exists_global_solution hK hL x₀
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s := fun t ht s =>
    clipped_pos hM (by rw [hx0]; exact h0) hx ht s
  have hcont : ∀ s, Continuous fun t => x t s := fun s =>
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pi.mp (hx t) s).continuousAt
  have hun : ∀ t, 0 ≤ t → (∀ s, x t s ≤ M) → ∀ s, HasDerivAt (fun τ => x τ s) (N.rhs (x t) s) t := by
    intro t ht hle s
    have h := hasDerivAt_pi.mp (hx t) s
    rwa [clip_eq (fun s => (hpos t ht s).le) hle] at h
  have hlt : ∀ t, 0 ≤ t → ∀ s, x t s < M := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, s, hs⟩ := hcon
    have hZ : IsCompact (Icc 0 T ∩ ⋃ s, {t | M ≤ x t s}) :=
      isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun s =>
        isClosed_le continuous_const (hcont s))
    obtain ⟨t₁, ⟨⟨h1, h1T⟩, h2⟩, hmin⟩ := hZ.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, mem_iUnion.mpr ⟨s, hs⟩⟩
    obtain ⟨u, hu⟩ := mem_iUnion.mp h2
    have hbelow : ∀ t ∈ Ioo 0 t₁, ∀ s, x t s ≤ M := by
      intro t ht s
      by_contra h
      have := hmin ⟨⟨ht.1.le, ht.2.le.trans h1T⟩, mem_iUnion.mpr ⟨s, (not_le.mp h).le⟩⟩
      linarith [ht.2]
    have hanti : AntitoneOn (fun t => freeEnergy c (x t)) (Icc 0 t₁) := by
      have hd := fun t (ht : 0 ≤ t) => freeEnergy_hasDerivAt c (hpos t ht)
        (hasDerivAt_pi.mp (hx t))
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
        (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(freeEnergy_hasDerivAt c (hpos t ht.1.le) (hun t ht.1.le (hbelow t ht))).deriv]
      exact dissipation_nonpos hb hc (hpos t ht.1.le)
    have h3 := hanti ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
    simp only [hx0] at h3
    have h4 := le_of_freeEnergy_le hc (hpos t₁ h1) h3 u
    have hu : M ≤ x t₁ u := hu
    linarith
  exact ⟨x, hx0, hpos, fun t ht => hun t ht fun s => (hlt t ht s).le⟩

/-! ## Stability -/

/-- **Lyapunov stability**, for perturbations in any direction. -/
theorem ComplexBalanced.stable {c : S → ℝ} (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x, N.IsSolution x → dist (x 0) c < δ →
      ∀ t, 0 ≤ t → dist (x t) c < ε := by
  obtain ⟨η, hη, h⟩ := exists_freeEnergy_lt hc hε
  have hopen : {x : S → ℝ | ∀ s, 0 < x s} ∈ 𝓝 c := by
    have := set_pi_mem_nhds (Set.finite_univ (α := S)) fun s _ => Ioi_mem_nhds (hc s)
    simpa [Set.pi, ofPred_forall] using this
  have hcont := (continuousOn_freeEnergy c).continuousAt hopen
  have hev : ∀ᶠ y in 𝓝 c, freeEnergy c y < η :=
    hcont.eventually_lt continuousAt_const (by rw [freeEnergy_self]; exact hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun x hx h0 t ht => h _ (hx.pos t ht)
    ((freeEnergy_antitone hb hc hx self_mem_Ici ht ht).trans_lt (hball h0))⟩

/-- Without dissipation, a state with the same conserved quantities as `c` is `c`. -/
theorem ComplexBalanced.eq_of_dissipation_zero {c x : S → ℝ} (hk : ∀ r, 0 < N.k r)
    (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s)
    (hl : ∀ w, N.IsLaw w → ∑ s, w s * x s = ∑ s, w s * c s)
    (h0 : ∑ s, (log (x s) - log (c s)) * N.rhs x s = 0) : x = c := by
  have h1 := hl _ (dot_eq_of_dissipation_zero hk hb hc hx h0)
  have h2 : ∑ s, (x s - c s) * (log (x s) - log (c s)) = 0 := by
    rw [← sub_eq_zero, ← sum_sub_distrib] at h1
    rw [← h1]; exact sum_congr rfl fun s _ => by ring
  have h3 := (sum_eq_zero_iff_of_nonneg fun s _ => sub_mul_log_nonneg (hx s) (hc s)).mp h2
  funext s
  rcases mul_eq_zero.mp (h3 s (mem_univ s)) with h | h
  · linarith
  · exact log_injOn_pos (hx s) (hc s) (by linarith)

/-- **Persistence implies convergence.** -/
theorem ComplexBalanced.tendsto_of_persistent {c : S → ℝ} (hk : ∀ r, 0 < N.k r)
    (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s) {x : ℝ → S → ℝ} (hx : N.IsSolution x)
    (hl : ∀ w, N.IsLaw w → ∑ s, w s * x 0 s = ∑ s, w s * c s) {m : ℝ} (hm : 0 < m)
    (hpers : ∀ t, 0 ≤ t → ∀ s, m ≤ x t s) : Tendsto x atTop (𝓝 c) := by
  have hanti := freeEnergy_antitone hb hc hx
  -- the free energy becomes arbitrarily small
  have small : ∀ η > 0, ∃ T, 0 ≤ T ∧ freeEnergy c (x T) < η := by
    intro η hη
    by_contra hcon
    push Not at hcon
    set B := ∑ t, (√(c t) + √(freeEnergy c (x 0))) ^ 2
    let P : Set (S → ℝ) := Set.pi univ fun _ => Icc m B
    have hP : ∀ y ∈ P, ∀ s, 0 < y s := fun y hy s => hm.trans_le (hy s trivial).1
    have hPc : IsCompact P := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : P ⊆ {y | ∀ s, 0 < y s} := hP
    let Q : Set (S → ℝ) := (P ∩ freeEnergy c ⁻¹' Ici η) ∩
      ⋂ w : {w : S → ℝ // N.IsLaw w}, {y | ∑ s, w.1 s * y s = ∑ s, w.1 s * c s}
    have hQ : IsCompact Q := by
      refine IsCompact.inter_right ?_ (isClosed_iInter fun w => isClosed_eq (by fun_prop)
        continuous_const)
      exact hPc.of_isClosed_subset
        (((continuousOn_freeEnergy c).mono hsub).preimage_isClosed_of_isClosed hPc.isClosed
          isClosed_Ici) inter_subset_left
    have hmem : ∀ t, 0 ≤ t → x t ∈ Q := fun t ht =>
      ⟨⟨fun s _ => ⟨hpers t ht s, le_of_freeEnergy_le hc (hx.pos t ht)
        (hanti self_mem_Ici ht ht) s⟩, hcon t ht⟩,
        mem_iInter.mpr fun w => (conserved hx w.1 w.2 ht).trans (hl w.1 w.2)⟩
    have hDc : ContinuousOn (fun y => ∑ s, (log (y s) - log (c s)) * N.rhs y s) Q := by
      refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul (ContinuousOn.sub ?_
        continuousOn_const) ((continuous_apply s).comp rhs_contDiff.continuous).continuousOn
      exact (continuous_apply s).continuousOn.log fun y hy => (hP y hy.1.1 s).ne'
    obtain ⟨y, hy, hmax⟩ := hQ.exists_isMaxOn ⟨x 0, hmem 0 le_rfl⟩ hDc
    set d := ∑ s, (log (y s) - log (c s)) * N.rhs y s
    have hd : d < 0 := by
      refine lt_of_le_of_ne (dissipation_nonpos hb hc (hP y hy.1.1)) fun h => ?_
      have hyc := hb.eq_of_dissipation_zero hk hc (hP y hy.1.1)
        (fun w hw => mem_iInter.mp hy.2 ⟨w, hw⟩) h
      have h1 : η ≤ freeEnergy c y := hy.1.2
      rw [hyc, freeEnergy_self] at h1
      linarith
    -- so it would decrease at rate at least `-d` for ever
    have hdec : AntitoneOn (fun t => freeEnergy c (x t) - d * t) (Ici 0) := by
      have hD : ∀ t, 0 ≤ t → HasDerivAt (fun t => freeEnergy c (x t) - d * t)
          (∑ s, (log (x t s) - log (c s)) * N.rhs (x t) s - d * 1) t := fun t ht =>
        (freeEnergy_hasDerivAt c (hx.pos t ht) (hx.deriv t ht)).sub
          ((hasDerivAt_id t).const_mul d)
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [(hD t (interior_subset ht)).deriv]
      have := hmax (hmem t (interior_subset ht))
      simp only [mem_ofPred_eq] at this
      linarith
    have hG := freeEnergy_nonneg hc (hx.pos 0 le_rfl)
    have hT : 0 ≤ (freeEnergy c (x 0) + 1) / -d := div_nonneg (by linarith) (by linarith)
    have h1 := hdec self_mem_Ici hT hT
    have h2 : d * ((freeEnergy c (x 0) + 1) / -d) = -(freeEnergy c (x 0) + 1) := by
      field_simp [hd.ne]
    simp only [h2, mul_zero, sub_zero] at h1
    linarith [freeEnergy_nonneg hc (hx.pos _ hT)]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨η, hη, h⟩ := exists_freeEnergy_lt hc hε
  obtain ⟨T, hT, hT'⟩ := small η hη
  exact ⟨T, fun t ht => h _ (hx.pos t (hT.trans ht))
    ((hanti hT (hT.trans ht) ht).trans_lt hT')⟩

/-- **Local attraction.** Trajectories that start close to `c` in its stoichiometric class (`x 0 - c`
in the span of the reaction vectors) converge to `c`. -/
theorem ComplexBalanced.locally_attractive {c : S → ℝ} (hk : ∀ r, 0 < N.k r)
    (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s) :
    ∃ δ > 0, ∀ x, N.IsSolution x → dist (x 0) c < δ →
      (∃ a : R → ℝ, ∀ s, x 0 s - c s = ∑ r, a r * ((N.tgt r s : ℝ) - N.src r s)) →
      Tendsto x atTop (𝓝 c) := by
  obtain ⟨m, hm, hmc⟩ : ∃ m > 0, ∀ s, 2 * m ≤ c s := by
    rcases isEmpty_or_nonempty S with h | h
    · exact ⟨1, one_pos, fun s => h.elim s⟩
    · obtain ⟨s₀, h₀⟩ := Finite.exists_min c
      exact ⟨c s₀ / 2, half_pos (hc s₀), fun s => by linarith [h₀ s]⟩
  obtain ⟨δ, hδ, h⟩ := hb.stable hc hm
  refine ⟨δ, hδ, fun x hx h0 ⟨a, ha⟩ => hb.tendsto_of_persistent hk hc hx ?_ hm ?_⟩
  · intro w hw
    have h1 : ∀ r, ∑ s, w s * ((N.tgt r s : ℝ) - N.src r s) = 0 := fun r => by
      have := hw r
      simp only [dot] at this
      simp only [mul_sub, sum_sub_distrib]; linarith
    rw [← sub_eq_zero, ← sum_sub_distrib]
    calc _ = ∑ s, ∑ r, a r * (w s * ((N.tgt r s : ℝ) - N.src r s)) := by
          refine sum_congr rfl fun s _ => ?_
          rw [← mul_sub, ha, mul_sum]; exact sum_congr rfl fun r _ => by ring
      _ = 0 := by
          rw [sum_comm]; exact sum_eq_zero fun r _ => by rw [← mul_sum, h1, mul_zero]
  · intro t ht s
    have h1 := (dist_le_pi_dist (x t) c s).trans_lt (h x hx h0 t ht)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1, hmc s]

end PhysChem.Network
