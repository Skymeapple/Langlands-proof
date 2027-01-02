import Mathlib

/-!
# Independent particles conditioned on an exclusion

`N` independent particles with law `P`, conditioned on no pair being in a symmetric relation `B` whose sections
have probability at most `δ`.

* `part_succ`: `Z_n ≤ Z_{n+1} + n δ Z_n` for the partition function, hence `(1 - N δ)^s Z_m ≤ Z_{s+m}` (`part_le`).
* `marginal_le`: the law of the first `s` of `N = s + m` particles is at most `(1 - N δ)^{-s} P^s`.
* `marginal_close`: on every event it differs from `P^s` by at most `(1 - N δ)^{-s} - 1`.

Known; this is how bounds uniform in `N` arise for chaotic initial data in Lanford's theorem.
-/

namespace PhysChem.Kinetic.Exclusion

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- No pair is in the relation. -/
def Ok (B : X → X → Prop) (n : ℕ) : Set (Fin n → X) := {x | ∀ i j, i < j → ¬ B (x i) (x j)}

theorem ok_measurable {B : X → X → Prop} (hB : MeasurableSet {p : X × X | B p.1 p.2}) (n : ℕ) :
    MeasurableSet (Ok B n) := by
  have : Ok B n = ⋂ i, ⋂ j, ⋂ _ : i < j, (fun x : Fin n → X => (x i, x j)) ⁻¹' {p | B p.1 p.2}ᶜ := by
    ext x; simp [Ok]
  rw [this]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hB.compl

variable (P : Measure X) [IsProbabilityMeasure P]

/-- The law of `n` independent particles. -/
noncomputable def indep (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ => P

instance (n : ℕ) : IsProbabilityMeasure (indep P n) := by unfold indep; infer_instance

/-- The partition function: the probability that no pair is in the relation. -/
noncomputable def part (B : X → X → Prop) (n : ℕ) : ℝ≥0∞ := indep P n (Ok B n)

variable {P} {B : X → X → Prop} {δ : ℝ≥0∞}

theorem part_le_one (n : ℕ) : part P B n ≤ 1 := prob_le_one

theorem part_zero : part P B 0 = 1 := by
  have : Ok B 0 = univ := by ext x; simp [Ok]
  rw [part, this, measure_univ]

/-- Adding a particle costs at most the excluded probability. -/
theorem part_succ (hB : MeasurableSet {p : X × X | B p.1 p.2}) (hδ : ∀ y, P {x | B x y} ≤ δ) (n : ℕ) :
    part P B n ≤ part P B (n + 1) + n * δ * part P B n := by
  have hO := ok_measurable hB n
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
  have h1 : part P B (n + 1) = (P.prod (indep P n)) {p | p.2 ∈ Ok B n ∧ ∀ j, ¬ B p.1 (p.2 j)} := by
    have hm : MeasurableSet {p : X × (Fin n → X) | p.2 ∈ Ok B n ∧ ∀ j, ¬ B p.1 (p.2 j)} := by
      have h0 : MeasurableSet (⋂ j, (fun p : X × (Fin n → X) => (p.1, p.2 j)) ⁻¹' {p | B p.1 p.2}ᶜ) :=
        .iInter fun j => (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hB.compl
      convert (measurable_snd hO).inter h0 using 1
      ext; simp
    have h2 := e.measure_preimage hm.nullMeasurableSet
    rw [part, indep]
    refine Eq.trans (congrArg _ ?_) h2
    ext x
    simp only [Ok, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_symm_mk, Fin.removeNth, Fin.zero_succAbove]
    constructor
    · exact fun h => ⟨fun i j hij => h _ _ (Fin.succ_lt_succ_iff.2 hij), fun j => h _ _ (Fin.succ_pos j)⟩
    · rintro ⟨h, h'⟩ i j hij
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact h' j
      · exact h i j (Fin.succ_lt_succ_iff.1 hij)
  -- the excluded part
  have h3 : ∀ j : Fin n, (P.prod (indep P n)) {p | p.2 ∈ Ok B n ∧ B p.1 (p.2 j)} ≤ δ * part P B n := by
    intro j
    have hm : MeasurableSet {p : X × (Fin n → X) | p.2 ∈ Ok B n ∧ B p.1 (p.2 j)} :=
      (measurable_snd hO).inter ((measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hB)
    rw [Measure.prod_apply_symm hm]
    calc ∫⁻ y, P ((fun x => (x, y)) ⁻¹' {p | p.2 ∈ Ok B n ∧ B p.1 (p.2 j)}) ∂(indep P n)
        ≤ ∫⁻ y, (Ok B n).indicator (fun _ => δ) y ∂(indep P n) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Ok B n
          · rw [indicator_of_mem hy]
            refine (measure_mono (t := {x | B x (y j)}) fun x hx => ?_).trans (hδ (y j))
            exact (show _ ∧ _ from hx).2
          · rw [indicator_of_notMem hy]
            refine (measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty).le
            exact hy (show _ ∧ _ from hx).1
      _ = δ * part P B n := by rw [lintegral_indicator_const hO, part]
  have h4 : part P B n = (P.prod (indep P n)) {p | p.2 ∈ Ok B n} := by
    have : {p : X × (Fin n → X) | p.2 ∈ Ok B n} = univ ×ˢ Ok B n := by ext; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul, part]
  calc part P B n = (P.prod (indep P n)) {p | p.2 ∈ Ok B n} := h4
    _ ≤ (P.prod (indep P n)) ({p | p.2 ∈ Ok B n ∧ ∀ j, ¬ B p.1 (p.2 j)} ∪ ⋃ j, {p | p.2 ∈ Ok B n ∧ B p.1 (p.2 j)}) := by
        refine measure_mono fun p hp => ?_
        by_cases h : ∀ j, ¬ B p.1 (p.2 j)
        · exact .inl ⟨hp, h⟩
        · push Not at h
          obtain ⟨j, hj⟩ := h
          exact .inr (mem_iUnion.2 ⟨j, hp, hj⟩)
    _ ≤ part P B (n + 1) + ∑ j : Fin n, δ * part P B n := by
        refine (measure_union_le _ _).trans (add_le_add h1.ge ?_)
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun j _ => h3 j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The partition functions of `m` and `s + m` particles are comparable, with a constant independent of `m`. -/
theorem part_le (hB : MeasurableSet {p : X × X | B p.1 p.2}) (hδ : ∀ y, P {x | B x y} ≤ δ) (s m : ℕ) :
    (1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ s * part P B m ≤ part P B (s + m) := by
  have step : ∀ n N : ℕ, n ≤ N → (1 - (N : ℝ≥0∞) * δ) * part P B n ≤ part P B (n + 1) := by
    intro n N hn
    have h1 := part_succ hB hδ n
    have h2 : part P B n ≠ ∞ := ((part_le_one n).trans_lt ENNReal.one_lt_top).ne
    rw [ENNReal.sub_mul fun _ _ => h2, one_mul]
    refine tsub_le_iff_right.2 (h1.trans (add_le_add le_rfl ?_))
    gcongr
  have main : ∀ j ≤ s, (1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ j * part P B m ≤ part P B (j + m) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      calc _ = (1 - ((s + m : ℕ) : ℝ≥0∞) * δ) * ((1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ j * part P B m) := by ring
        _ ≤ (1 - ((s + m : ℕ) : ℝ≥0∞) * δ) * part P B (j + m) := by gcongr; exact ih (by omega)
        _ ≤ part P B (j + m + 1) := step _ _ (by omega)
        _ = _ := by congr 1; ring
  exact main s le_rfl

theorem part_pos (hB : MeasurableSet {p : X × X | B p.1 p.2}) (hδ : ∀ y, P {x | B x y} ≤ δ) {N : ℕ}
    (hN : (N : ℝ≥0∞) * δ < 1) : 0 < part P B N := by
  have h := part_le hB hδ N 0
  rw [part_zero, mul_one, add_zero] at h
  exact (ENNReal.pow_pos (tsub_pos_of_lt hN) N).trans_le h

/-- The first `s` of `s + m` particles. -/
def first (s m : ℕ) (x : Fin (s + m) → X) : Fin s → X := fun i => x (Fin.castAdd m i)

theorem first_measurable (s m : ℕ) : Measurable (first s m : (Fin (s + m) → X) → _) := by
  unfold first; fun_prop

theorem indep_split (s m : ℕ) : MeasurePreserving
    (fun x : Fin (s + m) → X => (first s m x, fun j : Fin m => x (Fin.natAdd s j))) (indep P (s + m))
    ((indep P s).prod (indep P m)) := by
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (s + m) => P) finSumFinEquiv).symm
  exact (measurePreserving_sumPiEquivProdPi fun _ : Fin s ⊕ Fin m => P).comp h1

/-- Independent particles conditioned on no pair being in the relation. -/
noncomputable def excl (P : Measure X) [IsProbabilityMeasure P] (B : X → X → Prop) (N : ℕ) : Measure (Fin N → X) :=
  (part P B N)⁻¹ • (indep P N).restrict (Ok B N)

theorem excl_prob (hB : MeasurableSet {p : X × X | B p.1 p.2}) (hδ : ∀ y, P {x | B x y} ≤ δ) {N : ℕ}
    (hN : (N : ℝ≥0∞) * δ < 1) : IsProbabilityMeasure (excl P B N) := by
  refine ⟨?_⟩
  rw [excl, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (part_pos hB hδ hN).ne' ((part_le_one N).trans_lt ENNReal.one_lt_top).ne

/-- **Bound for the marginals**, uniform in the number of particles as long as `N δ` stays below `1`. -/
theorem marginal_le (hB : MeasurableSet {p : X × X | B p.1 p.2}) (hδ : ∀ y, P {x | B x y} ≤ δ) {s m : ℕ}
    (hN : ((s + m : ℕ) : ℝ≥0∞) * δ < 1) :
    (excl P B (s + m)).map (first s m) ≤ ((1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ s)⁻¹ • indep P s := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply (first_measurable s m) hA, excl, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (first_measurable s m hA)]
  have h1 : indep P (s + m) (first s m ⁻¹' A ∩ Ok B (s + m)) ≤ indep P s A * part P B m := by
    have h2 := (indep_split (P := P) s m).measure_preimage (hA.prod (ok_measurable hB m)).nullMeasurableSet
    rw [Measure.prod_prod] at h2
    rw [part, ← h2]
    refine measure_mono fun x hx => ⟨hx.1, fun i j hij => hx.2 _ _ ?_⟩
    exact (Fin.natAdd_lt_natAdd_iff s).2 hij
  have hc := (ENNReal.pow_pos (tsub_pos_of_lt hN) s).ne'
  have hc' : (1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ s ≠ ∞ :=
    ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hZ := (part_pos hB hδ hN).ne'
  have hZ' : part P B (s + m) ≠ ∞ := ((part_le_one _).trans_lt ENNReal.one_lt_top).ne
  have h3 : (part P B (s + m))⁻¹ * part P B m ≤ ((1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ s)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_assoc, mul_comm (part P B m)]
    calc _ ≤ (part P B (s + m))⁻¹ * part P B (s + m) := by gcongr; exact part_le hB hδ s m
      _ = 1 := ENNReal.inv_mul_cancel hZ hZ'
  calc _ ≤ (part P B (s + m))⁻¹ * (indep P s A * part P B m) := by gcongr
    _ = (part P B (s + m))⁻¹ * part P B m * indep P s A := by ring
    _ ≤ _ := by gcongr

/-- Two probability measures with `μ ≤ c ν` differ by at most `c - 1` on every event. -/
theorem close_of_le {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : μ ≤ c • ν) {A : Set Y} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ c.toReal - 1 := by
  have key : ∀ A, μ.real A ≤ c.toReal * ν.real A := fun A => by
    have := ENNReal.toReal_mono (by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top hc (measure_ne_top _ _)) (h A)
    rwa [smul_apply, smul_eq_mul, ENNReal.toReal_mul] at this
  have h0 := key univ
  rw [probReal_univ, probReal_univ, mul_one] at h0
  have h1 := key A
  have h2 := key Aᶜ
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h2
  have h3 : ν.real A ≤ 1 := measureReal_le_one
  have h4 : 0 ≤ ν.real A := measureReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith

/-- **Propagation of chaos at time zero**: the marginals of the conditioned law are close to independent ones. -/
theorem marginal_close (hB : MeasurableSet {p : X × X | B p.1 p.2}) (hδ : ∀ y, P {x | B x y} ≤ δ) {s m : ℕ}
    (hN : ((s + m : ℕ) : ℝ≥0∞) * δ < 1) {A : Set (Fin s → X)} (hA : MeasurableSet A) :
    |((excl P B (s + m)).map (first s m)).real A - (indep P s).real A| ≤
      (((1 - ((s + m : ℕ) : ℝ≥0∞) * δ) ^ s)⁻¹).toReal - 1 := by
  have := excl_prob hB hδ hN
  exact close_of_le (ENNReal.inv_ne_top.2 (ENNReal.pow_pos (tsub_pos_of_lt hN) s).ne') (marginal_le hB hδ hN) hA

end PhysChem.Kinetic.Exclusion
