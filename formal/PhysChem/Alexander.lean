import PhysChem.PeriodicStep

/-!
# Almost every state has a motion for all times

For a countable family of displaced obstacles, in a finite-dimensional space, assuming that contact is rare
(`hC`: a given pair is exactly in contact on a null set) and that two contacts at once are rarer (`hN`: volume of second
order, locally), which are the results of `CloseContacts.lean` for spheres.

* `concat`: motions can be joined.
* `chain_motion`: if all states after `j` steps, `j < n`, are good, the steps form a motion on `[0, n δ]`.
* `fail_le`: outside a set of volume `O(1/n)`, all `n` steps of length `T / n` are good.
* `ae_motion`: almost every state without overlap has a motion on every interval.
* `flow`: the motion as a map, with `flow_eq`; `flow_volume_le`, `flow_nullMeasurable`.
-/

namespace PhysChem.Kinetic.Torus

open MeasureTheory Filter Topology Module Set
open scoped InnerProductSpace ENNReal

variable {H E ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : ι → H →L[ℝ] E} {κ : ι → E} {ε V δ T : ℝ} {z : H × H}

/-! ## Operations on motions -/

theorem IsMotion.mono {ζ : ℝ → H × H} (h : IsMotion L κ ε T ζ) {T' : ℝ} (hT : T' ≤ T) : IsMotion L κ ε T' ζ where
  outside t ht := h.outside t ⟨ht.1, ht.2.trans hT⟩
  leaving t ht := h.leaving t ⟨ht.1, ht.2.trans hT⟩
  after t ht := by
    obtain ⟨η, hη, h1⟩ := h.after t ⟨ht.1, ht.2.trans_le hT⟩
    exact ⟨η, hη, fun s hs hs' => h1 s hs (hs'.trans hT)⟩
  before t ht := h.before t ⟨ht.1, ht.2.trans hT⟩

theorem IsMotion.congr {ζ ξ : ℝ → H × H} (h : IsMotion L κ ε T ζ) (e : ∀ t ∈ Icc 0 T, ξ t = ζ t) :
    IsMotion L κ ε T ξ where
  outside t ht := by rw [e t ht]; exact h.outside t ht
  leaving t ht := by rw [e t ht]; exact h.leaving t ht
  after t ht := by
    obtain ⟨η, hη, h1⟩ := h.after t ht
    refine ⟨η, hη, fun s hs hs' => ?_⟩
    rw [e t ⟨ht.1, ht.2.le⟩, e s ⟨ht.1.trans hs.1, hs'⟩]; exact h1 s hs hs'
  before t ht := by
    obtain ⟨η, hη, v, h1, h2⟩ := h.before t ht
    refine ⟨η, hη, v, fun s hs hs' => ?_, ?_⟩
    · rw [e t ⟨ht.1.le, ht.2⟩, e s ⟨hs', hs.2.le.trans ht.2⟩]; exact h1 s hs hs'
    · rw [e t ⟨ht.1.le, ht.2⟩]; exact h2

/-- **Joining motions.** -/
theorem concat {T₁ T₂ : ℝ} (h1T : 0 ≤ T₁) {ζ ξ : ℝ → H × H} (h1 : IsMotion L κ ε T₁ ζ) (h2 : IsMotion L κ ε T₂ ξ)
    (h : ξ 0 = ζ T₁) : IsMotion L κ ε (T₁ + T₂) fun t => if t < T₁ then ζ t else ξ (t - T₁) := by
  set χ : ℝ → H × H := fun t => if t < T₁ then ζ t else ξ (t - T₁) with hχ
  have e1 : ∀ t ≤ T₁, χ t = ζ t := fun t ht => by
    rcases ht.eq_or_lt with h0 | h0
    · rw [hχ]; simp only [h0, lt_irrefl, if_false, sub_self, h]
    · exact ite_eq_left h0
  have e2 : ∀ t, T₁ ≤ t → χ t = ξ (t - T₁) := fun t ht => ite_eq_right (not_lt.mpr ht)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total t T₁ with h0 | h0
    · rw [e1 t h0]; exact h1.outside t ⟨ht.1, h0⟩
    · rw [e2 t h0]; exact h2.outside _ ⟨by linarith, by linarith [ht.2]⟩
  · rcases le_total t T₁ with h0 | h0
    · rw [e1 t h0]; exact h1.leaving t ⟨ht.1, h0⟩
    · rw [e2 t h0]; exact h2.leaving _ ⟨by linarith, by linarith [ht.2]⟩
  · rcases lt_or_ge t T₁ with h0 | h0
    · obtain ⟨η, hη, h3⟩ := h1.after t ⟨ht.1, h0⟩
      refine ⟨min η (T₁ - t), lt_min hη (by linarith), fun s hs _ => ?_⟩
      have a1 := min_le_left η (T₁ - t)
      have a2 := min_le_right η (T₁ - t)
      have a3 : s ≤ T₁ := by linarith [hs.2]
      rw [e1 t h0.le, e1 s a3]; exact h3 s ⟨hs.1, by linarith [hs.2]⟩ a3
    · obtain ⟨η, hη, h3⟩ := h2.after (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨η, hη, fun s hs hs' => ?_⟩
      rw [e2 t h0, e2 s (h0.trans hs.1), h3 (s - T₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith),
        sub_sub_sub_cancel_right]
  · rcases le_or_gt t T₁ with h0 | h0
    · obtain ⟨η, hη, v, h3, h4⟩ := h1.before t ⟨ht.1, h0⟩
      refine ⟨η, hη, v, fun s hs hs' => ?_, by rw [e1 t h0]; exact h4⟩
      rw [e1 t h0, e1 s (hs.2.le.trans h0)]; exact h3 s hs hs'
    · obtain ⟨η, hη, v, h3, h4⟩ := h2.before (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨min η (t - T₁), lt_min hη (by linarith), v, fun s hs _ => ?_, by rw [e2 t h0.le]; exact h4⟩
      have a1 := min_le_left η (t - T₁)
      have a2 := min_le_right η (t - T₁)
      have a3 : T₁ ≤ s := by linarith [hs.1]
      rw [e2 t h0.le, e2 s a3, h3 (s - T₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith),
        sub_sub_sub_cancel_right]

/-! ## Many steps -/

/-- No overlap. -/
def Outside (L : ι → H →L[ℝ] E) (κ : ι → E) (ε : ℝ) : Set (H × H) := {z | ∀ a, ε ≤ ‖gap (L a) (κ a) z.1‖}

/-- No overlap and no contact. -/
def Clear (L : ι → H →L[ℝ] E) (κ : ι → E) (ε : ℝ) : Set (H × H) := {z | ∀ a, ε < ‖gap (L a) (κ a) z.1‖}

/-- The first `n` steps start from good states. -/
def Chain (L : ι → H →L[ℝ] E) (κ : ι → E) (ε V δ : ℝ) (n : ℕ) : Set (H × H) :=
  {z | ∀ j < n, (stepMap L κ ε δ)^[j] z ∈ Good L κ ε V δ}

theorem rest_motion (hz : z ∈ Clear L κ ε) : IsMotion L κ ε 0 fun _ => z where
  outside _ _ a := (hz a).le
  leaving _ _ a h := absurd h (hz a).ne'
  after _ ht := absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
  before _ ht := absurd (ht.1.trans_le ht.2) (lt_irrefl _)

section Chain

variable (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p)
include hL

theorem chain_motion (hε : 0 < ε) (hδ : 0 < δ) (n : ℕ) (h1 : z ∈ Chain L κ ε V δ n)
    (h2 : (stepMap L κ ε δ)^[n] z ∈ Clear L κ ε) :
    ∃ ζ, IsMotion L κ ε (n * δ) ζ ∧ ζ 0 = z ∧ ζ (n * δ) = (stepMap L κ ε δ)^[n] z := by
  induction n with
  | zero => exact ⟨fun _ => z, by simpa using rest_motion h2, rfl, rfl⟩
  | succ n ih =>
    have hg := h1 n (Nat.lt_succ_self n)
    obtain ⟨ζ, a1, a2, a3⟩ := ih (fun j hj => h1 j (hj.trans (Nat.lt_succ_self n))) hg.2.1
    rw [Function.iterate_succ_apply'] at h2 ⊢
    obtain ⟨ξ, b1, b2, b3⟩ := step_motion hL hε hδ hg h2
    have hn : (0 : ℝ) ≤ n * δ := by positivity
    have e : ((n + 1 : ℕ) : ℝ) * δ = n * δ + δ := by push_cast; ring
    rw [e]
    refine ⟨_, concat hn a1 b1 (b2.trans a3.symm), ?_, ?_⟩
    · split_ifs with h
      · exact a2
      · have h0 : (n : ℝ) * δ = 0 := le_antisymm (not_lt.mp h) hn
        rw [h0, sub_zero, b2, ← a3, h0, a2]
    · rw [ite_eq_right (by linarith), add_sub_cancel_left, b3]

theorem chain_bounds (hε : 0 < ε) (hδ : 0 ≤ δ) (n : ℕ) (h1 : z ∈ Chain L κ ε V δ n) :
    ‖((stepMap L κ ε δ)^[n] z).2‖ = ‖z.2‖ ∧ ‖((stepMap L κ ε δ)^[n] z).1‖ ≤ ‖z.1‖ + V * (n * δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih fun j hj => h1 j (hj.trans (Nat.lt_succ_self n))
    have h2 := step_bounds hL hε hδ (h1 n (Nat.lt_succ_self n))
    rw [Function.iterate_succ_apply']
    refine ⟨h2.1.trans h.1, h2.2.trans ?_⟩
    push_cast; linarith [h.2]

/-- A step from a good state ends without overlap. -/
theorem step_outside (hε : 0 < ε) (hδ : 0 ≤ δ) (hz : z ∈ Good L κ ε V δ) : stepMap L κ ε δ z ∈ Outside L κ ε := by
  by_cases h : ∃ a, z ∈ HitsIn L κ ε δ a
  · obtain ⟨a, ha⟩ := h
    have h1 := (path_motion hL hε hz ha).outside δ ⟨hδ, le_rfl⟩
    rw [step_of_hits hL hε hz ha]
    rwa [path, ite_eq_right (not_lt.mpr ha.2.2.le)] at h1
  · rw [step_of_not h]; exact fun a => free_outside hL hε hz h ⟨hδ, le_rfl⟩ a

variable [MeasurableSpace H] [BorelSpace H] [Countable ι]

theorem chain_volume (hε : 0 < ε) (n : ℕ) {B : Set (H × H)} (hB : MeasurableSet B) :
    MeasurableSet (Chain L κ ε V δ n ∩ (stepMap L κ ε δ)^[n] ⁻¹' B) ∧
      volume (Chain L κ ε V δ n ∩ (stepMap L κ ε δ)^[n] ⁻¹' B) ≤ volume B := by
  induction n generalizing B with
  | zero =>
    have : Chain L κ ε V δ 0 ∩ (stepMap L κ ε δ)^[0] ⁻¹' B = B := by ext; simp [Chain]
    rw [this]; exact ⟨hB, le_rfl⟩
  | succ n ih =>
    have e : Chain L κ ε V δ (n + 1) ∩ (stepMap L κ ε δ)^[n + 1] ⁻¹' B =
        Chain L κ ε V δ n ∩ (stepMap L κ ε δ)^[n] ⁻¹' (Good L κ ε V δ ∩ stepMap L κ ε δ ⁻¹' B) := by
      ext w
      simp only [Chain, mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.iterate_succ_apply', Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun j hj => h1 j (Or.inl hj), h1 n (Or.inr rfl), h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun j hj => hj.elim (h1 j) fun h => h ▸ h2, h3⟩
    have h := ih (step_measurable (κ := κ) (δ := δ) hL hε hB (V := V))
    rw [e]; exact ⟨h.1, h.2.trans (step_volume hL hε hB)⟩

end Chain

/-! ## Bad sets -/

/-- Two different pairs within `r` of contact, in a bounded region. -/
def Near (L : ι → H →L[ℝ] E) (κ : ι → E) (ε R r : ℝ) : Set H :=
  {x | ‖x‖ ≤ R ∧ ∃ a b, a ≠ b ∧ ‖gap (L a) (κ a) x‖ ∈ Icc ε (ε + r) ∧ ‖gap (L b) (κ b) x‖ ∈ Icc ε (ε + r)}

/-- Some pair is exactly in contact. -/
def Contact (L : ι → H →L[ℝ] E) (κ : ι → E) (ε : ℝ) : Set H := {x | ∃ a, ‖gap (L a) (κ a) x‖ = ε}

/-- Bounded position and speed. -/
def Region (H : Type*) [NormedAddCommGroup H] (R V : ℝ) : Set (H × H) := {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ V}

/-- All steps are good and the end state is clear. -/
noncomputable def Succeeds (L : ι → H →L[ℝ] E) (κ : ι → E) (ε V δ : ℝ) (n : ℕ) : Set (H × H) :=
  Chain L κ ε V δ n ∩ (stepMap L κ ε δ)^[n] ⁻¹' Clear L κ ε

section Measure

variable [MeasurableSpace H] [BorelSpace H] [Countable ι]

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] [Countable ι] in
theorem gap_measurable (a : ι) : Measurable fun x : H => ‖gap (L a) (κ a) x‖ :=
  (by unfold gap; fun_prop : Continuous fun x : H => ‖gap (L a) (κ a) x‖).measurable

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
theorem clear_measurable : MeasurableSet (Clear L κ ε) := by
  have : Clear L κ ε = ⋂ a, {z | ε < ‖gap (L a) (κ a) z.1‖} := by ext; simp [Clear]
  rw [this]
  exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const ((gap_measurable a).comp measurable_fst)

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
theorem outside_measurable : MeasurableSet (Outside L κ ε) := by
  have : Outside L κ ε = ⋂ a, {z | ε ≤ ‖gap (L a) (κ a) z.1‖} := by ext; simp [Outside]
  rw [this]
  exact MeasurableSet.iInter fun a => measurableSet_le measurable_const ((gap_measurable a).comp measurable_fst)

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
theorem near_measurable (R r : ℝ) : MeasurableSet (Near L κ ε R r) := by
  have : Near L κ ε R r = {x | ‖x‖ ≤ R} ∩ ⋃ a, ⋃ b, {_x | a ≠ b} ∩ ((fun x => ‖gap (L a) (κ a) x‖) ⁻¹' Icc ε (ε + r) ∩
      (fun x => ‖gap (L b) (κ b) x‖) ⁻¹' Icc ε (ε + r)) := by ext; simp [Near]
  rw [this]
  exact (measurableSet_le measurable_norm measurable_const).inter (MeasurableSet.iUnion fun a =>
    MeasurableSet.iUnion fun b => (MeasurableSet.const _).inter ((gap_measurable a measurableSet_Icc).inter
      (gap_measurable b measurableSet_Icc)))

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
theorem contact_measurable : MeasurableSet (Contact L κ ε) := by
  have : Contact L κ ε = ⋃ a, {x | ‖gap (L a) (κ a) x‖ = ε} := by ext; simp [Contact]
  rw [this]
  exact MeasurableSet.iUnion fun a => measurableSet_eq_fun (gap_measurable a) measurable_const

omit [Countable ι] in
theorem region_finite (R V : ℝ) : volume (Region H R V) < ∞ := by
  have : Region H R V = Metric.closedBall 0 R ×ˢ Metric.closedBall 0 V := by ext; simp [Region]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

variable (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p)
  (hC : ∀ a, volume {x : H | ‖gap (L a) (κ a) x‖ = ε} = 0)
  (hN : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ r₀ > 0, ∀ r ∈ Icc 0 r₀, volume (Near L κ ε R r) ≤ ENNReal.ofReal (C * r ^ 2))

include hC in
omit [FiniteDimensional ℝ E] in
theorem contact_null : volume (Prod.fst ⁻¹' Contact L κ ε : Set (H × H)) = 0 := by
  have h1 : volume (Contact L κ ε) = 0 := by
    have : Contact L κ ε = ⋃ a, {x | ‖gap (L a) (κ a) x‖ = ε} := by ext; simp [Contact]
    rw [this]; exact measure_iUnion_null hC
  have h2 : (Prod.fst ⁻¹' Contact L κ ε : Set (H × H)) = Contact L κ ε ×ˢ univ := by ext; simp
  rw [h2, Measure.volume_eq_prod, Measure.prod_prod, h1, zero_mul]

omit [MeasurableSpace H] [BorelSpace H] [Countable ι] in
include hL in
/-- A failure comes from some step that reaches a bad state. -/
theorem fail_subset (hε : 0 < ε) (hδ : 0 ≤ δ) (hV : 0 ≤ V) {R : ℝ} (n : ℕ) :
    (Region H R V ∩ Clear L κ ε) \ Succeeds L κ ε V δ n ⊆ ⋃ j ∈ Finset.range (n + 1),
      Chain L κ ε V δ j ∩ (stepMap L κ ε δ)^[j] ⁻¹'
        (Prod.fst ⁻¹' Contact L κ ε ∪ Near L κ ε (R + V * (n * δ)) (2 * V * δ) ×ˢ Metric.closedBall 0 V) := by
  rintro z ⟨⟨hz, hzc⟩, hf⟩
  -- the first step from a state that is not good
  have hex : ∃ j, j ≤ n ∧ (stepMap L κ ε δ)^[j] z ∉ Good L κ ε V δ := by
    by_contra h
    push Not at h
    exact hf ⟨fun j hj => h j hj.le, (h n le_rfl).2.1⟩
  classical
  set j := Nat.find hex with hj
  obtain ⟨hjn, hjb⟩ := Nat.find_spec hex
  have hch : z ∈ Chain L κ ε V δ j := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi ⟨(Nat.le_of_lt hi).trans hjn, h⟩
  have hout : (stepMap L κ ε δ)^[j] z ∈ Outside L κ ε := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; exact fun a => (hzc a).le
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hi, Function.iterate_succ_apply']
      exact step_outside hL hε hδ (hch i (by omega))
  obtain ⟨b1, b2⟩ := chain_bounds hL hε hδ j hch
  refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), hch, ?_⟩
  set w := (stepMap L κ ε δ)^[j] z
  by_cases hcon : ∃ a, ‖gap (L a) (κ a) w.1‖ = ε
  · exact Or.inl hcon
  · right
    push Not at hcon
    have hcl : ∀ a, ε < ‖gap (L a) (κ a) w.1‖ := fun a => (hout a).lt_of_ne (hcon a).symm
    have hV' : ‖w.2‖ ≤ V := b1.trans_le hz.2
    have hnot : ∃ a b, a ≠ b ∧ ‖gap (L a) (κ a) w.1‖ ≤ ε + 2 * V * δ ∧ ‖gap (L b) (κ b) w.1‖ ≤ ε + 2 * V * δ := by
      by_contra h
      push Not at h
      exact hjb ⟨hV', hcl, h⟩
    obtain ⟨a, b, hab, h1, h2⟩ := hnot
    refine ⟨⟨?_, a, b, hab, ⟨(hcl a).le, h1⟩, (hcl b).le, h2⟩, by simpa using hV'⟩
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hδ) hV
    linarith [hz.1]

include hL hC hN in
/-- **Failures are rare**: with `n` steps of length `T / n` their volume is at most `K (n + 1) / n²`. -/
theorem fail_le (hε : 0 < ε) (hT : 0 ≤ T) (hV : 0 ≤ V) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    volume ((Region H R V ∩ Clear L κ ε) \ Succeeds L κ ε V (T / n) n) ≤
      ENNReal.ofReal (K * ((n + 1) / (n : ℝ) ^ 2)) := by
  obtain ⟨C, hC0, r₀, hr₀, hC1⟩ := hN (R + V * T)
  set b := (volume : Measure H).real (Metric.closedBall 0 V)
  have hb : volume (Metric.closedBall (0 : H) V) = ENNReal.ofReal b :=
    (ofReal_measureReal measure_closedBall_lt_top.ne).symm
  refine ⟨C * (2 * V * T) ^ 2 * b, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => 2 * V * (T / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat T).const_mul (2 * V)
    rwa [mul_zero] at this
  filter_upwards [hlim.eventually (gt_mem_nhds hr₀), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hδ : 0 ≤ T / n := by positivity
  have e : (n : ℝ) * (T / n) = T := by field_simp
  set B : Set (H × H) := Prod.fst ⁻¹' Contact L κ ε ∪ Near L κ ε (R + V * T) (2 * V * (T / n)) ×ˢ Metric.closedBall 0 V
    with hB
  have hBm : MeasurableSet B := (measurable_fst contact_measurable).union
    ((near_measurable _ _).prod Metric.isClosed_closedBall.measurableSet)
  have hBv : volume B ≤ ENNReal.ofReal (C * (2 * V * (T / n)) ^ 2 * b) := by
    refine (measure_union_le _ _).trans ?_
    rw [contact_null hC, zero_add, Measure.volume_eq_prod, Measure.prod_prod, hb,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (hC1 _ ⟨by positivity, hn.le⟩) _
  have h1 := fail_subset (κ := κ) hL hε hδ hV (R := R) n
  rw [e] at h1
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => (chain_volume hL hε j hBm).2.trans hBv).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast; field_simp

theorem rate_tendsto (K : ℝ) : Tendsto (fun n : ℕ => ENNReal.ofReal (K * ((n + 1) / (n : ℝ) ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have h2 : Tendsto (fun n : ℕ => K * (1 / (n : ℝ) + 1 / n * (1 / n))) atTop (𝓝 0) := by
    have := (h1.add (h1.mul h1)).const_mul K
    simpa using this
  have h3 : (fun n : ℕ => K * ((n + 1) / (n : ℝ) ^ 2)) =ᶠ[atTop] fun n : ℕ => K * (1 / (n : ℝ) + 1 / n * (1 / n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have h4 := ENNReal.tendsto_ofReal (h2.congr' h3.symm)
  rwa [ENNReal.ofReal_zero] at h4

/-- There is a motion on `[0, T]` starting from `z`. -/
def HasMotion (L : ι → H →L[ℝ] E) (κ : ι → E) (ε T : ℝ) : Set (H × H) := {z | ∃ ζ, IsMotion L κ ε T ζ ∧ ζ 0 = z}

open Classical in
/-- The state at time `t`. -/
noncomputable def flow (L : ι → H →L[ℝ] E) (κ : ι → E) (ε t : ℝ) (z : H × H) : H × H :=
  if h : z ∈ HasMotion L κ ε t then h.choose t else z

omit [MeasurableSpace H] [BorelSpace H] [Countable ι] in
/-- The flow follows every motion. -/
theorem flow_eq {ζ : ℝ → H × H} (h : IsMotion L κ ε T ζ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    flow L κ ε t (ζ 0) = ζ t := by
  have h1 : ζ 0 ∈ HasMotion L κ ε t := ⟨ζ, h.mono ht.2, rfl⟩
  rw [flow, dite_eq_left h1]
  exact motion_unique h1.choose_spec.1 (h.mono ht.2) h1.choose_spec.2 t ⟨ht.1, le_rfl⟩

omit [MeasurableSpace H] [BorelSpace H] [Countable ι] in
/-- If there are motions on all intervals, the flow is a motion on all of them. -/
theorem flow_motion (h : ∀ T, 0 ≤ T → z ∈ HasMotion L κ ε T) : flow L κ ε 0 z = z ∧
    ∀ T, IsMotion L κ ε T fun t => flow L κ ε t z := by
  have key : ∀ T, 0 ≤ T → ∃ ζ, IsMotion L κ ε T ζ ∧ ζ 0 = z ∧ ∀ t ∈ Icc 0 T, flow L κ ε t z = ζ t := fun T hT => by
    obtain ⟨ζ, h1, h2⟩ := h T hT
    exact ⟨ζ, h1, h2, fun t ht => by rw [← h2]; exact flow_eq h1 ht⟩
  constructor
  · obtain ⟨ζ, _, h2, h3⟩ := key 0 le_rfl
    rw [h3 0 ⟨le_rfl, le_rfl⟩, h2]
  · intro T
    obtain ⟨ζ, h1, _, h3⟩ := key (max T 0) (le_max_right _ _)
    exact (h1.congr h3).mono (le_max_left _ _)

omit [MeasurableSpace H] [BorelSpace H] [Countable ι] in
include hL in
theorem succeeds_flow (hε : 0 < ε) (hT : 0 < T) {n : ℕ} (hn : 0 < n) (h : z ∈ Succeeds L κ ε V (T / n) n) :
    z ∈ HasMotion L κ ε T ∧ flow L κ ε T z = (stepMap L κ ε (T / n))^[n] z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) * (T / n) = T := by field_simp
  obtain ⟨ζ, h1, h2, h3⟩ := chain_motion hL hε (by positivity) n h.1 h.2
  rw [e] at h1 h3
  refine ⟨⟨ζ, h1, h2⟩, ?_⟩
  rw [← h3, ← flow_eq h1 ⟨hT.le, le_rfl⟩, h2]

include hL hC hN in
theorem ae_hasMotion (hε : 0 < ε) (hT : 0 < T) (R : ℝ) (hV : 0 ≤ V) :
    volume ((Region H R V ∩ Clear L κ ε) \ HasMotion L κ ε T) = 0 := by
  obtain ⟨K, _, h⟩ := fail_le hL hC hN hε hT.le hV R
  refine le_antisymm (ge_of_tendsto (rate_tendsto K) ?_) zero_le
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  refine (measure_mono fun z hz => ?_).trans hn
  exact ⟨hz.1, fun h => hz.2 (succeeds_flow hL hε hT hn0 h).1⟩

include hL hC hN in
/-- **Almost every state without overlap has a motion on every interval.** -/
theorem ae_motion (hε : 0 < ε) : ∀ᵐ z : H × H, z ∈ Outside L κ ε → ∀ T, 0 ≤ T → z ∈ HasMotion L κ ε T := by
  have h1 : ∀ᵐ z : H × H, ∀ m : ℕ, z ∉ (Region H m m ∩ Clear L κ ε) \ HasMotion L κ ε (m + 1 : ℕ) := by
    rw [ae_all_iff]
    exact fun m => measure_eq_zero_iff_ae_notMem.mp
      (ae_hasMotion hL hC hN hε (by positivity) m (Nat.cast_nonneg m))
  filter_upwards [h1, measure_eq_zero_iff_ae_notMem.mp (contact_null hC)] with z hz hzc ho T _
  have hcl : z ∈ Clear L κ ε := fun a => (ho a).lt_of_ne fun h => hzc ⟨a, h.symm⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max ‖z.1‖ ‖z.2‖) T)
  have a1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have a2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have h2 := hz m
  rw [Set.mem_sdiff, not_and_not_right] at h2
  obtain ⟨ζ, h3, h4⟩ := h2 ⟨⟨a1, a2⟩, hcl⟩
  exact ⟨ζ, h3.mono (by push_cast; linarith [(le_max_right _ _).trans hm]), h4⟩

include hL hC hN in
theorem flow_region (hε : 0 < ε) (hT : 0 < T) (R : ℝ) (hV : 0 ≤ V) {B : Set (H × H)} (hB : MeasurableSet B) :
    NullMeasurableSet (Region H R V ∩ Clear L κ ε ∩ flow L κ ε T ⁻¹' B) ∧
      volume (Region H R V ∩ Clear L κ ε ∩ flow L κ ε T ⁻¹' B) ≤ volume B := by
  obtain ⟨K, _, h⟩ := fail_le hL hC hN hε hT.le hV R
  set D := Region H R V ∩ Clear L κ ε with hD
  have hDm : MeasurableSet D := by
    have : Region H R V = {z | ‖z.1‖ ≤ R} ∩ {z | ‖z.2‖ ≤ V} := rfl
    rw [hD, this]
    exact ((measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)).inter clear_measurable
  set A := D ∩ flow L κ ε T ⁻¹' B with hA
  let S : ℕ → Set (H × H) := fun n => Succeeds L κ ε V (T / n) n
  let P : ℕ → Set (H × H) := fun n => Chain L κ ε V (T / n) n ∩ (stepMap L κ ε (T / n))^[n] ⁻¹' (Clear L κ ε ∩ B)
  have hP : ∀ n, 0 < n → A ∩ S n = D ∩ P n := fun n hn => by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h3.1, h3.2, ?_⟩
      rw [mem_preimage, (succeeds_flow hL hε hT hn h3).2] at h2; exact h2
    · rintro ⟨h1, h2, h3, h4⟩
      have h5 : z ∈ S n := ⟨h2, h3⟩
      refine ⟨⟨h1, ?_⟩, h5⟩
      rw [mem_preimage, (succeeds_flow hL hε hT hn h5).2]; exact h4
  have hPm : ∀ n, MeasurableSet (P n) ∧ volume (P n) ≤ volume (Clear L κ ε ∩ B) := fun n =>
    chain_volume hL hε n (clear_measurable.inter hB)
  have hnull : volume (A \ ⋃ n, D ∩ P (n + 1)) = 0 := by
    refine le_antisymm (ge_of_tendsto (rate_tendsto K) ?_) zero_le
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
    refine (measure_mono fun z hz => ?_).trans hn
    refine ⟨hz.1.1, fun h => hz.2 ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    exact mem_iUnion.mpr ⟨m, (hP _ hn0).subset ⟨hz.1, h⟩⟩
  have hsub : (⋃ n, D ∩ P (n + 1)) ⊆ A := iUnion_subset fun n z hz => ((hP _ n.succ_pos).symm.subset hz).1
  constructor
  · have e : A = (⋃ n, D ∩ P (n + 1)) ∪ (A \ ⋃ n, D ∩ P (n + 1)) := (union_sdiff_cancel hsub).symm
    rw [e]
    exact (MeasurableSet.iUnion fun n => hDm.inter (hPm _).1).nullMeasurableSet.union (NullMeasurableSet.of_null hnull)
  · have h2 : Tendsto (fun n : ℕ => volume B + ENNReal.ofReal (K * ((n + 1) / (n : ℝ) ^ 2))) atTop (𝓝 (volume B)) := by
      simpa using (rate_tendsto K).const_add (volume B)
    refine ge_of_tendsto h2 ?_
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
    have h3 : A ⊆ P n ∪ (D \ S n) := fun z hz => by
      by_cases h : z ∈ S n
      · exact Or.inl ((hP n hn0).subset ⟨hz, h⟩).2
      · exact Or.inr ⟨hz.1, h⟩
    exact (measure_mono h3).trans ((measure_union_le _ _).trans
      (add_le_add ((hPm n).2.trans (measure_mono inter_subset_right)) hn))

include hL hC hN in
/-- **The flow does not shrink volume**: the states without overlap that it sends into `B` have at most the volume of
`B`. -/
theorem flow_volume (hε : 0 < ε) (hT : 0 < T) {B : Set (H × H)} (hB : MeasurableSet B) :
    NullMeasurableSet (Outside L κ ε ∩ flow L κ ε T ⁻¹' B) ∧
      volume (Outside L κ ε ∩ flow L κ ε T ⁻¹' B) ≤ volume B := by
  let A : ℕ → Set (H × H) := fun m => Region H m m ∩ Clear L κ ε ∩ flow L κ ε T ⁻¹' B
  have hA := fun m : ℕ => flow_region hL hC hN hε hT (m : ℝ) (Nat.cast_nonneg m) hB
  have hmono : Monotone A := fun m n hmn z hz =>
    ⟨⟨⟨hz.1.1.1.trans (by exact_mod_cast hmn), hz.1.1.2.trans (by exact_mod_cast hmn)⟩, hz.1.2⟩, hz.2⟩
  have hae : (Outside L κ ε ∩ flow L κ ε T ⁻¹' B : Set (H × H)) =ᵐ[volume] ⋃ m, A m := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (contact_null hC)] with z hzc
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
      exact mem_iUnion.mpr ⟨m, ⟨⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩,
        fun a => (hz.1 a).lt_of_ne fun h => hzc ⟨a, h.symm⟩⟩, hz.2⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      exact ⟨fun a => (hm.1.2 a).le, hm.2⟩
  refine ⟨(NullMeasurableSet.iUnion fun m => (hA m).1).congr hae.symm, ?_⟩
  rw [measure_congr hae, hmono.measure_iUnion]
  exact iSup_le fun m => (hA m).2

end Measure

end PhysChem.Kinetic.Torus
