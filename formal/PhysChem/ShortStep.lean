import PhysChem.CloseContacts

/-!
# Hard sphere motion on a short time step

The obstacles are given by a family `L a : H → E` with `L a (L a)* = 2`; for hard spheres `a` runs over the pairs.

* `IsMotion`: a motion on `[0, T]`: free flight, no overlap, and at every collision exactly one pair in contact,
  approaching, with the velocities reflected. The definition excludes accumulation of collision times in `[0, T]`.
* `motion_unique`: a motion is determined by its initial state, on every interval.
* `Good`: states with speed at most `V` in which no two pairs are within `2 V δ` of contact.
* `step_motion`: from a good state there is a motion on `[0, δ]`, with at most one collision, ending in `stepMap`,
  provided the end state is not exactly in contact.
* `step_injOn`, `step_image_volume`: `stepMap` is injective on good states and preserves volume. Hence
  `step_volume`: the good states sent into `B` have volume at most that of `B`.
* `pairs`, `pairs_adjoint`: the family for `N` hard spheres.

Long times are not treated here.
-/

namespace PhysChem.Kinetic

open MeasureTheory Filter Topology Module Set
open scoped InnerProductSpace

variable {H E ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Free flight. -/
def free (t : ℝ) (z : H × H) : H × H := (z.1 + t • z.2, z.2)

omit [FiniteDimensional ℝ H] in
theorem free_free (s t : ℝ) (z : H × H) : free s (free t z) = free (s + t) z := by
  simp only [free]; rw [add_assoc, ← add_smul, add_comm t s]

omit [FiniteDimensional ℝ H] in
theorem free_zero (z : H × H) : free 0 z = z := by simp [free]

omit [FiniteDimensional ℝ H] in
theorem free_injective (t : ℝ) : Function.Injective (free (H := H) t) := fun z w h => by
  have := congrArg (free (-t)) h
  rwa [free_free, free_free, neg_add_cancel, free_zero, free_zero] at this

/-- The reflected velocity at contact. -/
noncomputable def refl (L : H →L[ℝ] E) (ε : ℝ) (x v : H) : H :=
  v - ⟪L v, ε⁻¹ • L x⟫_ℝ • L.adjoint (ε⁻¹ • L x)

/-- **Motion of hard spheres** on `[0, T]`, with the velocity after the collision at collision times. -/
structure IsMotion (L : ι → H →L[ℝ] E) (ε T : ℝ) (ζ : ℝ → H × H) : Prop where
  /-- No overlap. -/
  outside : ∀ t ∈ Icc 0 T, ∀ a, ε ≤ ‖L a (ζ t).1‖
  /-- Spheres in contact do not approach each other (collisions have been carried out). -/
  leaving : ∀ t ∈ Icc 0 T, ∀ a, ‖L a (ζ t).1‖ = ε → 0 ≤ ⟪L a (ζ t).1, L a (ζ t).2⟫_ℝ
  /-- After every time there is free flight for a while. -/
  after : ∀ t ∈ Ico 0 T, ∃ η > 0, ∀ s ∈ Ico t (t + η), s ≤ T → ζ s = free (s - t) (ζ t)
  /-- Before every time there is free flight for a while, and then either nothing happens or one pair collides. -/
  before : ∀ t ∈ Ioc 0 T, ∃ η > 0, ∃ v : H,
    (∀ s ∈ Ioo (t - η) t, 0 ≤ s → ζ s = free (s - t) ((ζ t).1, v)) ∧
    (v = (ζ t).2 ∨ ∃ a, ‖L a (ζ t).1‖ = ε ∧ (∀ b, b ≠ a → ε < ‖L b (ζ t).1‖) ∧ ⟪L a (ζ t).1, L a v⟫_ℝ < 0 ∧
      (ζ t).2 = refl (L a) ε (ζ t).1 v)

/-- **Uniqueness**: a motion is determined by its initial state. -/
theorem motion_unique {L : ι → H →L[ℝ] E} {ε T : ℝ} {ζ ξ : ℝ → H × H} (hζ : IsMotion L ε T ζ) (hξ : IsMotion L ε T ξ)
    (h0 : ζ 0 = ξ 0) : ∀ t ∈ Icc 0 T, ζ t = ξ t := by
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, hne₁⟩ := hne
  set B := {t | t ∈ Icc 0 T ∧ ζ t ≠ ξ t} with hB
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  have hBn : B.Nonempty := ⟨t₁, ht₁, hne₁⟩
  set c := sInf B with hc
  have c0 : 0 ≤ c := le_csInf hBn fun t ht => ht.1.1
  have c1 : c ≤ T := (csInf_le hBb ⟨ht₁, hne₁⟩).trans ht₁.2
  have below : ∀ s, 0 ≤ s → s < c → ζ s = ξ s := fun s hs hsc => by
    by_contra h
    exact absurd (csInf_le hBb ⟨⟨hs, hsc.le.trans c1⟩, h⟩) (not_le.mpr hsc)
  -- the motions agree at `c`
  have at_c : ζ c = ξ c := by
    rcases c0.eq_or_lt with h | h
    · rw [← h]; exact h0
    obtain ⟨η, hη, v, hv, hv'⟩ := hζ.before c ⟨h, c1⟩
    obtain ⟨θ, hθ, w, hw, hw'⟩ := hξ.before c ⟨h, c1⟩
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt (max_lt (by linarith : c - η < c) (by linarith : c - θ < c)) h)
    have a1 := (le_max_left _ _).trans_lt hs1
    have a2 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs1
    have a3 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs1
    have a4 := (le_max_right _ _).trans_lt hs1
    have e := below s a4.le hs2
    rw [hv s ⟨a2, hs2⟩ a4.le, hw s ⟨a3, hs2⟩ a4.le] at e
    have e' : ((ζ c).1, v) = ((ξ c).1, w) := free_injective _ e
    obtain ⟨ex, ev⟩ := Prod.mk.inj e'
    subst ev
    have l1 := hζ.leaving c ⟨c0, c1⟩
    have l2 := hξ.leaving c ⟨c0, c1⟩
    refine Prod.ext ex ?_
    rcases hv' with hv' | ⟨a, p1, p2, p3, p4⟩ <;> rcases hw' with hw' | ⟨b, q1, q2, q3, q4⟩
    · rw [← hv', hw']
    · have := l1 b (by rw [ex]; exact q1)
      rw [← hv', ex] at this; linarith
    · have := l2 a (by rw [← ex]; exact p1)
      rw [← hw', ← ex] at this; linarith
    · have : a = b := by
        by_contra hab
        have := p2 b (Ne.symm hab)
        rw [ex, q1] at this; exact lt_irrefl _ this
      subst this
      rw [p4, q4, ex]
  have hcT : c < T := by
    refine c1.lt_of_ne fun h => ?_
    have : t₁ = c := le_antisymm (by rw [h]; exact ht₁.2) (csInf_le hBb ⟨ht₁, hne₁⟩)
    rw [this] at hne₁; exact hne₁ at_c
  obtain ⟨η, hη, h1⟩ := hζ.after c ⟨c0, hcT⟩
  obtain ⟨θ, hθ, h2⟩ := hξ.after c ⟨c0, hcT⟩
  obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt hBn (by rw [← hc]; linarith [lt_min hη hθ] : sInf B < c + min η θ)
  have hcs : c ≤ s := csInf_le hBb hs
  refine hs.2 ?_
  rw [h1 s ⟨hcs, by linarith [min_le_left η θ]⟩ hs.1.2, h2 s ⟨hcs, by linarith [min_le_right η θ]⟩ hs.1.2, at_c]

/-! ## One obstacle, continued -/

section One

variable {L : H →L[ℝ] E} {ε : ℝ} {z : H × H}

/-- A trajectory that starts outside and is inside later has entered in between. -/
theorem enters (hε : 0 < ε) (h0 : ε < ‖L z.1‖) {t : ℝ} (ht : 0 < t) (h1 : ‖L z.1 + t • L z.2‖ < ε) :
    z ∈ Hits L ε ∧ 0 < hitTime L ε z ∧ hitTime L ε z < t := by
  have e1 := norm_line (L z.1) (L z.2) t
  have s0 : ε ^ 2 < ‖L z.1‖ ^ 2 := (sq_lt_sq₀ hε.le (norm_nonneg _)).mpr h0
  have s1 : ‖L z.1 + t • L z.2‖ ^ 2 < ε ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr h1
  have hu : 0 < ‖L z.2‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.mpr fun h => ?_) 2
    rw [h, smul_zero, add_zero] at h1; linarith
  have hd : 0 < disc ε (L z.1) (L z.2) := by
    have : disc ε (L z.1) (L z.2) = (⟪L z.1, L z.2⟫_ℝ + t * ‖L z.2‖ ^ 2) ^ 2 +
        ‖L z.2‖ ^ 2 * (ε ^ 2 - ‖L z.1 + t • L z.2‖ ^ 2) := by rw [e1, disc]; ring
    rw [this]
    have := mul_pos hu (sub_pos.mpr s1)
    positivity
  have hz : z ∈ Hits L ε := hd
  have l1 := line_sub hz t
  have l0 := line_sub hz 0
  rw [zero_smul, add_zero] at l0
  have n1 := mul_neg_of_pos_of_neg hu (sub_neg.mpr s1)
  have n0 := mul_pos hu (sub_pos.mpr s0)
  rw [l1] at n1
  rw [l0] at n0
  have hq : 0 ≤ √(disc ε (L z.1) (L z.2)) := Real.sqrt_nonneg _
  set q := √(disc ε (L z.1) (L z.2))
  have p1 : 0 < (t - hitTime L ε z) * ‖L z.2‖ ^ 2 := by
    by_contra h; push Not at h
    linarith [mul_nonneg_of_nonpos_of_nonpos h (by linarith : (t - hitTime L ε z) * ‖L z.2‖ ^ 2 - 2 * q ≤ 0)]
  have p2 : (t - hitTime L ε z) * ‖L z.2‖ ^ 2 < 2 * q := by
    by_contra h; push Not at h
    linarith [mul_nonneg p1.le (by linarith : 0 ≤ (t - hitTime L ε z) * ‖L z.2‖ ^ 2 - 2 * q)]
  have p3 : (0 - hitTime L ε z) * ‖L z.2‖ ^ 2 < 2 * q := by
    have : (t - hitTime L ε z) * ‖L z.2‖ ^ 2 = (0 - hitTime L ε z) * ‖L z.2‖ ^ 2 + t * ‖L z.2‖ ^ 2 := by ring
    linarith [mul_pos ht hu]
  have p4 : (0 - hitTime L ε z) * ‖L z.2‖ ^ 2 < 0 := by
    by_contra h; push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos h (by linarith : (0 - hitTime L ε z) * ‖L z.2‖ ^ 2 - 2 * q ≤ 0)]
  refine ⟨hz, ?_, ?_⟩
  · by_contra h; push Not at h
    linarith [mul_nonneg (by linarith : 0 ≤ 0 - hitTime L ε z) hu.le]
  · by_contra h; push Not at h
    linarith [mul_nonneg (by linarith : 0 ≤ hitTime L ε z - t) hu.le]

variable (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p)
include hL

/-- The outgoing trajectory, extended backwards, is inside the obstacle just before the collision. -/
theorem inside_before (hε : 0 < ε) (h : z ∈ Hits L ε) : ∃ η > 0, ∀ s ∈ Ioo 0 η,
    ‖L (scatter L ε z).1 + (hitTime L ε z - s) • L (scatter L ε z).2‖ < ε := by
  have h1 := inner_hitDir_neg hε h
  have hu : 0 < ‖L z.2‖ ^ 2 := by have := hits_ne h; positivity
  set r := -⟪L z.2, hitDir L ε z⟫_ℝ with hr
  have hr0 : 0 < r := by linarith
  refine ⟨2 * ε * r / ‖L z.2‖ ^ 2, by positivity, fun s hs => ?_⟩
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  rw [L_scatter_line hL hε h, norm_line, norm_smul, hitDir_norm hε h, real_inner_smul_left, real_inner_comm,
    inner_scatter hL hε h, Real.norm_of_nonneg hε.le, norm_L_scatter hL hε h, ← hr]
  have h2 := (lt_div_iff₀ hu).mp hs.2
  have h3 := mul_lt_mul_of_pos_left h2 hs.1
  nlinarith

/-- Relative speeds are at most twice the speed in configuration space. -/
theorem norm_L_le (x : H) : ‖L x‖ ≤ 2 * ‖x‖ := by
  have h1 : ‖L.adjoint (L x)‖ ^ 2 = 2 * ‖L x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, hL, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have h2 : ‖L x‖ ^ 2 ≤ ‖L.adjoint (L x)‖ * ‖x‖ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
    exact real_inner_le_norm _ _
  have h3 : ‖L.adjoint (L x)‖ ≤ 2 * ‖L x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    nlinarith [sq_nonneg ‖L x‖]
  rcases (norm_nonneg (L x)).eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg x)]

end One

/-! ## The step -/

/-- States with speed at most `V`, no contact, and at most one pair within `2 V δ` of contact. -/
def Good (L : ι → H →L[ℝ] E) (ε V δ : ℝ) : Set (H × H) :=
  {z | ‖z.2‖ ≤ V ∧ (∀ a, ε < ‖L a z.1‖) ∧
    ∀ a b, a ≠ b → ‖L a z.1‖ ≤ ε + 2 * V * δ → ε + 2 * V * δ < ‖L b z.1‖}

/-- The pair `a` collides before time `δ`. -/
def HitsIn (L : ι → H →L[ℝ] E) (ε δ : ℝ) (a : ι) : Set (H × H) :=
  {z | z ∈ Hits (L a) ε ∧ hitTime (L a) ε z ∈ Ioo 0 δ}

open Classical in
/-- The state after time `δ`. -/
noncomputable def stepMap (L : ι → H →L[ℝ] E) (ε δ : ℝ) (z : H × H) : H × H :=
  if h : ∃ a, z ∈ HitsIn L ε δ a then free δ (scatter (L h.choose) ε z) else free δ z

section Step

variable {L : ι → H →L[ℝ] E} {ε V δ : ℝ} {z : H × H} (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p)
include hL

/-- The distance of a pair changes at most at speed `2 V`. -/
theorem dist_move (a : ι) {x y : H} {d : ℝ} (h : ‖y - x‖ ≤ V * d) : ‖L a x‖ ≤ ‖L a y‖ + 2 * V * d ∧
    ‖L a y‖ ≤ ‖L a x‖ + 2 * V * d := by
  have h1 := norm_L_le (hL a) (y - x)
  rw [map_sub] at h1
  have h2 := norm_sub_norm_le (L a y) (L a x)
  have h3 := norm_sub_norm_le (L a x) (L a y)
  rw [norm_sub_rev] at h3
  constructor <;> linarith

theorem close_of_hits (hε : 0 < ε) (hz : z ∈ Good L ε V δ) {a : ι} (ha : z ∈ HitsIn L ε δ a) :
    ‖L a z.1‖ ≤ ε + 2 * V * δ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hz.1
  have h1 := hit_norm hε ha.1
  have h2 := (dist_move hL a (x := z.1) (y := z.1 + hitTime (L a) ε z • z.2) (V := V) (d := hitTime (L a) ε z) (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.2.1.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hz.1 ha.2.1.le)).1
  rw [map_add, map_smul, h1] at h2
  have := mul_le_mul_of_nonneg_left ha.2.2.le (by positivity : 0 ≤ 2 * V)
  linarith

theorem hits_unique (hε : 0 < ε) (hz : z ∈ Good L ε V δ) {a b : ι} (ha : z ∈ HitsIn L ε δ a) (hb : z ∈ HitsIn L ε δ b) :
    a = b := by
  by_contra hab
  exact absurd (close_of_hits hL hε hz hb) (not_le.mpr (hz.2.2 a b hab (close_of_hits hL hε hz ha)))

theorem step_of_hits (hε : 0 < ε) (hz : z ∈ Good L ε V δ) {a : ι} (ha : z ∈ HitsIn L ε δ a) :
    stepMap L ε δ z = free δ (scatter (L a) ε z) := by
  have h : ∃ a, z ∈ HitsIn L ε δ a := ⟨a, ha⟩
  rw [stepMap, dite_eq_left h, hits_unique hL hε hz h.choose_spec ha]

omit hL in
theorem step_of_not (h : ¬ ∃ a, z ∈ HitsIn L ε δ a) : stepMap L ε δ z = free δ z := by rw [stepMap, dite_eq_right h]

omit hL in
/-- Without a collision the free trajectory stays outside all obstacles. -/
theorem free_outside (hε : 0 < ε) (hz : z ∈ Good L ε V δ) (h : ¬ ∃ a, z ∈ HitsIn L ε δ a) {t : ℝ} (ht : t ∈ Icc 0 δ)
    (a : ι) : ε ≤ ‖L a (free t z).1‖ := by
  by_contra hlt
  push Not at hlt
  simp only [free, map_add, map_smul] at hlt
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul, add_zero] at hlt
    exact absurd hlt (not_lt.mpr (hz.2.1 a).le)
  · obtain ⟨h1, h2, h3⟩ := enters hε (hz.2.1 a) h0 hlt
    exact h ⟨a, h1, h2, h3.trans_le ht.2⟩

/-- During a collision of the pair `a` every other pair stays apart. -/
theorem others_apart (hε : 0 < ε) (hz : z ∈ Good L ε V δ) {a b : ι} (ha : z ∈ HitsIn L ε δ a) (hab : a ≠ b) :
    (∀ t ∈ Icc 0 (hitTime (L a) ε z), ε < ‖L b (free t z).1‖) ∧
    ∀ t ∈ Icc (hitTime (L a) ε z) δ, ε < ‖L b (free t (scatter (L a) ε z)).1‖ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hz.1
  have hb := hz.2.2 a b hab (close_of_hits hL hε hz ha)
  have key : ∀ y t, t ≤ δ → ‖y - z.1‖ ≤ V * t → ε < ‖L b y‖ := fun y t ht hy => by
    have h1 := (dist_move hL b hy).1
    have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * V)
    linarith
  constructor
  · intro t ht
    refine key _ t (ht.2.trans ha.2.2.le) ?_
    simp only [free]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, mul_comm]
    exact mul_le_mul_of_nonneg_right hz.1 ht.1
  · intro t ht
    refine key _ t ht.2 ?_
    set τ := hitTime (L a) ε z
    have e : (free t (scatter (L a) ε z)).1 - z.1 = τ • z.2 + (t - τ) • (scatter (L a) ε z).2 := by
      have := scatter_hit hε ha.1
      change _ + τ • _ = _ + τ • _ at this
      have h2 : (scatter (L a) ε z).1 = z.1 + τ • z.2 - τ • (scatter (L a) ε z).2 := eq_sub_of_add_eq this
      simp only [free]; rw [h2]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, scatter_energy (hL a) hε ha.1, Real.norm_of_nonneg ha.2.1.le,
      Real.norm_of_nonneg (by linarith [ht.1] : 0 ≤ t - τ)]
    nlinarith [hz.1, mul_le_mul_of_nonneg_left hz.1 (ha.2.1.le.trans ht.1)]

open Classical in
/-- The motion during the step, for a collision of the pair `a`. -/
noncomputable def path (L : ι → H →L[ℝ] E) (ε : ℝ) (a : ι) (z : H × H) (t : ℝ) : H × H :=
  if t < hitTime (L a) ε z then free t z else free t (scatter (L a) ε z)

theorem path_motion (hε : 0 < ε) (hz : z ∈ Good L ε V δ) {a : ι} (ha : z ∈ HitsIn L ε δ a) :
    IsMotion L ε δ (path L ε a z) := by
  set τ := hitTime (L a) ε z with hτ
  have p1 : ∀ t, t < τ → path L ε a z t = free t z := fun t ht => ite_eq_left ht
  have p2 : ∀ t, τ ≤ t → path L ε a z t = free t (scatter (L a) ε z) := fun t ht => ite_eq_right (not_lt.mpr ht)
  have hpos : (path L ε a z τ).1 = (free τ z).1 := by rw [p2 τ le_rfl]; exact scatter_hit hε ha.1
  have hcont : ‖L a (path L ε a z τ).1‖ = ε := by
    rw [hpos]; simp only [free, map_add, map_smul]; exact hit_norm hε ha.1
  have hothers : ∀ t ∈ Icc 0 δ, ∀ b, b ≠ a → ε < ‖L b (path L ε a z t).1‖ := fun t ht b hb => by
    obtain ⟨o1, o2⟩ := others_apart hL hε hz ha (Ne.symm hb)
    rcases lt_or_ge t τ with h | h
    · rw [p1 t h]; exact o1 t ⟨ht.1, h.le⟩
    · rw [p2 t h]; exact o2 t ⟨h, ht.2⟩
  have hself : ∀ t, t ≠ τ → ε < ‖L a (path L ε a z t).1‖ := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · rw [p1 t h]; simp only [free, map_add, map_smul]; exact before_hit hε ha.1 h
    · rw [p2 t h.le]; simp only [free, map_add, map_smul]; exact after_hit (hL a) hε ha.1 h
  have hdir : L a (path L ε a z τ).1 = ε • hitDir (L a) ε z := by
    rw [hpos, smul_hitDir hε]; simp only [free, map_add, map_smul, hτ]
  refine ⟨fun t ht b => ?_, fun t ht b hb => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases hb : b = a
    · subst hb
      by_cases h : t = τ
      · rw [h, hcont]
      · exact (hself t h).le
    · exact (hothers t ht b hb).le
  · have hba : b = a := by
      by_contra h; exact absurd hb (hothers t ht b h).ne'
    subst hba
    have h : t = τ := by
      by_contra h; exact absurd hb (hself t h).ne'
    rw [h, hdir, p2 τ le_rfl]
    change 0 ≤ ⟪ε • hitDir (L b) ε z, L b (scatter (L b) ε z).2⟫_ℝ
    rw [real_inner_smul_left, real_inner_comm, inner_scatter (hL b) hε ha.1]
    have := inner_hitDir_neg hε ha.1
    exact mul_nonneg hε.le (by linarith)
  · rcases lt_or_ge t τ with h | h
    · refine ⟨τ - t, by linarith, fun s hs _ => ?_⟩
      rw [p1 t h, p1 s (by linarith [hs.2]), free_free, sub_add_cancel]
    · refine ⟨1, one_pos, fun s hs _ => ?_⟩
      rw [p2 t h, p2 s (h.trans hs.1), free_free, sub_add_cancel]
  · rcases le_or_gt t τ with h | h
    · refine ⟨1, one_pos, z.2, fun s hs _ => ?_, ?_⟩
      · rw [p1 s (hs.2.trans_le h)]
        have e : (path L ε a z t).1 = (free t z).1 := by
          rcases h.eq_or_lt with h | h
          · rw [h, hpos]
          · rw [p1 t h]
        rw [e]
        change free s z = free (s - t) (free t z)
        rw [free_free, sub_add_cancel]
      · rcases h.eq_or_lt with h | h
        · right
          refine ⟨a, by rw [h]; exact hcont, hothers t ⟨ht.1.le, ht.2⟩, ?_, ?_⟩
          · rw [h, hdir, real_inner_smul_left, real_inner_comm]
            exact mul_neg_of_pos_of_neg hε (inner_hitDir_neg hε ha.1)
          · rw [h, refl, hdir, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, p2 τ le_rfl]; rfl
        · left; rw [p1 t h]; rfl
    · refine ⟨t - τ, by linarith, (scatter (L a) ε z).2, fun s hs _ => ?_, Or.inl (by rw [p2 t h.le]; rfl)⟩
      rw [p2 s (by linarith [hs.1]), p2 t h.le]
      change free s _ = free (s - t) (free t _)
      rw [free_free, sub_add_cancel]

omit hL in
theorem free_motion (hε : 0 < ε) (hz : z ∈ Good L ε V δ) (h : ¬ ∃ a, z ∈ HitsIn L ε δ a)
    (hend : ∀ a, ε < ‖L a (free δ z).1‖) : IsMotion L ε δ fun t => free t z := by
  refine ⟨fun t ht a => free_outside hε hz h ht a, fun t ht a hc => ?_, fun t _ => ⟨1, one_pos, fun s _ _ => ?_⟩,
    fun t _ => ⟨1, one_pos, z.2, fun s _ _ => ?_, Or.inl rfl⟩⟩
  · -- approaching at contact would lead inside
    by_contra hneg
    push Not at hneg
    have htδ : t < δ := ht.2.lt_of_ne fun h => by rw [h] at hc; exact absurd hc (hend a).ne'
    set y := (free t z).1
    change ⟪L a y, L a z.2⟫_ℝ < 0 at hneg
    set r := -⟪L a y, L a z.2⟫_ℝ with hr
    have hr0 : 0 < r := by linarith
    obtain ⟨s, hs0, hs1⟩ := exists_between (lt_min (sub_pos.mpr htδ) (by positivity : 0 < r / (‖L a z.2‖ ^ 2 + 1)))
    have h1 := free_outside hε hz h (t := s + t) ⟨by linarith [ht.1], by linarith [min_le_left (δ - t) (r / (‖L a z.2‖ ^ 2 + 1))]⟩ a
    rw [← free_free] at h1
    change ε ≤ ‖L a (y + s • z.2)‖ at h1
    have h2 := (sq_le_sq₀ hε.le (norm_nonneg _)).mpr h1
    rw [map_add, map_smul, norm_line, hc] at h2
    have h3 := (lt_div_iff₀ (by positivity)).mp (hs1.trans_le (min_le_right _ _))
    nlinarith
  · rw [free_free, sub_add_cancel]
  · change free s z = free (s - t) (free t z)
    rw [free_free, sub_add_cancel]

/-- **Motion on one time step.** -/
theorem step_motion (hε : 0 < ε) (hδ : 0 < δ) (hz : z ∈ Good L ε V δ) (hend : ∀ a, ε < ‖L a (stepMap L ε δ z).1‖) :
    ∃ ζ, IsMotion L ε δ ζ ∧ ζ 0 = z ∧ ζ δ = stepMap L ε δ z := by
  by_cases h : ∃ a, z ∈ HitsIn L ε δ a
  · obtain ⟨a, ha⟩ := h
    refine ⟨path L ε a z, path_motion hL hε hz ha, ?_, ?_⟩
    · rw [path, ite_eq_left ha.2.1, free_zero]
    · rw [path, ite_eq_right (not_lt.mpr ha.2.2.le), step_of_hits hL hε hz ha]
  · rw [step_of_not h] at hend ⊢
    exact ⟨_, free_motion hε hz h hend, free_zero z, rfl⟩

/-- The step keeps the speed and moves the configuration by at most `V δ`. -/
theorem step_bounds (hε : 0 < ε) (hδ : 0 ≤ δ) (hz : z ∈ Good L ε V δ) :
    ‖(stepMap L ε δ z).2‖ = ‖z.2‖ ∧ ‖(stepMap L ε δ z).1‖ ≤ ‖z.1‖ + V * δ := by
  by_cases h : ∃ a, z ∈ HitsIn L ε δ a
  · obtain ⟨a, ha⟩ := h
    rw [step_of_hits hL hε hz ha]
    have e := scatter_energy (hL a) hε ha.1
    refine ⟨e, ?_⟩
    set τ := hitTime (L a) ε z with hτ
    have h2 : (free δ (scatter (L a) ε z)).1 = z.1 + (τ • z.2 + (δ - τ) • (scatter (L a) ε z).2) := by
      have := eq_sub_of_add_eq (scatter_hit hε ha.1)
      simp only [free]; rw [this]; module
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
    rw [norm_smul, norm_smul, e, Real.norm_of_nonneg ha.2.1.le, Real.norm_of_nonneg (by linarith [ha.2.2] : 0 ≤ δ - τ)]
    nlinarith [mul_le_mul_of_nonneg_left hz.1 hδ]
  · rw [step_of_not h]
    refine ⟨rfl, (norm_add_le _ _).trans (add_le_add_right ?_ _)⟩
    rw [norm_smul, Real.norm_of_nonneg hδ, mul_comm]
    exact mul_le_mul_of_nonneg_right hz.1 hδ

/-- **The step is injective on good states.** -/
theorem step_injOn (hε : 0 < ε) : InjOn (stepMap L ε δ) (Good L ε V δ) := by
  have mixed : ∀ {z w}, z ∈ Good L ε V δ → w ∈ Good L ε V δ → ∀ {a}, z ∈ HitsIn L ε δ a →
      (¬ ∃ b, w ∈ HitsIn L ε δ b) → stepMap L ε δ z ≠ stepMap L ε δ w := fun {z w} hz hw {a} ha hb h => by
    rw [step_of_hits hL hε hz ha, step_of_not hb] at h
    have e := free_injective δ h
    obtain ⟨η, hη, hin⟩ := inside_before (hL a) hε ha.1
    obtain ⟨s, hs0, hs1⟩ := exists_between (lt_min hη ha.2.1)
    have h1 := hin s ⟨hs0, hs1.trans_le (min_le_left _ _)⟩
    have h2 := free_outside hε hw hb (t := hitTime (L a) ε z - s)
      ⟨by linarith [hs1.trans_le (min_le_right η (hitTime (L a) ε z))], by linarith [ha.2.2]⟩ a
    rw [← e] at h2
    simp only [free, map_add, map_smul] at h2
    linarith
  have diff : ∀ {z w}, z ∈ Good L ε V δ → w ∈ Good L ε V δ → ∀ {a b}, z ∈ HitsIn L ε δ a → w ∈ HitsIn L ε δ b → a ≠ b →
      hitTime (L b) ε w ≤ hitTime (L a) ε z → scatter (L a) ε z ≠ scatter (L b) ε w :=
    fun {z w} hz hw {a b} ha hb hab hle e => by
      have h1 := (others_apart hL hε hw hb (Ne.symm hab)).2 (hitTime (L a) ε z) ⟨hle, ha.2.2.le⟩
      rw [← e] at h1
      have h2 : ‖L a (free (hitTime (L a) ε z) (scatter (L a) ε z)).1‖ = ε := by
        have h3 : (free (hitTime (L a) ε z) (scatter (L a) ε z)).1 = z.1 + hitTime (L a) ε z • z.2 :=
          scatter_hit hε ha.1
        rw [h3, map_add, map_smul]; exact hit_norm hε ha.1
      linarith
  intro z hz w hw h
  by_cases h1 : ∃ a, z ∈ HitsIn L ε δ a
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ∃ b, w ∈ HitsIn L ε δ b
    · obtain ⟨b, hb⟩ := h2
      rw [step_of_hits hL hε hz ha, step_of_hits hL hε hw hb] at h
      have e := free_injective δ h
      by_cases hab : a = b
      · subst hab; exact scatter_injOn (hL a) hε ha.1 hb.1 e
      · rcases le_total (hitTime (L b) ε w) (hitTime (L a) ε z) with hle | hle
        · exact absurd e (diff hz hw ha hb hab hle)
        · exact absurd e.symm (diff hw hz hb ha (Ne.symm hab) hle)
    · exact absurd h (mixed hz hw ha h2)
  · by_cases h2 : ∃ b, w ∈ HitsIn L ε δ b
    · obtain ⟨b, hb⟩ := h2
      exact absurd h.symm (mixed hw hz hb h1)
    · rw [step_of_not h1, step_of_not h2] at h
      exact free_injective δ h

/-! ## Volume -/

variable [MeasurableSpace H] [BorelSpace H]

omit hL in
theorem free_measurePreserving (t : ℝ) : MeasurePreserving (free (H := H) t) (volume : Measure (H × H)) volume := by
  have hHaar : (volume : Measure (H × H)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let F : H × H →ₗ[ℝ] H × H :=
    { toFun := free t
      map_add' := fun p q => by simp only [free, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]; congr 1; abel
      map_smul' := fun c p => by
        simp only [free, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_add]; rw [smul_comm] }
  have h1 : |LinearMap.det F| = 1 := det_sq_of_preserves (symp H) symp_nondegenerate F fun p q => by
    change symp H (free t p) (free t q) = _
    simp only [symp_apply, free, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : LinearMap.det F ≠ 0 := fun h => by rw [h, abs_zero] at h1; exact zero_ne_one h1
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (H × H)) h2
  rw [abs_inv, h1, inv_one, ENNReal.ofReal_one, one_smul] at h3
  exact ⟨(by unfold free; fun_prop : Continuous (free (H := H) t)).measurable, h3⟩

omit hL in
theorem free_image_volume (t : ℝ) {s : Set (H × H)} (hs : MeasurableSet s) :
    MeasurableSet (free t '' s) ∧ volume (free t '' s) = volume s := by
  have e : free t '' s = free (-t) ⁻¹' s := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa [mem_preimage, free_free, free_zero] using hz
    · intro hw; exact ⟨_, hw, by rw [free_free, add_neg_cancel, free_zero]⟩
  rw [e]
  exact ⟨(free_measurePreserving (-t)).measurable hs, (free_measurePreserving (-t)).measure_preimage hs.nullMeasurableSet⟩

omit hL in
theorem scatter_image_volume {L : H →L[ℝ] E} (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p) (hε : 0 < ε)
    {s : Set (H × H)} (hs : MeasurableSet s) (hsU : s ⊆ Hits L ε) :
    MeasurableSet (scatter L ε '' s) ∧ volume (scatter L ε '' s) = volume s := by
  have hm : MeasurableSet (scatter L ε '' s) := measurable_image_of_fderivWithin hs
    (fun z hz => (scatter_differentiableAt (hsU hz)).hasFDerivAt.hasFDerivWithinAt) ((scatter_injOn hL hε).mono hsU)
  refine ⟨hm, ?_⟩
  have h1 := (scatter_measurePreserving hL hε).measure_preimage hm.nullMeasurableSet
  rw [Measure.restrict_apply hm, Measure.restrict_apply (scatter_measurable hm)] at h1
  have h2 : scatter L ε '' s ∩ Hits L ε = scatter L ε '' s :=
    inter_eq_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact scatter_mem (z := z) hL hε (hsU hz))
  have h3 : scatter L ε ⁻¹' (scatter L ε '' s) ∩ Hits L ε = s := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, e⟩, hz⟩
      have := scatter_injOn hL hε (hsU hw) hz e
      rwa [← this]
    · intro hz; exact ⟨mem_image_of_mem _ hz, hsU hz⟩
  rw [h2, h3] at h1
  exact h1.symm

omit hL in
theorem hitTime_measurable (L : H →L[ℝ] E) (ε : ℝ) : Measurable (hitTime L ε) := by
  borelize E
  have h1 : Measurable fun z : H × H => L z.1 := (by fun_prop : Continuous fun z : H × H => L z.1).measurable
  have h2 : Measurable fun z : H × H => L z.2 := (by fun_prop : Continuous fun z : H × H => L z.2).measurable
  unfold hitTime disc
  exact ((h1.inner h2).neg.sub (((h1.inner h2).pow_const 2).sub ((h2.norm.pow_const 2).mul
    ((h1.norm.pow_const 2).sub_const _))).sqrt).div (h2.norm.pow_const 2)

omit hL in
theorem hitsIn_measurable (a : ι) : MeasurableSet (HitsIn L ε δ a) :=
  hits_isOpen.measurableSet.inter ((hitTime_measurable (L a) ε) measurableSet_Ioo)

omit hL in
theorem good_measurable [Countable ι] : MeasurableSet (Good L ε V δ) := by
  have hn : ∀ a, Measurable fun z : H × H => ‖L a z.1‖ := fun a =>
    (by fun_prop : Continuous fun z : H × H => ‖L a z.1‖).measurable
  have e : Good L ε V δ = {z | ‖z.2‖ ≤ V} ∩ ((⋂ a, {z | ε < ‖L a z.1‖}) ∩
      ⋂ a, ⋂ b, {z | a ≠ b → ‖L a z.1‖ ≤ ε + 2 * V * δ → ε + 2 * V * δ < ‖L b z.1‖}) := by
    ext z; simp [Good]
  rw [e]
  refine (measurableSet_le measurable_snd.norm measurable_const).inter
    ((MeasurableSet.iInter fun a => measurableSet_lt measurable_const (hn a)).inter
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_))
  have : {z : H × H | a ≠ b → ‖L a z.1‖ ≤ ε + 2 * V * δ → ε + 2 * V * δ < ‖L b z.1‖} =
      {_z | a ≠ b}ᶜ ∪ ({z | ‖L a z.1‖ ≤ ε + 2 * V * δ}ᶜ ∪ {z | ε + 2 * V * δ < ‖L b z.1‖}) := by
    ext z; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  rw [this]
  exact (MeasurableSet.const _).compl.union ((measurableSet_le (hn a) measurable_const).compl.union
    (measurableSet_lt measurable_const (hn b)))

omit hL in
theorem step_measurable [Countable ι] (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p) (hε : 0 < ε)
    {B : Set (H × H)} (hB : MeasurableSet B) : MeasurableSet (Good L ε V δ ∩ stepMap L ε δ ⁻¹' B) := by
  have hf : Measurable (free (H := H) δ) := (free_measurePreserving δ).measurable
  have e : Good L ε V δ ∩ stepMap L ε δ ⁻¹' B =
      (⋃ a, Good L ε V δ ∩ HitsIn L ε δ a ∩ (fun z => free δ (scatter (L a) ε z)) ⁻¹' B) ∪
        ((Good L ε V δ \ ⋃ a, HitsIn L ε δ a) ∩ free δ ⁻¹' B) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨hz, hB⟩
      by_cases h : ∃ a, z ∈ HitsIn L ε δ a
      · obtain ⟨a, ha⟩ := h
        rw [step_of_hits hL hε hz ha] at hB
        exact Or.inl ⟨a, ⟨hz, ha⟩, hB⟩
      · rw [step_of_not h] at hB; exact Or.inr ⟨⟨hz, h⟩, hB⟩
    · rintro (⟨a, ⟨hz, ha⟩, hB⟩ | ⟨⟨hz, h⟩, hB⟩)
      · rw [step_of_hits hL hε hz ha]; exact ⟨hz, hB⟩
      · rw [step_of_not h]; exact ⟨hz, hB⟩
  rw [e]
  exact (MeasurableSet.iUnion fun a => (good_measurable.inter (hitsIn_measurable a)).inter
    ((hf.comp scatter_measurable) hB)).union
    ((good_measurable.diff (MeasurableSet.iUnion fun a => hitsIn_measurable a)).inter (hf hB))

/-- **The step preserves volume**: a measurable set of good states and its image have the same volume. -/
theorem step_image_volume [Countable ι] (hε : 0 < ε) {G : Set (H × H)} (hGm : MeasurableSet G)
    (hGG : G ⊆ Good L ε V δ) :
    MeasurableSet (stepMap L ε δ '' G) ∧ volume (stepMap L ε δ '' G) = volume G := by
  -- pieces according to the colliding pair
  let P : Option ι → Set (H × H) := fun o => o.elim (G \ ⋃ a, HitsIn L ε δ a) fun a => G ∩ HitsIn L ε δ a
  have hPG : ∀ o, P o ⊆ G := fun o => by cases o; exacts [sdiff_subset, inter_subset_left]
  have hPm : ∀ o, MeasurableSet (P o) := fun o => by
    cases o
    · exact hGm.diff (MeasurableSet.iUnion fun a => hitsIn_measurable a)
    · exact hGm.inter (hitsIn_measurable _)
  have hcov : G ⊆ ⋃ o, P o := fun z hz => by
    by_cases h : ∃ a, z ∈ HitsIn L ε δ a
    · obtain ⟨a, ha⟩ := h; exact mem_iUnion.mpr ⟨some a, hz, ha⟩
    · exact mem_iUnion.mpr ⟨none, hz, by simpa using h⟩
  have himg : ∀ o, MeasurableSet (stepMap L ε δ '' P o) ∧ volume (stepMap L ε δ '' P o) = volume (P o) := fun o => by
    cases o with
    | none =>
      have e : stepMap L ε δ '' P none = free δ '' P none := image_congr fun z hz => step_of_not (by
        have := hz.2; simpa using this)
      rw [e]; exact free_image_volume δ (hPm none)
    | some a =>
      have e : stepMap L ε δ '' P (some a) = free δ '' (scatter (L a) ε '' P (some a)) := by
        rw [image_image]; exact image_congr fun z hz => step_of_hits hL hε (hGG hz.1) hz.2
      have h1 := scatter_image_volume (hL a) hε (hPm (some a)) fun z hz => hz.2.1
      have h2 := free_image_volume δ h1.1
      rw [e]; exact ⟨h2.1, h2.2.trans h1.2⟩
  have hPd : Pairwise (Function.onFun Disjoint P) := fun o o' hoo => by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    cases o with
    | none =>
      cases o' with
      | none => exact hoo rfl
      | some b => exact hz.2 (mem_iUnion.mpr ⟨b, hz'.2⟩)
    | some a =>
      cases o' with
      | none => exact hz'.2 (mem_iUnion.mpr ⟨a, hz.2⟩)
      | some b => exact hoo (congrArg some (hits_unique hL hε (hGG hz.1) hz.2 hz'.2))
  have hd : Pairwise (Function.onFun Disjoint fun o => stepMap L ε δ '' P o) := fun o o' hoo => by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have e' : w = z := step_injOn hL hε (hGG (hPG o' hw)) (hGG (hPG o hz)) e
    subst e'
    exact Set.disjoint_left.mp (hPd hoo) hz hw
  have hU : ⋃ o, P o = G := Subset.antisymm (iUnion_subset hPG) hcov
  have hI : stepMap L ε δ '' G = ⋃ o, stepMap L ε δ '' P o := by rw [← image_iUnion, hU]
  rw [hI]
  refine ⟨MeasurableSet.iUnion fun o => (himg o).1, ?_⟩
  rw [measure_iUnion hd fun o => (himg o).1, tsum_congr fun o => (himg o).2, ← measure_iUnion hPd hPm, hU]

/-- The good states that the step sends into `B` have at most the volume of `B`. -/
theorem step_volume [Countable ι] (hε : 0 < ε) {B : Set (H × H)} (hB : MeasurableSet B) :
    volume (Good L ε V δ ∩ stepMap L ε δ ⁻¹' B) ≤ volume B := by
  rw [← (step_image_volume hL hε (step_measurable hL hε hB) inter_subset_left).2]
  exact measure_mono (image_subset_iff.mpr fun z hz => hz.2)

end Step

/-! ## The family for `N` spheres -/

/-- All pairs `i < j`. -/
abbrev Pair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- Relative positions of all pairs. -/
noncomputable def pairs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : ℕ) (a : Pair N) :
    Conf E N →L[ℝ] E := pairL E a.1.1 a.1.2

theorem pairs_adjoint {N : ℕ} (a : Pair N) (p : E) : pairs E N a ((pairs E N a).adjoint p) = (2 : ℝ) • p :=
  pairL_pairL_adjoint a.2.ne p

end PhysChem.Kinetic
