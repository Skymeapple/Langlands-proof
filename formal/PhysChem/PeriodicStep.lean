import PhysChem.ShortStep

/-!
# Hard sphere motion on a short time step, with displaced obstacles

`ShortStep.lean` for obstacles `‖L a x - κ a‖ < ε`. Spheres on a torus are periodic spheres in space: there is one
obstacle for every pair and every period `κ`. The results and proofs are those of `ShortStep.lean`, which is the
case `κ = 0`; the facts about one obstacle follow from those in `Scattering.lean` by a translation.
-/

namespace PhysChem.Kinetic.Torus

open MeasureTheory Filter Topology Module Set
open scoped InnerProductSpace

variable {H E ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Relative position of a pair, seen from the period `κ`. -/
def gap (L : H →L[ℝ] E) (κ : E) (x : H) : E := L x - κ

/-- The reflected velocity at contact. -/
noncomputable def refl (L : H →L[ℝ] E) (κ : E) (ε : ℝ) (x v : H) : H :=
  v - ⟪L v, ε⁻¹ • gap L κ x⟫_ℝ • L.adjoint (ε⁻¹ • gap L κ x)

/-- **Motion of hard spheres** on `[0, T]`, with the velocity after the collision at collision times. -/
structure IsMotion (L : ι → H →L[ℝ] E) (κ : ι → E) (ε T : ℝ) (ζ : ℝ → H × H) : Prop where
  /-- No overlap. -/
  outside : ∀ t ∈ Icc 0 T, ∀ a, ε ≤ ‖gap (L a) (κ a) (ζ t).1‖
  /-- Spheres in contact do not approach each other (collisions have been carried out). -/
  leaving : ∀ t ∈ Icc 0 T, ∀ a, ‖gap (L a) (κ a) (ζ t).1‖ = ε → 0 ≤ ⟪gap (L a) (κ a) (ζ t).1, L a (ζ t).2⟫_ℝ
  /-- After every time there is free flight for a while. -/
  after : ∀ t ∈ Ico 0 T, ∃ η > 0, ∀ s ∈ Ico t (t + η), s ≤ T → ζ s = free (s - t) (ζ t)
  /-- Before every time there is free flight for a while, and then either nothing happens or one pair collides. -/
  before : ∀ t ∈ Ioc 0 T, ∃ η > 0, ∃ v : H,
    (∀ s ∈ Ioo (t - η) t, 0 ≤ s → ζ s = free (s - t) ((ζ t).1, v)) ∧
    (v = (ζ t).2 ∨ ∃ a, ‖gap (L a) (κ a) (ζ t).1‖ = ε ∧ (∀ b, b ≠ a → ε < ‖gap (L b) (κ b) (ζ t).1‖) ∧ ⟪gap (L a) (κ a) (ζ t).1, L a v⟫_ℝ < 0 ∧
      (ζ t).2 = refl (L a) (κ a) ε (ζ t).1 v)

/-- **Uniqueness**: a motion is determined by its initial state. -/
theorem motion_unique {L : ι → H →L[ℝ] E} {κ : ι → E} {ε T : ℝ} {ζ ξ : ℝ → H × H} (hζ : IsMotion L κ ε T ζ) (hξ : IsMotion L κ ε T ξ)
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

/-! ## One displaced obstacle

`‖L x - κ‖ < ε` is the obstacle `‖L x‖ < ε` of `Scattering.lean`, translated by `L* κ / 2`. -/

section One

/-- Translation that centres the obstacle. -/
noncomputable def sh (L : H →L[ℝ] E) (κ : E) (z : H × H) : H × H := (z.1 - L.adjoint ((1 / 2 : ℝ) • κ), z.2)

/-- The inverse translation. -/
noncomputable def unsh (L : H →L[ℝ] E) (κ : E) (z : H × H) : H × H := (z.1 + L.adjoint ((1 / 2 : ℝ) • κ), z.2)

/-- States whose free trajectory meets the displaced obstacle. -/
noncomputable def Hits (L : H →L[ℝ] E) (κ : E) (ε : ℝ) : Set (H × H) := sh L κ ⁻¹' Kinetic.Hits L ε

/-- Time of contact. -/
noncomputable def hitTime (L : H →L[ℝ] E) (κ : E) (ε : ℝ) (z : H × H) : ℝ := Kinetic.hitTime L ε (sh L κ z)

/-- Direction at contact. -/
noncomputable def hitDir (L : H →L[ℝ] E) (κ : E) (ε : ℝ) (z : H × H) : E := Kinetic.hitDir L ε (sh L κ z)

/-- The outgoing free trajectory, extended back to time 0. -/
noncomputable def scatter (L : H →L[ℝ] E) (κ : E) (ε : ℝ) (z : H × H) : H × H :=
  unsh L κ (Kinetic.scatter L ε (sh L κ z))

variable {L : H →L[ℝ] E} {κ : E} {ε : ℝ} {z : H × H}

theorem sh_unsh (z : H × H) : sh L κ (unsh L κ z) = z := by simp [sh, unsh]

theorem unsh_sh (z : H × H) : unsh L κ (sh L κ z) = z := by simp [sh, unsh]

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
theorem gap_add (x v : H) (t : ℝ) : gap L κ (x + t • v) = gap L κ x + t • L v := by
  simp only [gap, map_add, map_smul]; abel

variable (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p)
include hL

theorem L_sh (x : H) : L (x - L.adjoint ((1 / 2 : ℝ) • κ)) = gap L κ x := by
  rw [map_sub, hL, smul_smul]; norm_num [gap]

theorem gap_unsh (w : H × H) : gap L κ (unsh L κ w).1 = L w.1 := by
  rw [← L_sh hL]; change L (sh L κ (unsh L κ w)).1 = _; rw [sh_unsh]

theorem enters (hε : 0 < ε) (h0 : ε < ‖gap L κ z.1‖) {t : ℝ} (ht : 0 < t) (h1 : ‖gap L κ z.1 + t • L z.2‖ < ε) :
    z ∈ Hits L κ ε ∧ 0 < hitTime L κ ε z ∧ hitTime L κ ε z < t := by
  rw [← L_sh hL] at h0 h1
  exact Kinetic.enters (z := sh L κ z) hε h0 ht h1

theorem hit_norm (hε : 0 < ε) (h : z ∈ Hits L κ ε) : ‖gap L κ z.1 + hitTime L κ ε z • L z.2‖ = ε := by
  rw [← L_sh hL]; exact Kinetic.hit_norm (z := sh L κ z) hε h

theorem before_hit (hε : 0 < ε) (h : z ∈ Hits L κ ε) {t : ℝ} (ht : t < hitTime L κ ε z) :
    ε < ‖gap L κ z.1 + t • L z.2‖ := by
  have ht' : t < Kinetic.hitTime L ε (sh L κ z) := ht
  have h1 := Kinetic.before_hit (L := L) (z := sh L κ z) hε h ht'
  rw [← L_sh hL]; exact h1

theorem after_hit (hε : 0 < ε) (h : z ∈ Hits L κ ε) {t : ℝ} (ht : hitTime L κ ε z < t) :
    ε < ‖gap L κ (scatter L κ ε z).1 + t • L (scatter L κ ε z).2‖ := by
  have h1 : gap L κ (scatter L κ ε z).1 = L (Kinetic.scatter L ε (sh L κ z)).1 := gap_unsh hL _
  rw [h1]; exact Kinetic.after_hit (L := L) (z := sh L κ z) hL hε h ht

theorem smul_hitDir (hε : 0 < ε) : ε • hitDir L κ ε z = gap L κ z.1 + hitTime L κ ε z • L z.2 := by
  rw [← L_sh hL]; exact Kinetic.smul_hitDir (z := sh L κ z) hε

omit hL in
theorem inner_hitDir_neg (hε : 0 < ε) (h : z ∈ Hits L κ ε) : ⟪L z.2, hitDir L κ ε z⟫_ℝ < 0 :=
  Kinetic.inner_hitDir_neg (z := sh L κ z) hε h

theorem inner_scatter (hε : 0 < ε) (h : z ∈ Hits L κ ε) :
    ⟪L (scatter L κ ε z).2, hitDir L κ ε z⟫_ℝ = -⟪L z.2, hitDir L κ ε z⟫_ℝ :=
  Kinetic.inner_scatter (L := L) (ε := ε) (z := sh L κ z) hL hε h

theorem scatter_energy (hε : 0 < ε) (h : z ∈ Hits L κ ε) : ‖(scatter L κ ε z).2‖ = ‖z.2‖ :=
  Kinetic.scatter_energy (z := sh L κ z) hL hε h

omit hL in
theorem scatter_hit (hε : 0 < ε) (h : z ∈ Hits L κ ε) :
    (scatter L κ ε z).1 + hitTime L κ ε z • (scatter L κ ε z).2 = z.1 + hitTime L κ ε z • z.2 := by
  have h1 : (Kinetic.scatter L ε (sh L κ z)).1 + hitTime L κ ε z • (Kinetic.scatter L ε (sh L κ z)).2 =
      (sh L κ z).1 + hitTime L κ ε z • (sh L κ z).2 := Kinetic.scatter_hit (z := sh L κ z) hε h
  simp only [scatter, unsh]
  rw [add_right_comm, h1]; simp only [sh]; abel

theorem scatter_injOn (hε : 0 < ε) : InjOn (scatter L κ ε) (Hits L κ ε) := fun z hz w hw h => by
  have h1 := congrArg (sh L κ) h
  rw [scatter, scatter, sh_unsh, sh_unsh] at h1
  have h2 := congrArg (unsh L κ) (Kinetic.scatter_injOn hL hε hz hw h1)
  rwa [unsh_sh, unsh_sh] at h2

theorem inside_before (hε : 0 < ε) (h : z ∈ Hits L κ ε) : ∃ η > 0, ∀ s ∈ Ioo 0 η,
    ‖gap L κ (scatter L κ ε z).1 + (hitTime L κ ε z - s) • L (scatter L κ ε z).2‖ < ε := by
  rw [scatter, gap_unsh hL]; exact Kinetic.inside_before (z := sh L κ z) hL hε h

omit hL
variable [MeasurableSpace H] [BorelSpace H]

theorem sh_measurePreserving (L : H →L[ℝ] E) (κ : E) : MeasurePreserving (sh L κ) (volume : Measure (H × H)) volume :=
  (measurePreserving_sub_right volume _).prod (MeasurePreserving.id volume)

theorem unsh_measurePreserving (L : H →L[ℝ] E) (κ : E) :
    MeasurePreserving (unsh L κ) (volume : Measure (H × H)) volume :=
  (measurePreserving_add_right volume _).prod (MeasurePreserving.id volume)

theorem scatter_measurable : Measurable (scatter L κ ε) :=
  (unsh_measurePreserving L κ).measurable.comp (Kinetic.scatter_measurable.comp (sh_measurePreserving L κ).measurable)

theorem scatter_image_volume (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p) (hε : 0 < ε)
    {s : Set (H × H)} (hs : MeasurableSet s) (hsU : s ⊆ Hits L κ ε) :
    MeasurableSet (scatter L κ ε '' s) ∧ volume (scatter L κ ε '' s) = volume s := by
  have e1 : sh L κ '' s = unsh L κ ⁻¹' s :=
    congrFun (image_eq_preimage_of_inverse (f := sh L κ) (g := unsh L κ) unsh_sh sh_unsh) s
  have e2 : ∀ t : Set (H × H), unsh L κ '' t = sh L κ ⁻¹' t := fun t =>
    congrFun (image_eq_preimage_of_inverse (f := unsh L κ) (g := sh L κ) sh_unsh unsh_sh) t
  have m1 : MeasurableSet (sh L κ '' s) := by rw [e1]; exact (unsh_measurePreserving L κ).measurable hs
  have h1 := Kinetic.scatter_image_volume hL hε m1 (image_subset_iff.mpr hsU)
  have e3 : scatter L κ ε '' s = sh L κ ⁻¹' (Kinetic.scatter L ε '' (sh L κ '' s)) := by
    rw [← e2, image_image, image_image]; rfl
  rw [e3]
  refine ⟨(sh_measurePreserving L κ).measurable h1.1, ?_⟩
  rw [(sh_measurePreserving L κ).measure_preimage h1.1.nullMeasurableSet, h1.2, e1,
    (unsh_measurePreserving L κ).measure_preimage hs.nullMeasurableSet]

end One

/-! ## The step -/

/-- States with speed at most `V`, no contact, and at most one pair within `2 V δ` of contact. -/
def Good (L : ι → H →L[ℝ] E) (κ : ι → E) (ε V δ : ℝ) : Set (H × H) :=
  {z | ‖z.2‖ ≤ V ∧ (∀ a, ε < ‖gap (L a) (κ a) z.1‖) ∧
    ∀ a b, a ≠ b → ‖gap (L a) (κ a) z.1‖ ≤ ε + 2 * V * δ → ε + 2 * V * δ < ‖gap (L b) (κ b) z.1‖}

/-- The pair `a` collides before time `δ`. -/
def HitsIn (L : ι → H →L[ℝ] E) (κ : ι → E) (ε δ : ℝ) (a : ι) : Set (H × H) :=
  {z | z ∈ Hits (L a) (κ a) ε ∧ hitTime (L a) (κ a) ε z ∈ Ioo 0 δ}

open Classical in
/-- The state after time `δ`. -/
noncomputable def stepMap (L : ι → H →L[ℝ] E) (κ : ι → E) (ε δ : ℝ) (z : H × H) : H × H :=
  if h : ∃ a, z ∈ HitsIn L κ ε δ a then free δ (scatter (L h.choose) (κ h.choose) ε z) else free δ z

section Step

variable {L : ι → H →L[ℝ] E} {κ : ι → E} {ε V δ : ℝ} {z : H × H} (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p)
include hL

/-- The distance of a pair changes at most at speed `2 V`. -/
theorem dist_move (a : ι) {x y : H} {d : ℝ} (h : ‖y - x‖ ≤ V * d) : ‖gap (L a) (κ a) x‖ ≤ ‖gap (L a) (κ a) y‖ + 2 * V * d ∧
    ‖gap (L a) (κ a) y‖ ≤ ‖gap (L a) (κ a) x‖ + 2 * V * d := by
  have h1 := norm_L_le (hL a) (y - x)
  have h0 : L a (y - x) = gap (L a) (κ a) y - gap (L a) (κ a) x := by rw [map_sub, gap, gap]; abel
  rw [h0] at h1
  have h2 := norm_sub_norm_le (gap (L a) (κ a) y) (gap (L a) (κ a) x)
  have h3 := norm_sub_norm_le (gap (L a) (κ a) x) (gap (L a) (κ a) y)
  rw [norm_sub_rev] at h3
  constructor <;> linarith

theorem close_of_hits (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) {a : ι} (ha : z ∈ HitsIn L κ ε δ a) :
    ‖gap (L a) (κ a) z.1‖ ≤ ε + 2 * V * δ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hz.1
  have h1 := hit_norm (hL _) hε ha.1
  have h2 := (dist_move hL (κ := κ) a (x := z.1) (y := z.1 + hitTime (L a) (κ a) ε z • z.2) (V := V) (d := hitTime (L a) (κ a) ε z) (by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.2.1.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hz.1 ha.2.1.le)).1
  rw [gap_add, h1] at h2
  have := mul_le_mul_of_nonneg_left ha.2.2.le (by positivity : 0 ≤ 2 * V)
  linarith

theorem hits_unique (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) {a b : ι} (ha : z ∈ HitsIn L κ ε δ a) (hb : z ∈ HitsIn L κ ε δ b) :
    a = b := by
  by_contra hab
  exact absurd (close_of_hits hL hε hz hb) (not_le.mpr (hz.2.2 a b hab (close_of_hits hL hε hz ha)))

theorem step_of_hits (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) {a : ι} (ha : z ∈ HitsIn L κ ε δ a) :
    stepMap L κ ε δ z = free δ (scatter (L a) (κ a) ε z) := by
  have h : ∃ a, z ∈ HitsIn L κ ε δ a := ⟨a, ha⟩
  rw [stepMap, dite_eq_left h, hits_unique hL hε hz h.choose_spec ha]

omit hL in
theorem step_of_not (h : ¬ ∃ a, z ∈ HitsIn L κ ε δ a) : stepMap L κ ε δ z = free δ z := by rw [stepMap, dite_eq_right h]

/-- Without a collision the free trajectory stays outside all obstacles. -/
theorem free_outside (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) (h : ¬ ∃ a, z ∈ HitsIn L κ ε δ a) {t : ℝ} (ht : t ∈ Icc 0 δ)
    (a : ι) : ε ≤ ‖gap (L a) (κ a) (free t z).1‖ := by
  by_contra hlt
  push Not at hlt
  simp only [free, gap_add] at hlt
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul, add_zero] at hlt
    exact absurd hlt (not_lt.mpr (hz.2.1 a).le)
  · obtain ⟨h1, h2, h3⟩ := enters (hL a) hε (hz.2.1 a) h0 hlt
    exact h ⟨a, h1, h2, h3.trans_le ht.2⟩

/-- During a collision of the pair `a` every other pair stays apart. -/
theorem others_apart (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) {a b : ι} (ha : z ∈ HitsIn L κ ε δ a) (hab : a ≠ b) :
    (∀ t ∈ Icc 0 (hitTime (L a) (κ a) ε z), ε < ‖gap (L b) (κ b) (free t z).1‖) ∧
    ∀ t ∈ Icc (hitTime (L a) (κ a) ε z) δ, ε < ‖gap (L b) (κ b) (free t (scatter (L a) (κ a) ε z)).1‖ := by
  have hV : 0 ≤ V := (norm_nonneg _).trans hz.1
  have hb := hz.2.2 a b hab (close_of_hits hL hε hz ha)
  have key : ∀ y t, t ≤ δ → ‖y - z.1‖ ≤ V * t → ε < ‖gap (L b) (κ b) y‖ := fun y t ht hy => by
    have h1 := (dist_move hL (κ := κ) b hy).1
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
    set τ := hitTime (L a) (κ a) ε z
    have e : (free t (scatter (L a) (κ a) ε z)).1 - z.1 = τ • z.2 + (t - τ) • (scatter (L a) (κ a) ε z).2 := by
      have := scatter_hit hε ha.1
      change _ + τ • _ = _ + τ • _ at this
      have h2 : (scatter (L a) (κ a) ε z).1 = z.1 + τ • z.2 - τ • (scatter (L a) (κ a) ε z).2 := eq_sub_of_add_eq this
      simp only [free]; rw [h2]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, scatter_energy (hL a) hε ha.1, Real.norm_of_nonneg ha.2.1.le,
      Real.norm_of_nonneg (by linarith [ht.1] : 0 ≤ t - τ)]
    nlinarith [hz.1, mul_le_mul_of_nonneg_left hz.1 (ha.2.1.le.trans ht.1)]

open Classical in
/-- The motion during the step, for a collision of the pair `a`. -/
noncomputable def path (L : ι → H →L[ℝ] E) (κ : ι → E) (ε : ℝ) (a : ι) (z : H × H) (t : ℝ) : H × H :=
  if t < hitTime (L a) (κ a) ε z then free t z else free t (scatter (L a) (κ a) ε z)

theorem path_motion (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) {a : ι} (ha : z ∈ HitsIn L κ ε δ a) :
    IsMotion L κ ε δ (path L κ ε a z) := by
  set τ := hitTime (L a) (κ a) ε z with hτ
  have p1 : ∀ t, t < τ → path L κ ε a z t = free t z := fun t ht => ite_eq_left ht
  have p2 : ∀ t, τ ≤ t → path L κ ε a z t = free t (scatter (L a) (κ a) ε z) := fun t ht => ite_eq_right (not_lt.mpr ht)
  have hpos : (path L κ ε a z τ).1 = (free τ z).1 := by rw [p2 τ le_rfl]; exact scatter_hit hε ha.1
  have hcont : ‖gap (L a) (κ a) (path L κ ε a z τ).1‖ = ε := by
    rw [hpos]; simp only [free, gap_add]; exact hit_norm (hL _) hε ha.1
  have hothers : ∀ t ∈ Icc 0 δ, ∀ b, b ≠ a → ε < ‖gap (L b) (κ b) (path L κ ε a z t).1‖ := fun t ht b hb => by
    obtain ⟨o1, o2⟩ := others_apart hL hε hz ha (Ne.symm hb)
    rcases lt_or_ge t τ with h | h
    · rw [p1 t h]; exact o1 t ⟨ht.1, h.le⟩
    · rw [p2 t h]; exact o2 t ⟨h, ht.2⟩
  have hself : ∀ t, t ≠ τ → ε < ‖gap (L a) (κ a) (path L κ ε a z t).1‖ := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · rw [p1 t h]; simp only [free, gap_add]; exact before_hit (hL _) hε ha.1 h
    · rw [p2 t h.le]; simp only [free, gap_add]; exact after_hit (hL a) hε ha.1 h
  have hdir : gap (L a) (κ a) (path L κ ε a z τ).1 = ε • hitDir (L a) (κ a) ε z := by
    rw [hpos, smul_hitDir (hL _) hε]; simp only [free, gap_add, hτ]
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
    change 0 ≤ ⟪ε • hitDir (L b) (κ b) ε z, L b (scatter (L b) (κ b) ε z).2⟫_ℝ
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
        have e : (path L κ ε a z t).1 = (free t z).1 := by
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
    · refine ⟨t - τ, by linarith, (scatter (L a) (κ a) ε z).2, fun s hs _ => ?_, Or.inl (by rw [p2 t h.le]; rfl)⟩
      rw [p2 s (by linarith [hs.1]), p2 t h.le]
      change free s _ = free (s - t) (free t _)
      rw [free_free, sub_add_cancel]

theorem free_motion (hε : 0 < ε) (hz : z ∈ Good L κ ε V δ) (h : ¬ ∃ a, z ∈ HitsIn L κ ε δ a)
    (hend : ∀ a, ε < ‖gap (L a) (κ a) (free δ z).1‖) : IsMotion L κ ε δ fun t => free t z := by
  refine ⟨fun t ht a => free_outside hL hε hz h ht a, fun t ht a hc => ?_, fun t _ => ⟨1, one_pos, fun s _ _ => ?_⟩,
    fun t _ => ⟨1, one_pos, z.2, fun s _ _ => ?_, Or.inl rfl⟩⟩
  · -- approaching at contact would lead inside
    by_contra hneg
    push Not at hneg
    have htδ : t < δ := ht.2.lt_of_ne fun h => by rw [h] at hc; exact absurd hc (hend a).ne'
    set y := (free t z).1
    change ⟪gap (L a) (κ a) y, L a z.2⟫_ℝ < 0 at hneg
    set r := -⟪gap (L a) (κ a) y, L a z.2⟫_ℝ with hr
    have hr0 : 0 < r := by linarith
    obtain ⟨s, hs0, hs1⟩ := exists_between (lt_min (sub_pos.mpr htδ) (by positivity : 0 < r / (‖L a z.2‖ ^ 2 + 1)))
    have h1 := free_outside hL hε hz h (t := s + t) ⟨by linarith [ht.1], by linarith [min_le_left (δ - t) (r / (‖L a z.2‖ ^ 2 + 1))]⟩ a
    rw [← free_free] at h1
    change ε ≤ ‖gap (L a) (κ a) (y + s • z.2)‖ at h1
    have h2 := (sq_le_sq₀ hε.le (norm_nonneg _)).mpr h1
    rw [gap_add, norm_line, hc] at h2
    have h3 := (lt_div_iff₀ (by positivity)).mp (hs1.trans_le (min_le_right _ _))
    nlinarith
  · rw [free_free, sub_add_cancel]
  · change free s z = free (s - t) (free t z)
    rw [free_free, sub_add_cancel]

/-- **Motion on one time step.** -/
theorem step_motion (hε : 0 < ε) (hδ : 0 < δ) (hz : z ∈ Good L κ ε V δ) (hend : ∀ a, ε < ‖gap (L a) (κ a) (stepMap L κ ε δ z).1‖) :
    ∃ ζ, IsMotion L κ ε δ ζ ∧ ζ 0 = z ∧ ζ δ = stepMap L κ ε δ z := by
  by_cases h : ∃ a, z ∈ HitsIn L κ ε δ a
  · obtain ⟨a, ha⟩ := h
    refine ⟨path L κ ε a z, path_motion hL hε hz ha, ?_, ?_⟩
    · rw [path, ite_eq_left ha.2.1, free_zero]
    · rw [path, ite_eq_right (not_lt.mpr ha.2.2.le), step_of_hits hL hε hz ha]
  · rw [step_of_not h] at hend ⊢
    exact ⟨_, free_motion hL hε hz h hend, free_zero z, rfl⟩

/-- The step keeps the speed and moves the configuration by at most `V δ`. -/
theorem step_bounds (hε : 0 < ε) (hδ : 0 ≤ δ) (hz : z ∈ Good L κ ε V δ) :
    ‖(stepMap L κ ε δ z).2‖ = ‖z.2‖ ∧ ‖(stepMap L κ ε δ z).1‖ ≤ ‖z.1‖ + V * δ := by
  by_cases h : ∃ a, z ∈ HitsIn L κ ε δ a
  · obtain ⟨a, ha⟩ := h
    rw [step_of_hits hL hε hz ha]
    have e := scatter_energy (hL a) hε ha.1
    refine ⟨e, ?_⟩
    set τ := hitTime (L a) (κ a) ε z with hτ
    have h2 : (free δ (scatter (L a) (κ a) ε z)).1 = z.1 + (τ • z.2 + (δ - τ) • (scatter (L a) (κ a) ε z).2) := by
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
theorem step_injOn (hε : 0 < ε) : InjOn (stepMap L κ ε δ) (Good L κ ε V δ) := by
  have mixed : ∀ {z w}, z ∈ Good L κ ε V δ → w ∈ Good L κ ε V δ → ∀ {a}, z ∈ HitsIn L κ ε δ a →
      (¬ ∃ b, w ∈ HitsIn L κ ε δ b) → stepMap L κ ε δ z ≠ stepMap L κ ε δ w := fun {z w} hz hw {a} ha hb h => by
    rw [step_of_hits hL hε hz ha, step_of_not hb] at h
    have e := free_injective δ h
    obtain ⟨η, hη, hin⟩ := inside_before (hL a) hε ha.1
    obtain ⟨s, hs0, hs1⟩ := exists_between (lt_min hη ha.2.1)
    have h1 := hin s ⟨hs0, hs1.trans_le (min_le_left _ _)⟩
    have h2 := free_outside hL hε hw hb (t := hitTime (L a) (κ a) ε z - s)
      ⟨by linarith [hs1.trans_le (min_le_right η (hitTime (L a) (κ a) ε z))], by linarith [ha.2.2]⟩ a
    rw [← e] at h2
    simp only [free, gap_add] at h2
    linarith
  have diff : ∀ {z w}, z ∈ Good L κ ε V δ → w ∈ Good L κ ε V δ → ∀ {a b}, z ∈ HitsIn L κ ε δ a → w ∈ HitsIn L κ ε δ b → a ≠ b →
      hitTime (L b) (κ b) ε w ≤ hitTime (L a) (κ a) ε z → scatter (L a) (κ a) ε z ≠ scatter (L b) (κ b) ε w :=
    fun {z w} hz hw {a b} ha hb hab hle e => by
      have h1 := (others_apart hL hε hw hb (Ne.symm hab)).2 (hitTime (L a) (κ a) ε z) ⟨hle, ha.2.2.le⟩
      rw [← e] at h1
      have h2 : ‖gap (L a) (κ a) (free (hitTime (L a) (κ a) ε z) (scatter (L a) (κ a) ε z)).1‖ = ε := by
        have h3 : (free (hitTime (L a) (κ a) ε z) (scatter (L a) (κ a) ε z)).1 = z.1 + hitTime (L a) (κ a) ε z • z.2 :=
          scatter_hit hε ha.1
        rw [h3, gap_add]; exact hit_norm (hL _) hε ha.1
      linarith
  intro z hz w hw h
  by_cases h1 : ∃ a, z ∈ HitsIn L κ ε δ a
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ∃ b, w ∈ HitsIn L κ ε δ b
    · obtain ⟨b, hb⟩ := h2
      rw [step_of_hits hL hε hz ha, step_of_hits hL hε hw hb] at h
      have e := free_injective δ h
      by_cases hab : a = b
      · subst hab; exact scatter_injOn (hL a) hε ha.1 hb.1 e
      · rcases le_total (hitTime (L b) (κ b) ε w) (hitTime (L a) (κ a) ε z) with hle | hle
        · exact absurd e (diff hz hw ha hb hab hle)
        · exact absurd e.symm (diff hw hz hb ha (Ne.symm hab) hle)
    · exact absurd h (mixed hz hw ha h2)
  · by_cases h2 : ∃ b, w ∈ HitsIn L κ ε δ b
    · obtain ⟨b, hb⟩ := h2
      exact absurd h.symm (mixed hw hz hb h1)
    · rw [step_of_not h1, step_of_not h2] at h
      exact free_injective δ h

/-! ## Volume -/

variable [MeasurableSpace H] [BorelSpace H]

omit hL in
theorem hitsIn_measurable (a : ι) : MeasurableSet (HitsIn L κ ε δ a) :=
  ((sh_measurePreserving (L a) (κ a)).measurable Kinetic.hits_isOpen.measurableSet).inter
    (((Kinetic.hitTime_measurable (L a) ε).comp (sh_measurePreserving (L a) (κ a)).measurable) measurableSet_Ioo)

omit hL [FiniteDimensional ℝ E] in
theorem good_measurable [Countable ι] : MeasurableSet (Good L κ ε V δ) := by
  have hn : ∀ a, Measurable fun z : H × H => ‖gap (L a) (κ a) z.1‖ := fun a =>
    (by unfold gap; fun_prop : Continuous fun z : H × H => ‖gap (L a) (κ a) z.1‖).measurable
  have e : Good L κ ε V δ = {z | ‖z.2‖ ≤ V} ∩ ((⋂ a, {z | ε < ‖gap (L a) (κ a) z.1‖}) ∩
      ⋂ a, ⋂ b, {z | a ≠ b → ‖gap (L a) (κ a) z.1‖ ≤ ε + 2 * V * δ → ε + 2 * V * δ < ‖gap (L b) (κ b) z.1‖}) := by
    ext z; simp [Good]
  rw [e]
  refine (measurableSet_le measurable_snd.norm measurable_const).inter
    ((MeasurableSet.iInter fun a => measurableSet_lt measurable_const (hn a)).inter
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_))
  have : {z : H × H | a ≠ b → ‖gap (L a) (κ a) z.1‖ ≤ ε + 2 * V * δ → ε + 2 * V * δ < ‖gap (L b) (κ b) z.1‖} =
      {_z | a ≠ b}ᶜ ∪ ({z | ‖gap (L a) (κ a) z.1‖ ≤ ε + 2 * V * δ}ᶜ ∪ {z | ε + 2 * V * δ < ‖gap (L b) (κ b) z.1‖}) := by
    ext z; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  rw [this]
  exact (MeasurableSet.const _).compl.union ((measurableSet_le (hn a) measurable_const).compl.union
    (measurableSet_lt measurable_const (hn b)))

omit hL in
theorem step_measurable [Countable ι] (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p) (hε : 0 < ε)
    {B : Set (H × H)} (hB : MeasurableSet B) : MeasurableSet (Good L κ ε V δ ∩ stepMap L κ ε δ ⁻¹' B) := by
  have hf : Measurable (free (H := H) δ) := (free_measurePreserving δ).measurable
  have e : Good L κ ε V δ ∩ stepMap L κ ε δ ⁻¹' B =
      (⋃ a, Good L κ ε V δ ∩ HitsIn L κ ε δ a ∩ (fun z => free δ (scatter (L a) (κ a) ε z)) ⁻¹' B) ∪
        ((Good L κ ε V δ \ ⋃ a, HitsIn L κ ε δ a) ∩ free δ ⁻¹' B) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨hz, hB⟩
      by_cases h : ∃ a, z ∈ HitsIn L κ ε δ a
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
    (hGG : G ⊆ Good L κ ε V δ) :
    MeasurableSet (stepMap L κ ε δ '' G) ∧ volume (stepMap L κ ε δ '' G) = volume G := by
  -- pieces according to the colliding pair
  let P : Option ι → Set (H × H) := fun o => o.elim (G \ ⋃ a, HitsIn L κ ε δ a) fun a => G ∩ HitsIn L κ ε δ a
  have hPG : ∀ o, P o ⊆ G := fun o => by cases o; exacts [sdiff_subset, inter_subset_left]
  have hPm : ∀ o, MeasurableSet (P o) := fun o => by
    cases o
    · exact hGm.diff (MeasurableSet.iUnion fun a => hitsIn_measurable a)
    · exact hGm.inter (hitsIn_measurable _)
  have hcov : G ⊆ ⋃ o, P o := fun z hz => by
    by_cases h : ∃ a, z ∈ HitsIn L κ ε δ a
    · obtain ⟨a, ha⟩ := h; exact mem_iUnion.mpr ⟨some a, hz, ha⟩
    · exact mem_iUnion.mpr ⟨none, hz, by simpa using h⟩
  have himg : ∀ o, MeasurableSet (stepMap L κ ε δ '' P o) ∧ volume (stepMap L κ ε δ '' P o) = volume (P o) := fun o => by
    cases o with
    | none =>
      have e : stepMap L κ ε δ '' P none = free δ '' P none := image_congr fun z hz => step_of_not (by
        have := hz.2; simpa using this)
      rw [e]; exact free_image_volume δ (hPm none)
    | some a =>
      have e : stepMap L κ ε δ '' P (some a) = free δ '' (scatter (L a) (κ a) ε '' P (some a)) := by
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
  have hd : Pairwise (Function.onFun Disjoint fun o => stepMap L κ ε δ '' P o) := fun o o' hoo => by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have e' : w = z := step_injOn hL hε (hGG (hPG o' hw)) (hGG (hPG o hz)) e
    subst e'
    exact Set.disjoint_left.mp (hPd hoo) hz hw
  have hU : ⋃ o, P o = G := Subset.antisymm (iUnion_subset hPG) hcov
  have hI : stepMap L κ ε δ '' G = ⋃ o, stepMap L κ ε δ '' P o := by rw [← image_iUnion, hU]
  rw [hI]
  refine ⟨MeasurableSet.iUnion fun o => (himg o).1, ?_⟩
  rw [measure_iUnion hd fun o => (himg o).1, tsum_congr fun o => (himg o).2, ← measure_iUnion hPd hPm, hU]

/-- The good states that the step sends into `B` have at most the volume of `B`. -/
theorem step_volume [Countable ι] (hε : 0 < ε) {B : Set (H × H)} (hB : MeasurableSet B) :
    volume (Good L κ ε V δ ∩ stepMap L κ ε δ ⁻¹' B) ≤ volume B := by
  rw [← (step_image_volume hL hε (step_measurable hL hε hB) inter_subset_left).2]
  exact measure_mono (image_subset_iff.mpr fun z hz => hz.2)

end Step


end PhysChem.Kinetic.Torus
