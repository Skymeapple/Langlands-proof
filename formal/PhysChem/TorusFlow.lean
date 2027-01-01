import PhysChem.Alexander
import PhysChem.CloseContacts

/-!
# Hard spheres on a torus: Alexander's theorem

`N` spheres of diameter `ε < 1/2` on the torus `(ℝ / ℤ) ^ d`, `d ≥ 1`. A motion on the torus is the image of a motion of
periodic spheres in `ℝ ^ d` (`TorusMotion`).

* `torus_exists`: for almost every state without overlap there is a motion for all times `t ≥ 0`, and only one.
* `torus_measurePreserving`: the resulting flow preserves volume on the states without overlap.
* `torus_energy`: the speed in configuration space, hence the energy, is constant along every motion.

Known: Alexander (1975). Only times `t ≥ 0` are treated.
-/

namespace PhysChem.Kinetic.Torus

open MeasureTheory Filter Topology Module Set
open scoped InnerProductSpace ENNReal

/-! ## Energy and symmetry of motions -/

section General

variable {H E ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : ι → H →L[ℝ] E} {κ : ι → E} {ε T : ℝ}

theorem refl_norm {L : H →L[ℝ] E} (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p) {κ : E} (hε : 0 < ε) {x : H}
    (h : ‖gap L κ x‖ = ε) (v : H) : ‖refl L κ ε x v‖ = ‖v‖ := by
  set n := ε⁻¹ • gap L κ x with hn
  have h1 : ‖n‖ = 1 := by rw [hn, norm_smul, h, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_cancel₀ hε.ne']
  have h2 : ‖L.adjoint n‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, hL, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h1]; norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [refl, ← hn, norm_sub_sq_real, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, norm_smul, mul_pow,
    h2, Real.norm_eq_abs, sq_abs]
  ring

/-- **Energy is conserved** along every motion. -/
theorem motion_energy (hL : ∀ a, ∀ p : E, L a ((L a).adjoint p) = (2 : ℝ) • p) (hε : 0 < ε) {ζ : ℝ → H × H}
    (hζ : IsMotion L κ ε T ζ) : ∀ t ∈ Icc 0 T, ‖(ζ t).2‖ = ‖(ζ 0).2‖ := by
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, hne₁⟩ := hne
  set B := {t | t ∈ Icc 0 T ∧ ‖(ζ t).2‖ ≠ ‖(ζ 0).2‖} with hB
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  have hBn : B.Nonempty := ⟨t₁, ht₁, hne₁⟩
  set c := sInf B with hc
  have c0 : 0 ≤ c := le_csInf hBn fun t ht => ht.1.1
  have c1 : c ≤ T := (csInf_le hBb ⟨ht₁, hne₁⟩).trans ht₁.2
  have below : ∀ s, 0 ≤ s → s < c → ‖(ζ s).2‖ = ‖(ζ 0).2‖ := fun s hs hsc => by
    by_contra h
    exact absurd (csInf_le hBb ⟨⟨hs, hsc.le.trans c1⟩, h⟩) (not_le.mpr hsc)
  have at_c : ‖(ζ c).2‖ = ‖(ζ 0).2‖ := by
    rcases c0.eq_or_lt with h | h
    · rw [← h]
    obtain ⟨η, hη, v, hv, hv'⟩ := hζ.before c ⟨h, c1⟩
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt (by linarith : c - η < c) h)
    have a1 := (le_max_left _ _).trans_lt hs1
    have a4 := (le_max_right _ _).trans_lt hs1
    have e := below s a4.le hs2
    rw [hv s ⟨a1, hs2⟩ a4.le] at e
    rw [← e]
    rcases hv' with hv' | ⟨a, p1, _, _, p4⟩
    · rw [← hv']; rfl
    · rw [p4, refl_norm (hL a) hε p1]; rfl
  have hcT : c < T := by
    refine c1.lt_of_ne fun h => ?_
    have : t₁ = c := le_antisymm (by rw [h]; exact ht₁.2) (csInf_le hBb ⟨ht₁, hne₁⟩)
    rw [this] at hne₁; exact hne₁ at_c
  obtain ⟨η, hη, h1⟩ := hζ.after c ⟨c0, hcT⟩
  obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt hBn (by rw [← hc]; linarith : sInf B < c + η)
  refine hs.2 ?_
  rw [h1 s ⟨csInf_le hBb hs, hsc⟩ hs.1.2, ← at_c]; rfl

/-- Translation of positions. -/
def trans (s : H) (z : H × H) : H × H := (z.1 + s, z.2)

omit [FiniteDimensional ℝ H] in
theorem free_trans (s : H) (t : ℝ) (z : H × H) : free t (trans s z) = trans s (free t z) := by
  simp only [free, trans]; rw [add_right_comm]

/-- A translation that permutes the obstacles maps motions to motions. -/
theorem IsMotion.trans {s : H} (e : ι ≃ ι) (he : ∀ a, L (e a) = L a)
    (hg : ∀ a x, gap (L (e a)) (κ (e a)) (x + s) = gap (L a) (κ a) x) {ζ : ℝ → H × H} (h : IsMotion L κ ε T ζ) :
    IsMotion L κ ε T fun t => Torus.trans s (ζ t) where
  outside t ht b := by
    obtain ⟨a, rfl⟩ := e.surjective b
    change ε ≤ ‖gap _ _ ((ζ t).1 + s)‖
    rw [hg]; exact h.outside t ht a
  leaving t ht b := by
    obtain ⟨a, rfl⟩ := e.surjective b
    change ‖gap _ _ ((ζ t).1 + s)‖ = ε → 0 ≤ ⟪gap _ _ ((ζ t).1 + s), L (e a) (ζ t).2⟫_ℝ
    rw [hg, he]; exact h.leaving t ht a
  after t ht := by
    obtain ⟨η, hη, h1⟩ := h.after t ht
    exact ⟨η, hη, fun r hr hr' => by rw [h1 r hr hr', free_trans]⟩
  before t ht := by
    obtain ⟨η, hη, v, h1, h2⟩ := h.before t ht
    refine ⟨η, hη, v, fun r hr hr' => ?_, ?_⟩
    · rw [h1 r hr hr', ← free_trans]; rfl
    · rcases h2 with h2 | ⟨a, p1, p2, p3, p4⟩
      · exact Or.inl h2
      · refine Or.inr ⟨e a, ?_, fun b hb => ?_, ?_, ?_⟩
        · change ‖gap _ _ ((ζ t).1 + s)‖ = ε; rw [hg]; exact p1
        · obtain ⟨b, rfl⟩ := e.surjective b
          change ε < ‖gap _ _ ((ζ t).1 + s)‖
          rw [hg]; exact p2 b fun h => hb (h ▸ rfl)
        · change ⟪gap _ _ ((ζ t).1 + s), L (e a) v⟫_ℝ < 0
          rw [hg, he]; exact p3
        · change (ζ t).2 = refl _ _ ε ((ζ t).1 + s) v
          rw [refl, hg, he]; exact p4

/-- The flow commutes with such translations. -/
theorem flow_trans {s : H} (e : ι ≃ ι) (he : ∀ a, L (e a) = L a)
    (hg : ∀ a x, gap (L (e a)) (κ (e a)) (x + s) = gap (L a) (κ a) x) (hT : 0 ≤ T) (z : H × H) :
    flow L κ ε T (trans s z) = trans s (flow L κ ε T z) := by
  by_cases hz : z ∈ HasMotion L κ ε T
  · obtain ⟨ζ, h1, rfl⟩ := hz
    rw [flow_eq h1 ⟨hT, le_rfl⟩]
    exact flow_eq (h1.trans e he hg) ⟨hT, le_rfl⟩
  · have hz' : trans s z ∉ HasMotion L κ ε T := by
      rintro ⟨ζ, h1, h2⟩
      refine hz ⟨_, h1.trans (s := -s) e.symm (fun a => ?_) (fun a x => ?_), ?_⟩
      · rw [← he (e.symm a), e.apply_symm_apply]
      · have := hg (e.symm a) (x + -s)
        rw [e.apply_symm_apply, neg_add_cancel_right] at this; exact this.symm
      · rw [h2]; simp [Torus.trans]
    rw [flow, flow, dite_eq_right hz, dite_eq_right hz']

theorem flow_outside (hT : 0 ≤ T) {z : H × H} (hz : z ∈ Outside L κ ε) : flow L κ ε T z ∈ Outside L κ ε := by
  by_cases h : z ∈ HasMotion L κ ε T
  · obtain ⟨ζ, h1, rfl⟩ := h
    rw [flow_eq h1 ⟨hT, le_rfl⟩]; exact h1.outside T ⟨hT, le_rfl⟩
  · rw [flow, dite_eq_right h]; exact hz

end General

/-! ## Periodic spheres in space -/

variable {N d : ℕ}

/-- Space. -/
abbrev R (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An integer vector. -/
noncomputable def vec (k : Fin d → ℤ) : R d := WithLp.toLp 2 fun i => (k i : ℝ)

/-- One obstacle for every pair and every period. -/
abbrev Index (N d : ℕ) := Pair N × (Fin d → ℤ)

/-- Relative positions. -/
noncomputable def LT (N d : ℕ) (a : Index N d) : Conf (R d) N →L[ℝ] R d := pairs (R d) N a.1

/-- Periods. -/
noncomputable def κT (N d : ℕ) (a : Index N d) : R d := vec a.2

theorem LT_adjoint (a : Index N d) (p : R d) : LT N d a ((LT N d a).adjoint p) = (2 : ℝ) • p := pairs_adjoint a.1 p

theorem gapT_apply (a : Index N d) (x : Conf (R d) N) :
    gap (LT N d a) (κT N d a) x = x a.1.1.1 - x a.1.1.2 - vec a.2 := rfl

theorem le_norm_vec (k : Fin d → ℤ) (i : Fin d) : |(k i : ℝ)| ≤ ‖vec k‖ := PiLp.norm_apply_le (vec k) i

theorem one_le_norm_vec {k : Fin d → ℤ} (h : k ≠ 0) : 1 ≤ ‖vec k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (le_norm_vec k i)
  exact_mod_cast Int.one_le_abs hi

theorem vec_sub (k l : Fin d → ℤ) : vec (k - l) = vec k - vec l := by ext i; simp [vec]

/-! ### Contacts are rare -/

/-- Volume of the shell of a displaced obstacle. -/
theorem shell_shift (c : R d) (ε r : ℝ) : MeasurableSet {y : R d | ‖y - c‖ ∈ Icc ε (ε + r)} ∧
    volume {y : R d | ‖y - c‖ ∈ Icc ε (ε + r)} = volume (shell (R d) ε r) := by
  have h := measurePreserving_sub_right (volume : Measure (R d)) c
  exact ⟨h.measurable (shell_measurable ε r), h.measure_preimage (shell_measurable ε r).nullMeasurableSet⟩

theorem contactT_null [NeZero d] {ε : ℝ} (hε : 0 < ε) (a : Index N d) :
    volume {x : Conf (R d) N | ‖gap (LT N d a) (κT N d a) x‖ = ε} = 0 := by
  obtain ⟨C, hC, hS⟩ := shell_le (E := R d) hε.le
  have hsurj : Function.Surjective (LT N d a : Conf (R d) N →ₗ[ℝ] R d) := fun p =>
    ⟨(LT N d a).adjoint ((1 / 2 : ℝ) • p), by
      change LT N d a _ = p
      rw [LT_adjoint, smul_smul]; norm_num⟩
  have h0 : volume (shell (R d) ε 0) = 0 := by simpa using hS 0 (by simp)
  have h1 : ∀ n : ℕ, volume ({x : Conf (R d) N | ‖gap (LT N d a) (κT N d a) x‖ = ε} ∩ Metric.closedBall 0 n) = 0 := by
    intro n
    obtain ⟨D, _, hP⟩ := preimage_le (volume : Measure (Conf (R d) N)) (volume : Measure (R d))
      (LT N d a : Conf (R d) N →ₗ[ℝ] R d) hsurj n
    obtain ⟨m1, m2⟩ := shell_shift (κT N d a) ε 0
    refine le_antisymm ?_ zero_le
    refine (measure_mono fun x hx => ?_).trans ((hP _ m1).trans_eq (by rw [m2, h0, mul_zero]))
    refine ⟨hx.2, ?_⟩
    have h2 : ‖gap (LT N d a) (κT N d a) x‖ = ε := hx.1
    change ‖gap (LT N d a) (κT N d a) x‖ ∈ Icc ε (ε + 0)
    rw [h2, add_zero]; exact ⟨le_rfl, le_rfl⟩
  have h2 := measure_iUnion_null h1
  rwa [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ] at h2

theorem pair_ne {p q : Pair N} (h : p ≠ q) : s(p.1.1, p.1.2) ≠ s(q.1.1, q.1.2) := fun e => by
  have hp := p.2
  have hq := q.2
  rcases Sym2.eq_iff.mp e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h (Subtype.ext (Prod.ext h1 h2))
  · rw [h1, h2] at hp; exact lt_asymm hp hq

theorem near_pair [NeZero d] {ε : ℝ} (hε : 0 < ε) (A : ℝ) (a b : Index N d) : ∃ C : ℝ, 0 ≤ C ∧ (a.1 ≠ b.1 →
    ∀ r ∈ Icc (0 : ℝ) 1, volume {x : Conf (R d) N | ‖x‖ ≤ A ∧ ‖gap (LT N d a) (κT N d a) x‖ ∈ Icc ε (ε + r) ∧
      ‖gap (LT N d b) (κT N d b) x‖ ∈ Icc ε (ε + r)} ≤ ENNReal.ofReal (C * r ^ 2)) := by
  by_cases hab : a.1 = b.1
  · exact ⟨0, le_rfl, fun h => absurd hab h⟩
  obtain ⟨C, hC, hS⟩ := shell_le (E := R d) hε.le
  have hH : (volume : Measure (R d × R d)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨D, hD, hP⟩ := preimage_le (volume : Measure (Conf (R d) N)) (volume : Measure (R d × R d))
    ((pairL (R d) a.1.1.1 a.1.1.2).prod (pairL (R d) b.1.1.1 b.1.1.2) : Conf (R d) N →ₗ[ℝ] R d × R d)
    (pairs_surjective a.1.2.ne b.1.2.ne (pair_ne hab)) A
  refine ⟨D.toReal * C ^ 2, by positivity, fun _ r hr => ?_⟩
  obtain ⟨m1, v1⟩ := shell_shift (κT N d a) ε r
  obtain ⟨m2, v2⟩ := shell_shift (κT N d b) ε r
  refine (measure_mono fun x hx => ?_).trans ((hP _ (m1.prod m2)).trans ?_)
  · exact ⟨mem_closedBall_zero_iff.mpr hx.1, hx.2.1, hx.2.2⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod, v1, v2, mul_assoc D.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hD]
  refine mul_le_mul_right ?_ D
  refine (mul_le_mul' (hS r hr) (hS r hr)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC hr.1)]
  congr 1; ring

theorem nearT_le [NeZero d] {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (A : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ r₀ > 0,
    ∀ r ∈ Icc 0 r₀, volume (Near (LT N d) (κT N d) ε A r) ≤ ENNReal.ofReal (C * r ^ 2) := by
  classical
  choose C hC0 hC using fun a b : Index N d => near_pair hε A a b
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * A + 1)
  let F : Finset (Index N d) := Finset.univ ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M
  refine ⟨∑ q ∈ F ×ˢ F, C q.1 q.2, Finset.sum_nonneg fun q _ => hC0 _ _, (1 / 2 - ε) / 2, by linarith, fun r hr => ?_⟩
  have hr1 : ε + r < 1 / 2 := by linarith [hr.2]
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, by linarith⟩
  -- only finitely many periods matter in a bounded region
  have hF : ∀ x : Conf (R d) N, ‖x‖ ≤ A → ∀ a : Index N d, ‖gap (LT N d a) (κT N d a) x‖ ≤ ε + r → a ∈ F := by
    intro x hx a ha
    have h1 : ‖vec a.2‖ ≤ 2 * A + 1 := by
      have h2 := norm_L_le (fun p => LT_adjoint a p) x
      have h3 : vec a.2 = LT N d a x - gap (LT N d a) (κT N d a) x := by simp [gap, κT]
      rw [h3]; refine (norm_sub_le _ _).trans ?_; linarith
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
    have h4 := (le_norm_vec a.2 i).trans (h1.trans hM)
    rw [Finset.mem_Icc, ← abs_le]; exact_mod_cast h4
  have hsub : Near (LT N d) (κT N d) ε A r ⊆ ⋃ q ∈ (F ×ˢ F).filter (fun q => q.1.1 ≠ q.2.1), {x : Conf (R d) N | ‖x‖ ≤ A ∧
      ‖gap (LT N d q.1) (κT N d q.1) x‖ ∈ Icc ε (ε + r) ∧ ‖gap (LT N d q.2) (κT N d q.2) x‖ ∈ Icc ε (ε + r)} := by
    rintro x ⟨hx, a, b, hab, h1, h2⟩
    refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hF x hx a h1.2, hF x hx b h2.2⟩, fun h => ?_⟩, hx, h1, h2⟩
    -- the same pair cannot be close to contact for two periods, since `2 ε < 1`
    have h : a.1 = b.1 := h
    have hk : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr fun h' => hab (Prod.ext h h')
    have h3 := one_le_norm_vec hk
    have h4 : vec (a.2 - b.2) = gap (LT N d b) (κT N d b) x - gap (LT N d a) (κT N d a) x := by
      rw [vec_sub, gapT_apply, gapT_apply, h]; abel
    rw [h4] at h3
    have := h3.trans (norm_sub_le _ _)
    linarith [h1.2, h2.2]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun q hq => hC q.1 q.2 (Finset.mem_filter.mp hq).2 r hr').trans ?_
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (hC0 _ _) (sq_nonneg r), Finset.sum_mul]

/-! ### Periods -/

/-- Displacement of every sphere by its own period. -/
noncomputable def per (m : Fin N → Fin d → ℤ) : Conf (R d) N := WithLp.toLp 2 fun i => vec (m i)

/-- The permutation of the obstacles. -/
def shiftIndex (m : Fin N → Fin d → ℤ) : Index N d ≃ Index N d where
  toFun a := (a.1, a.2 + (m a.1.1.1 - m a.1.1.2))
  invFun a := (a.1, a.2 - (m a.1.1.1 - m a.1.1.2))
  left_inv a := by simp
  right_inv a := by simp

theorem LT_shift (m : Fin N → Fin d → ℤ) (a : Index N d) : LT N d (shiftIndex m a) = LT N d a := rfl

theorem gap_shift (m : Fin N → Fin d → ℤ) (a : Index N d) (x : Conf (R d) N) :
    gap (LT N d (shiftIndex m a)) (κT N d (shiftIndex m a)) (x + per m) = gap (LT N d a) (κT N d a) x := by
  rw [gapT_apply, gapT_apply]
  ext i
  simp [shiftIndex, per, vec]; ring

theorem outside_shift (ε : ℝ) (m : Fin N → Fin d → ℤ) (z : Conf (R d) N × Conf (R d) N) :
    trans (per m) z ∈ Outside (LT N d) (κT N d) ε ↔ z ∈ Outside (LT N d) (κT N d) ε := by
  constructor
  · intro h a
    have := h (shiftIndex m a)
    rwa [trans, gap_shift] at this
  · intro h b
    obtain ⟨a, rfl⟩ := (shiftIndex m).surjective b
    rw [trans, gap_shift]; exact h a

/-! ## The torus -/

/-- States of `N` particles on the torus `(ℝ / ℤ) ^ d`: positions and velocities. -/
abbrev TState (N d : ℕ) := (Fin N → UnitAddTorus (Fin d)) × Conf (R d) N

/-- From space to the torus. -/
noncomputable def proj (z : Conf (R d) N × Conf (R d) N) : TState N d :=
  (fun i k => ((z.1 i k : ℝ) : UnitAddCircle), z.2)

/-- The representative with coordinates in `(0, 1]`. -/
noncomputable def lift (ω : TState N d) : Conf (R d) N × Conf (R d) N :=
  (WithLp.toLp 2 fun i => WithLp.toLp 2 fun k => (AddCircle.equivIoc (1 : ℝ) 0 (ω.1 i k) : ℝ), ω.2)

/-- States without overlap: all representatives of two spheres have distance at least `ε`. -/
def TOutside (N d : ℕ) (ε : ℝ) : Set (TState N d) :=
  {ω | ∀ z, proj z = ω → ∀ i j : Fin N, i < j → ε ≤ ‖z.1 i - z.1 j‖}

/-- **Motion of hard spheres on the torus**, for all times `t ≥ 0`. -/
def TorusMotion (ε : ℝ) (ω : ℝ → TState N d) : Prop :=
  ∃ ζ : ℝ → Conf (R d) N × Conf (R d) N, (∀ T, IsMotion (LT N d) (κT N d) ε T ζ) ∧ ∀ t, 0 ≤ t → ω t = proj (ζ t)

theorem proj_lift (ω : TState N d) : proj (lift ω) = ω :=
  Prod.ext (funext fun i => funext fun k => AddCircle.coe_equivIoc) rfl

theorem proj_eq_iff (z w : Conf (R d) N × Conf (R d) N) : proj z = proj w ↔ ∃ m, z = trans (per m) w := by
  constructor
  · intro h
    have h1 : ∀ i k, ∃ n : ℤ, z.1 i k = w.1 i k + n := fun i k => by
      have h2 : ((z.1 i k : ℝ) : UnitAddCircle) = (w.1 i k : ℝ) := congrFun (congrFun (congrArg Prod.fst h) i) k
      have h3 : ((z.1 i k - w.1 i k : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h2, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h3
      refine ⟨n, ?_⟩
      have : (n : ℝ) = z.1 i k - w.1 i k := by simpa using hn
      linarith
    choose m hm using h1
    have h4 : z.2 = w.2 := (congrArg Prod.snd h : (proj z).2 = (proj w).2)
    refine ⟨m, Prod.ext ?_ h4⟩
    ext i k; exact hm i k
  · rintro ⟨m, rfl⟩
    refine Prod.ext (funext fun i => funext fun k => ?_) rfl
    change (((w.1 i k + (m i k : ℝ) : ℝ)) : UnitAddCircle) = (w.1 i k : ℝ)
    have h0 : (((m i k : ℤ) : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i k, by simp⟩
    rw [AddCircle.coe_add, h0, add_zero]

theorem outside_iff (ε : ℝ) (z : Conf (R d) N × Conf (R d) N) :
    proj z ∈ TOutside N d ε ↔ z ∈ Outside (LT N d) (κT N d) ε := by
  constructor
  · rintro h ⟨p, k⟩
    -- move the second sphere by the period
    let m : Fin N → Fin d → ℤ := fun i => if i = p.1.2 then k else 0
    have h1 := h (trans (per m) z) ((proj_eq_iff _ _).mpr ⟨m, rfl⟩) p.1.1 p.1.2 p.2
    have h2 : (trans (per m) z).1 p.1.1 - (trans (per m) z).1 p.1.2 = gap (LT N d (p, k)) (κT N d (p, k)) z.1 := by
      rw [gapT_apply]
      have hne : p.1.1 ≠ p.1.2 := p.2.ne
      ext i; simp [trans, per, m, vec, hne]; ring
    rwa [h2] at h1
  · rintro h w hw i j hij
    obtain ⟨m, rfl⟩ := (proj_eq_iff w z).mp hw
    have := (outside_shift ε m z).mpr h (⟨(i, j), hij⟩, 0)
    rw [gapT_apply] at this
    have h0 : vec (0 : Fin d → ℤ) = 0 := by ext; simp [vec]
    rwa [h0, sub_zero] at this

/-- **Uniqueness on the torus.** -/
theorem torus_unique {ε : ℝ} {ω ω' : ℝ → TState N d} (h : TorusMotion ε ω) (h' : TorusMotion ε ω') (h0 : ω 0 = ω' 0) :
    ∀ t, 0 ≤ t → ω t = ω' t := by
  obtain ⟨ζ, h1, h2⟩ := h
  obtain ⟨ξ, h3, h4⟩ := h'
  rw [h2 0 le_rfl, h4 0 le_rfl, proj_eq_iff] at h0
  obtain ⟨m, hm⟩ := h0
  intro t ht
  have h5 := motion_unique (h1 t) ((h3 t).trans (shiftIndex m) (LT_shift m) (gap_shift m)) hm t ⟨ht, le_rfl⟩
  rw [h2 t ht, h4 t ht, h5]
  exact (proj_eq_iff _ _).mpr ⟨m, rfl⟩

/-- **Energy on the torus.** -/
theorem torus_energy {ε : ℝ} (hε : 0 < ε) {ω : ℝ → TState N d} (h : TorusMotion ε ω) {t : ℝ} (ht : 0 ≤ t) :
    ‖(ω t).2‖ = ‖(ω 0).2‖ := by
  obtain ⟨ζ, h1, h2⟩ := h
  rw [h2 t ht, h2 0 le_rfl]
  exact motion_energy LT_adjoint hε (h1 t) t ⟨ht, le_rfl⟩

/-- **The flow on the torus.** -/
noncomputable def torusFlow (N d : ℕ) (ε t : ℝ) (ω : TState N d) : TState N d :=
  proj (flow (LT N d) (κT N d) ε t (lift ω))

/-! ### The representative preserves volume -/

/-- Coordinates of all particles. -/
def coord (x : Conf (R d) N) : Fin N → Fin d → ℝ := fun i k => x i k

/-- From coordinates to configurations. -/
noncomputable def ofCoord (y : Fin N → Fin d → ℝ) : Conf (R d) N := WithLp.toLp 2 fun i => WithLp.toLp 2 (y i)

theorem uncurry_measurePreserving : MeasurePreserving
    (fun (y : Fin N → Fin d → ℝ) (p : (_ : Fin N) × Fin d) => y p.1 p.2) volume volume := by
  have hm : Measurable fun (y : Fin N → Fin d → ℝ) (p : (_ : Fin N) × Fin d) => y p.1 p.2 := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun (y : Fin N → Fin d → ℝ) (p : (_ : Fin N) × Fin d) => y p.1 p.2) ⁻¹' univ.pi s =
      univ.pi fun i => univ.pi fun k => s ⟨i, k⟩ := by
    ext y; simp only [mem_preimage, mem_univ_pi, Sigma.forall]
  rw [e, volume_pi, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by rw [volume_pi, Measure.pi_pi]

theorem ofCoord_measurePreserving : MeasurePreserving (ofCoord : (Fin N → Fin d → ℝ) → Conf (R d) N) volume volume := by
  have h1 := (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin d) => ℝ)).measurePreserving
  exact h1.comp ((PiLp.volume_preserving_toLp ((_ : Fin N) × Fin d)).comp uncurry_measurePreserving)

/-- Configurations with all coordinates in `(0, 1]`. -/
def Cube (N d : ℕ) : Set (Conf (R d) N) := coord ⁻¹' univ.pi fun _ => univ.pi fun _ => Ioc (0 : ℝ) 1

theorem coord_measurable : Measurable (coord : Conf (R d) N → Fin N → Fin d → ℝ) := by
  unfold coord; fun_prop

theorem unit_measurable : MeasurableSet (univ.pi fun _ : Fin N => univ.pi fun _ : Fin d => Ioc (0 : ℝ) 1) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem cube_measurable : MeasurableSet (Cube N d) := coord_measurable unit_measurable

theorem circle_lift : MeasurePreserving (fun x : UnitAddCircle => (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)) volume
    (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have h1 := (measurePreserving_subtypeVal (μa := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) (0 + 1)) measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0))
  have e : Ioc (0 : ℝ) 1 = Ioc 0 (0 + 1) := by rw [zero_add]
  rw [e]; exact h1

theorem lift_measurePreserving : MeasurePreserving (lift : TState N d → _) volume
    (volume.restrict (Cube N d ×ˢ univ)) := by
  have h1 : MeasurePreserving (fun (x : Fin N → UnitAddTorus (Fin d)) i k => (AddCircle.equivIoc (1 : ℝ) 0 (x i k) : ℝ))
      volume (volume.restrict (univ.pi fun _ => univ.pi fun _ => Ioc (0 : ℝ) 1)) := by
    have h2 : (volume.restrict (univ.pi fun _ => univ.pi fun _ => Ioc (0 : ℝ) 1) : Measure (Fin N → Fin d → ℝ)) =
        Measure.pi fun _ => Measure.pi fun _ => volume.restrict (Ioc (0 : ℝ) 1) := by
      rw [volume_pi, Measure.restrict_pi_pi]
      congr 1; funext i
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [h2]
    exact measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => circle_lift
  have h3 : MeasurePreserving (ofCoord : (Fin N → Fin d → ℝ) → Conf (R d) N)
      (volume.restrict (univ.pi fun _ => univ.pi fun _ => Ioc (0 : ℝ) 1)) (volume.restrict (Cube N d)) :=
    ofCoord_measurePreserving.restrict_preimage cube_measurable
  have h4 := (h3.comp h1).prod (MeasurePreserving.id (volume : Measure (Conf (R d) N)))
  have h5 : ((volume : Measure (Conf (R d) N)).restrict (Cube N d)).prod (volume : Measure (Conf (R d) N)) =
      volume.restrict (Cube N d ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [h5] at h4
  exact h4

theorem proj_measurable : Measurable (proj : Conf (R d) N × Conf (R d) N → TState N d) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  exact AddCircle.measurable_mk'.comp (by fun_prop)

/-! ### Existence -/

theorem tOutside_eq (ε : ℝ) : TOutside N d ε = lift ⁻¹' Outside (LT N d) (κT N d) ε := by
  ext ω
  rw [mem_preimage, ← outside_iff, proj_lift]

theorem tOutside_measurable (ε : ℝ) : MeasurableSet (TOutside N d ε) := by
  rw [tOutside_eq]; exact lift_measurePreserving.measurable outside_measurable

/-- **Alexander's theorem on the torus, existence and uniqueness.** For almost every state without overlap the flow
is a motion for all times `t ≥ 0`, and every motion from that state agrees with it. -/
theorem torus_exists [NeZero d] {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∀ᵐ ω ∂(volume.restrict (TOutside N d ε)), torusFlow N d ε 0 ω = ω ∧ TorusMotion ε (fun t => torusFlow N d ε t ω) ∧
      ∀ ω' : ℝ → TState N d, TorusMotion ε ω' → ω' 0 = ω → ∀ t, 0 ≤ t → ω' t = torusFlow N d ε t ω := by
  rw [ae_restrict_iff' (tOutside_measurable ε)]
  have h1 := ae_motion (κ := κT N d) LT_adjoint (contactT_null hε) (nearT_le hε hε2) hε
  have h2 := lift_measurePreserving.quasiMeasurePreserving.ae (ae_restrict_of_ae (s := Cube N d ×ˢ univ) h1)
  filter_upwards [h2] with ω hω ho
  rw [tOutside_eq] at ho
  obtain ⟨h3, h4⟩ := flow_motion (hω ho)
  have h5 : torusFlow N d ε 0 ω = ω := by rw [torusFlow, h3, proj_lift]
  have h6 : TorusMotion ε fun t => torusFlow N d ε t ω := ⟨_, h4, fun _ _ => rfl⟩
  exact ⟨h5, h6, fun ω' h7 h8 => torus_unique h7 h6 (h8.trans h5.symm)⟩

/-! ### Volume -/

theorem trans_measurePreserving (s : Conf (R d) N) :
    MeasurePreserving (trans s) (volume : Measure (Conf (R d) N × Conf (R d) N)) volume :=
  (measurePreserving_add_right volume s).prod (MeasurePreserving.id volume)

theorem per_neg (m : Fin N → Fin d → ℤ) : per (-m) = -per m := by ext i k; simp [per, vec]

theorem cube_shift (z : Conf (R d) N × Conf (R d) N) : ∃! m, trans (per m) z ∈ Cube N d ×ˢ univ := by
  have h1 : ∀ m : Fin N → Fin d → ℤ, trans (per m) z ∈ Cube N d ×ˢ univ ↔ ∀ i k, z.1 i k + m i k ∈ Ioc (0 : ℝ) 1 := by
    intro m; simp [Cube, coord, trans, per, vec]
  have h2 : ∀ i k, ∃! n : ℤ, z.1 i k + n ∈ Ioc (0 : ℝ) 1 := fun i k => by
    have := existsUnique_add_zsmul_mem_Ioc (one_pos : (0 : ℝ) < 1) (z.1 i k) 0
    simpa using this
  choose m hm hu using h2
  exact ⟨m, (h1 m).mpr hm, fun m' hm' => funext fun i => funext fun k => hu i k _ ((h1 m').mp hm' i k)⟩

theorem torus_volume_le [NeZero d] {ε t : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ht : 0 < t) {A : Set (TState N d)}
    (hA : MeasurableSet A) : NullMeasurableSet (torusFlow N d ε t ⁻¹' A) (volume.restrict (TOutside N d ε)) ∧
      (volume.restrict (TOutside N d ε)) (torusFlow N d ε t ⁻¹' A) ≤ (volume.restrict (TOutside N d ε)) A := by
  set Out := Outside (LT N d) (κT N d) ε with hOut
  set Φ := flow (LT N d) (κT N d) ε t with hΦ
  set F : Set (Conf (R d) N × Conf (R d) N) := Cube N d ×ˢ univ with hF
  have hFm : MeasurableSet F := cube_measurable.prod MeasurableSet.univ
  have hOm : MeasurableSet Out := outside_measurable
  have key := fun {B : Set (Conf (R d) N × Conf (R d) N)} (hB : MeasurableSet B) =>
    flow_volume (κ := κT N d) LT_adjoint (contactT_null hε) (nearT_le hε hε2) hε ht hB
  have hAm : MeasurableSet (proj ⁻¹' A : Set (Conf (R d) N × Conf (R d) N)) := proj_measurable hA
  have e1 : torusFlow N d ε t ⁻¹' A ∩ TOutside N d ε = lift ⁻¹' (Out ∩ Φ ⁻¹' (proj ⁻¹' A)) := by
    rw [tOutside_eq]; ext ω; exact and_comm
  have n1 : NullMeasurableSet (Out ∩ Φ ⁻¹' (proj ⁻¹' A)) (volume.restrict F) :=
    (key hAm).1.mono_ac Measure.restrict_le_self.absolutelyContinuous
  constructor
  · rw [nullMeasurableSet_restrict (tOutside_measurable ε).nullMeasurableSet, e1]
    exact n1.preimage lift_measurePreserving.quasiMeasurePreserving
  rw [Measure.restrict_apply₀' (tOutside_measurable ε).nullMeasurableSet, e1, lift_measurePreserving.measure_preimage n1,
    Measure.restrict_apply₀' hFm.nullMeasurableSet, Measure.restrict_apply hA, tOutside_eq]
  have e2 : A ∩ lift ⁻¹' Out = lift ⁻¹' (proj ⁻¹' A ∩ Out) := by
    ext ω; simp only [mem_inter_iff, mem_preimage, proj_lift]
  rw [e2, lift_measurePreserving.measure_preimage (hAm.inter hOm).nullMeasurableSet,
    Measure.restrict_apply (hAm.inter hOm)]
  -- cut according to the period in which the flow ends, and move the start instead
  let G : Set (Conf (R d) N × Conf (R d) N) := proj ⁻¹' A ∩ Out ∩ F
  have hGm : MeasurableSet G := (hAm.inter hOm).inter hFm
  have hmove : ∀ m z, Φ (trans (per m) z) = trans (per m) (Φ z) := fun m z =>
    flow_trans (shiftIndex m) (LT_shift m) (gap_shift m) ht.le z
  let P : (Fin N → Fin d → ℤ) → Set (Conf (R d) N × Conf (R d) N) := fun m =>
    trans (per m) ⁻¹' F ∩ (Out ∩ Φ ⁻¹' G)
  have hPm : ∀ m, NullMeasurableSet (P m) := fun m =>
    ((trans_measurePreserving (per m)).measurable hFm).nullMeasurableSet.inter (key hGm).1
  have hPd : Pairwise (Function.onFun (AEDisjoint volume) P) := fun m m' hmm => by
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun z hz hz' => hmm ?_)
    exact (cube_shift z).unique hz.1 hz'.1
  have hcov : Out ∩ Φ ⁻¹' (proj ⁻¹' A) ∩ F ⊆ ⋃ m, trans (per (-m)) ⁻¹' P m := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨m, hm, _⟩ := cube_shift (Φ z)
    have back : trans (per (- -m)) (trans (per (-(-m))) (trans (per (-m)) z)) = trans (per m) z := by
      rw [per_neg, per_neg]; simp [trans]
    refine mem_iUnion.mpr ⟨-m, ?_, ?_, ?_⟩
    · change trans (per (-m)) (trans (per (- -m)) z) ∈ F
      have : trans (per (-m)) (trans (per (- -m)) z) = z := by rw [per_neg (-m)]; simp [trans]
      rw [this]; exact h3
    · exact (outside_shift ε _ z).mpr h1
    · change Φ (trans (per (- -m)) z) ∈ G
      rw [hmove, neg_neg]
      refine ⟨⟨?_, (outside_shift ε _ _).mpr (flow_outside ht.le h1)⟩, hm⟩
      change proj (trans (per m) (Φ z)) ∈ A
      rw [(proj_eq_iff _ _).mpr ⟨m, rfl⟩]; exact h2
  calc volume (Out ∩ Φ ⁻¹' (proj ⁻¹' A) ∩ F) ≤ volume (⋃ m, trans (per (-m)) ⁻¹' P m) := measure_mono hcov
    _ ≤ ∑' m, volume (trans (per (-m)) ⁻¹' P m) := measure_iUnion_le _
    _ = ∑' m, volume (P m) := tsum_congr fun m => (trans_measurePreserving _).measure_preimage (hPm m)
    _ = volume (⋃ m, P m) := (measure_iUnion₀ hPd hPm).symm
    _ ≤ volume (Out ∩ Φ ⁻¹' G) := measure_mono (iUnion_subset fun m => inter_subset_right)
    _ ≤ volume G := (key hGm).2

/-- A smaller measure with the same finite mass on an exhausting sequence is the same measure. -/
theorem eq_of_le_of_mass {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (h : ν ≤ μ) {K : ℕ → Set X}
    (hmono : Monotone K) (hU : ⋃ n, K n = univ) (hfin : ∀ n, μ (K n) < ∞)
    (hm : ∀ n, ν (K n) = μ (K n)) : ν = μ := by
  have h1 : ∀ n A, MeasurableSet A → ν (A ∩ K n) = μ (A ∩ K n) := fun n A hA => by
    refine le_antisymm (h _) ?_
    have a1 := measure_inter_add_sdiff (μ := μ) (K n) hA
    have a2 := measure_inter_add_sdiff (μ := ν) (K n) hA
    rw [hm n, ← a1] at a2
    have a3 : μ (K n \ A) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt (hfin n)).ne
    have a4 : μ (K n ∩ A) + μ (K n \ A) ≤ ν (K n ∩ A) + μ (K n \ A) := by
      rw [← a2]; exact add_le_add_right (h _) _
    rw [inter_comm]; exact (ENNReal.add_le_add_iff_right a3).mp a4
  refine Measure.ext fun A hA => ?_
  have e : A = ⋃ n, A ∩ K n := by rw [← inter_iUnion, hU, inter_univ]
  have hmA : Monotone fun n => A ∩ K n := fun i j hij => inter_subset_inter_right _ (hmono hij)
  rw [e, hmA.measure_iUnion, hmA.measure_iUnion]
  exact iSup_congr fun n => h1 n A hA

/-- **Alexander's theorem on the torus, volume.** The flow at every time `t ≥ 0` preserves volume on the states without
overlap. -/
theorem torus_measurePreserving [NeZero d] {ε t : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (ht : 0 ≤ t) :
    AEMeasurable (torusFlow N d ε t) (volume.restrict (TOutside N d ε)) ∧
      (volume.restrict (TOutside N d ε)).map (torusFlow N d ε t) = volume.restrict (TOutside N d ε) := by
  set μ := (volume : Measure (TState N d)).restrict (TOutside N d ε) with hμ
  have hex := torus_exists (N := N) (d := d) hε hε2
  rcases ht.eq_or_lt with rfl | ht
  · have h0 : torusFlow N d ε 0 =ᵐ[μ] id := by filter_upwards [hex] with ω hω using hω.1
    exact ⟨aemeasurable_id.congr h0.symm, by rw [Measure.map_congr h0, Measure.map_id]⟩
  have key := fun {A : Set (TState N d)} (hA : MeasurableSet A) => torus_volume_le hε hε2 ht hA
  have g1 : SecondCountableTopology UnitAddCircle :=
    inferInstanceAs (SecondCountableTopology (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)))
  have g2 : MeasurableSpace.CountablyGenerated (TState N d) := by
    have : MeasurableSpace.CountablyGenerated (Fin N → UnitAddTorus (Fin d)) := inferInstance
    have : MeasurableSpace.CountablyGenerated (Conf (R d) N) := inferInstance
    infer_instance
  have hae : AEMeasurable (torusFlow N d ε t) μ := NullMeasurable.aemeasurable fun A hA => (key hA).1
  refine ⟨hae, eq_of_le_of_mass (K := fun n : ℕ => {ω | ‖ω.2‖ ≤ n}) ?_ ?_ ?_ ?_ ?_⟩
  · exact Measure.le_iff.mpr fun A hA => by rw [Measure.map_apply_of_aemeasurable hae hA]; exact (key hA).2
  · exact fun m n hmn ω hω => le_trans (α := ℝ) hω (by exact_mod_cast hmn)
  · exact eq_univ_of_forall fun ω => mem_iUnion.mpr (exists_nat_ge ‖ω.2‖)
  · intro n
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    have : {ω : TState N d | ‖ω.2‖ ≤ n} = univ ×ˢ Metric.closedBall 0 (n : ℝ) := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_closedBall_lt_top
  · intro n
    rw [Measure.map_apply_of_aemeasurable hae (measurableSet_le measurable_snd.norm measurable_const)]
    refine measure_congr ?_
    filter_upwards [hex] with ω hω
    have h1 := torus_energy hε hω.2.1 ht.le
    rw [hω.1] at h1
    change (‖(torusFlow N d ε t ω).2‖ ≤ (n : ℝ)) ↔ ‖ω.2‖ ≤ n
    rw [h1]

end PhysChem.Kinetic.Torus
