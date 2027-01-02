import PhysChem.ExcludedVolume
import PhysChem.TorusFlow

/-!
# Chaotic initial data for hard spheres on the torus

`N` spheres of diameter `ε` on `(ℝ / ℤ) ^ d` start from the density `Z⁻¹ ∏ f(x_i, v_i)` on the states without overlap,
for a probability density `f` on position and velocity whose spatial density is at most `M`.

* `chaotic_prob`: this is a probability measure if `N M (2ε)^d < 1`.
* `chaotic_marginal_le`: the law of the first `s` particles is at most `(1 - N M (2ε)^d)^{-s} f^{⊗s}`.
* `chaotic_limit`: in the Boltzmann-Grad regime, `N ε^{d-1}` bounded and `ε → 0`, it converges to `f^{⊗s}`, uniformly
  over all events.

Known: Lanford; the constant `2^d` for the volume of a ball is not sharp.
-/

namespace PhysChem.Kinetic.Torus

open MeasureTheory Filter Topology Set Exclusion
open scoped ENNReal

variable {N d : ℕ}

/-- Position and velocity of one particle. -/
abbrev Part (d : ℕ) := UnitAddTorus (Fin d) × R d

/-- The particles of a state, one by one. -/
def particles (ω : TState N d) : Fin N → Part d := fun i => (ω.1 i, ω.2 i)

theorem ofLp_measurePreserving :
    MeasurePreserving (fun (x : Conf (R d) N) (i : Fin N) => x i) volume volume := by
  have h1 : MeasurePreserving (fun (y : Fin N → Fin d → ℝ) (i : Fin N) => (WithLp.toLp 2 (y i) : R d)) volume volume :=
    measurePreserving_pi _ _ fun _ => PiLp.volume_preserving_toLp (Fin d)
  have hm : Measurable fun (x : Conf (R d) N) (i : Fin N) => x i := by fun_prop
  refine ⟨hm, ?_⟩
  rw [← ofCoord_measurePreserving.map_eq, Measure.map_map hm ofCoord_measurePreserving.measurable]
  exact h1.map_eq

theorem particles_measurePreserving : MeasurePreserving (particles : TState N d → _) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow (UnitAddTorus (Fin d)) (R d) (Fin N)).symm.comp
    ((MeasurePreserving.id volume).prod ofLp_measurePreserving)

/-- Two points of the torus have representatives at distance less than `ε`. -/
def Close (ε : ℝ) (p q : UnitAddTorus (Fin d)) : Prop :=
  ∃ a b : R d, (∀ k, ((a k : ℝ) : UnitAddCircle) = p k) ∧ (∀ k, ((b k : ℝ) : UnitAddCircle) = q k) ∧ ‖a - b‖ < ε

/-- Overlap of two particles. -/
def Over (ε : ℝ) (z w : Part d) : Prop := Close ε z.1 w.1

/-- No overlap is a condition on pairs of particles. -/
theorem mem_tOutside (ε : ℝ) (ω : TState N d) : ω ∈ TOutside N d ε ↔ particles ω ∈ Ok (Over ε) N := by
  constructor
  · rintro h i j hij ⟨a, b, ha, hb, hab⟩
    let x : Conf (R d) N := WithLp.toLp 2 fun l => if l = i then a else if l = j then b else (lift ω).1 l
    have hx : proj (x, ω.2) = ω := by
      refine Prod.ext (funext fun l => funext fun k => ?_) rfl
      change (((x l) k : ℝ) : UnitAddCircle) = ω.1 l k
      by_cases h1 : l = i
      · subst h1; simp only [x, if_true]; exact ha k
      · by_cases h2 : l = j
        · subst h2; simp only [x, h1, if_true, if_false]; exact hb k
        · have := congrFun (congrFun (congrArg Prod.fst (proj_lift ω)) l) k
          simp only [x, h1, h2, if_false]; exact this
    have h3 := h _ hx i j hij
    have h4 : x i - x j = a - b := by simp [x, hij.ne']
    change ε ≤ ‖x i - x j‖ at h3
    rw [h4] at h3
    exact absurd hab (not_lt.2 h3)
  · rintro h z rfl i j hij
    by_contra hlt
    exact h i j hij ⟨z.1 i, z.1 j, fun _ => rfl, fun _ => rfl, not_le.1 hlt⟩

theorem close_measurable (ε : ℝ) : MeasurableSet {p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) | Close ε p.1 p.2} := by
  let F : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → TState 2 d := fun p => (![p.1, p.2], 0)
  have hF : Measurable F := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_const
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have h := (hF (tOutside_measurable (N := 2) (d := d) ε)).compl
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_tOutside]
  constructor
  · exact fun hp ho => ho 0 1 (by decide) hp
  · intro ho
    by_contra hp
    refine ho fun i j hij => ?_
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact hp

theorem over_measurable (ε : ℝ) : MeasurableSet {p : Part d × Part d | Over ε p.1 p.2} :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) (close_measurable ε)

/-- The excluded region has volume at most `(2ε)^d`. -/
theorem close_volume (ε : ℝ) (q : UnitAddTorus (Fin d)) : volume {p | Close ε p q} ≤ ENNReal.ofReal (2 * ε) ^ d := by
  have h1 : {p | Close ε p q} ⊆ univ.pi fun k => Metric.closedBall (q k) ε := by
    rintro p ⟨a, b, ha, hb, hab⟩ k -
    rw [Metric.mem_closedBall, dist_eq_norm, ← ha, ← hb, ← AddCircle.coe_sub]
    refine (UnitAddCircle.norm_eq.trans_le ?_).trans ((PiLp.norm_apply_le (a - b) k).trans hab.le)
    have := round_le (a k - b k) 0
    simpa using this
  refine (measure_mono h1).trans ?_
  rw [volume_pi_pi]
  calc _ ≤ ∏ _k : Fin d, ENNReal.ofReal (2 * ε) := by
        refine Finset.prod_le_prod fun k _ => ?_
        rw [AddCircle.volume_closedBall]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = _ := by simp

/-! ## Product densities -/

theorem lintegral_prod_fin {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (g : Fin n → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ x, g i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), Fin.prod_univ_succ, ← ih _ fun i => hg i.succ]
    have := lintegral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ) (f := g 0)
      (g := fun y => ∏ i : Fin n, g i.succ (y i)) (hg 0).aemeasurable
      (Finset.measurable_fun_prod _ fun i _ => (hg i.succ).comp (measurable_pi_apply i)).aemeasurable
    rw [← this]
    refine lintegral_congr fun z => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- Independent particles with density `f` have density `∏ f`. -/
theorem indep_density {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ∏ i, f (x i)) = indep (μ.withDensity f) n := by
  refine Measure.pi_eq (μ := fun _ : Fin n => μ.withDensity f) (fun s hs => ?_) |>.symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have := lintegral_prod_fin μ n (fun i => (s i).indicator f) fun i => hf.indicator (hs i)
  simp_rw [lintegral_indicator (hs _)] at this
  simp_rw [withDensity_apply _ (hs _)]
  rw [← this]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ univ.pi s
  · rw [indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_univ_pi] using hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

/-! ## The initial law -/

/-- A probability density for one particle whose spatial density is at most `M`. -/
structure IsData (M : ℝ≥0∞) (f : Part d → ℝ≥0∞) : Prop where
  meas : Measurable f
  mass : ∫⁻ z, f z = 1
  space : ∀ p, ∫⁻ v, f (p, v) ≤ M

/-- The law of one particle. -/
noncomputable def law (f : Part d → ℝ≥0∞) : Measure (Part d) := volume.withDensity f

theorem IsData.prob {M : ℝ≥0∞} {f : Part d → ℝ≥0∞} (hf : IsData M f) : IsProbabilityMeasure (law f) :=
  ⟨by rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf.mass]⟩

theorem IsData.over {M : ℝ≥0∞} {f : Part d → ℝ≥0∞} (hf : IsData M f) (ε : ℝ) (w : Part d) :
    law f {z | Over ε z w} ≤ M * ENNReal.ofReal (2 * ε) ^ d := by
  have hm : MeasurableSet {p | Close ε p w.1} := (measurable_id.prodMk measurable_const) (close_measurable ε)
  have h1 : {z : Part d | Over ε z w} = {p | Close ε p w.1} ×ˢ univ := by ext; simp [Over]
  rw [law, h1, withDensity_apply _ (hm.prod MeasurableSet.univ), Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ hf.meas.aemeasurable]
  calc _ ≤ ∫⁻ _ in {p | Close ε p w.1}, M := lintegral_mono fun p => hf.space p
    _ = M * volume {p | Close ε p w.1} := by rw [setLIntegral_const]
    _ ≤ _ := by gcongr; exact close_volume ε w.1

/-- The product density `∏ f(x_i, v_i)` on states. -/
noncomputable def prodDens (f : Part d → ℝ≥0∞) (ω : TState N d) : ℝ≥0∞ := ∏ i, f (particles ω i)

/-- **Chaotic initial data**: the density `Z⁻¹ ∏ f(x_i, v_i)` on the states without overlap. -/
noncomputable def chaotic (f : Part d → ℝ≥0∞) (N : ℕ) (ε : ℝ) : Measure (TState N d) :=
  (∫⁻ ω in TOutside N d ε, prodDens f ω)⁻¹ • (volume.restrict (TOutside N d ε)).withDensity (prodDens f)

theorem prodDens_measurable {f : Part d → ℝ≥0∞} (hf : Measurable f) : Measurable (prodDens f : TState N d → _) :=
  Finset.measurable_fun_prod _ fun i _ =>
    hf.comp ((measurable_pi_apply i).comp particles_measurePreserving.measurable)

/-- Seen particle by particle, chaotic data are independent particles conditioned on no overlap. -/
theorem chaotic_particles {M : ℝ≥0∞} {f : Part d → ℝ≥0∞} (hf : IsData M f) (ε : ℝ) :
    haveI := hf.prob
    (chaotic f N ε).map particles = excl (law f) (Over ε) N := by
  have := hf.prob
  have : IsProbabilityMeasure ((volume : Measure (Part d)).withDensity f) := hf.prob
  have hO := ok_measurable (over_measurable (d := d) ε) N
  have hpre : TOutside N d ε = particles ⁻¹' Ok (Over ε) N := by ext ω; exact mem_tOutside ε ω
  have hg : Measurable fun x : Fin N → Part d => ∏ i, f (x i) :=
    Finset.measurable_fun_prod _ fun i _ => hf.meas.comp (measurable_pi_apply i)
  have h1 : ((volume : Measure (TState N d)).withDensity (prodDens f)).map particles = indep (law f) N := by
    rw [law, ← indep_density volume hf.meas N]
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply particles_measurePreserving.measurable hA, withDensity_apply _ hA,
      withDensity_apply _ (particles_measurePreserving.measurable hA)]
    exact particles_measurePreserving.setLIntegral_comp_preimage hA hg
  have h2 : ∀ A, MeasurableSet A → ((volume : Measure (TState N d)).withDensity (prodDens f)) (particles ⁻¹' A) =
      indep (law f) N A := fun A hA => by rw [← h1, Measure.map_apply particles_measurePreserving.measurable hA]
  have hZ : ∫⁻ ω in TOutside N d ε, prodDens f ω = part (law f) (Over ε) N := by
    rw [← withDensity_apply _ (tOutside_measurable ε), hpre, h2 _ hO, part]
  rw [chaotic, hZ, excl, Measure.map_smul, ← restrict_withDensity (tOutside_measurable ε), hpre,
    ← Measure.restrict_map particles_measurePreserving.measurable hO, h1]
  exact particles_measurePreserving.measurable.aemeasurable

/-- The law of the first `s` of `s + m` particles. -/
noncomputable def marginal (s m : ℕ) (μ : Measure (TState (s + m) d)) : Measure (Fin s → Part d) :=
  μ.map fun ω => first s m (particles ω)

theorem chaotic_marginal {M : ℝ≥0∞} {f : Part d → ℝ≥0∞} (hf : IsData M f) (ε : ℝ) (s m : ℕ) :
    haveI := hf.prob
    marginal s m (chaotic f (s + m) ε) = (excl (law f) (Over ε) (s + m)).map (first s m) := by
  have := hf.prob
  rw [← chaotic_particles hf, Measure.map_map (first_measurable s m) particles_measurePreserving.measurable]
  rfl

theorem chaotic_prob {M : ℝ≥0∞} {f : Part d → ℝ≥0∞} (hf : IsData M f) {ε : ℝ}
    (hN : (N : ℝ≥0∞) * (M * ENNReal.ofReal (2 * ε) ^ d) < 1) : IsProbabilityMeasure (chaotic f N ε) := by
  have := hf.prob
  rw [← Measure.isProbabilityMeasure_map_iff particles_measurePreserving.measurable.aemeasurable, chaotic_particles hf]
  exact excl_prob (over_measurable ε) (hf.over ε) hN

/-- **Bounds for the marginals, uniform in the number of spheres.** -/
theorem chaotic_marginal_le {M : ℝ≥0∞} {f : Part d → ℝ≥0∞} (hf : IsData M f) {ε : ℝ} {s m : ℕ}
    (hN : ((s + m : ℕ) : ℝ≥0∞) * (M * ENNReal.ofReal (2 * ε) ^ d) < 1) :
    marginal s m (chaotic f (s + m) ε) ≤ ((1 - ((s + m : ℕ) : ℝ≥0∞) * (M * ENNReal.ofReal (2 * ε) ^ d)) ^ s)⁻¹ •
      (volume : Measure (Fin s → Part d)).withDensity fun x => ∏ i, f (x i) := by
  have := hf.prob
  have : IsProbabilityMeasure ((volume : Measure (Part d)).withDensity f) := hf.prob
  rw [chaotic_marginal hf, volume_pi, indep_density volume hf.meas s]
  exact marginal_le (over_measurable ε) (hf.over ε) hN

/-- **Chaos in the Boltzmann-Grad limit**: if `ε → 0` and `N ε^{d-1}` stays bounded, the law of the first `s` spheres
converges to independent particles with density `f`, uniformly over all events. -/
theorem chaotic_limit [NeZero d] {M : ℝ≥0∞} (hM : M ≠ ∞) {f : Part d → ℝ≥0∞} (hf : IsData M f) (s : ℕ)
    {m : ℕ → ℕ} {ε : ℕ → ℝ} {C : ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hC : ∀ n, ((s + m n : ℕ) : ℝ) * ε n ^ (d - 1) ≤ C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ A, MeasurableSet A →
      |(marginal s (m n) (chaotic f (s + m n) (ε n))).real A -
        ((volume : Measure (Fin s → Part d)).withDensity fun x => ∏ i, f (x i)).real A| ≤ η := by
  have := hf.prob
  have : IsProbabilityMeasure ((volume : Measure (Part d)).withDensity f) := hf.prob
  set u : ℕ → ℝ≥0∞ := fun n => ((s + m n : ℕ) : ℝ≥0∞) * (M * ENNReal.ofReal (2 * ε n) ^ d) with hu
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (NeZero.one_le)
  have h0 : Tendsto u atTop (𝓝 0) := by
    have h1 : ∀ n, u n ≤ ENNReal.ofReal (M.toReal * 2 ^ d * C * ε n) := fun n => by
      have e : u n = ENNReal.ofReal (M.toReal * 2 ^ d * (((s + m n : ℕ) : ℝ) * ε n ^ (d - 1)) * ε n) := by
        have : M.toReal * 2 ^ d * (((s + m n : ℕ) : ℝ) * ε n ^ (d - 1)) * ε n =
            ((s + m n : ℕ) : ℝ) * (M.toReal * (2 * ε n) ^ d) := by
          have h2 : ε n ^ d = ε n ^ (d - 1) * ε n := by rw [← pow_succ, hd]
          rw [mul_pow, h2]; ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal hM, ENNReal.ofReal_pow (by linarith [hε n])]
      rw [e]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hC n
      have := (hε n).le
      gcongr
    have h2 : Tendsto (fun n => ENNReal.ofReal (M.toReal * 2 ^ d * C * ε n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (hε0.const_mul (M.toReal * 2 ^ d * C))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) h1
  have h3 : Tendsto (fun n => (((1 - u n) ^ s)⁻¹).toReal - 1) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => ((1 - u n) ^ s)⁻¹) atTop (𝓝 ((1 - 0) ^ s)⁻¹) :=
      ((ENNReal.continuous_pow s).tendsto _ |>.comp (ENNReal.Tendsto.sub tendsto_const_nhds h0 (.inl ENNReal.one_ne_top))).inv
    have h5 := (ENNReal.tendsto_toReal (by simp)).comp h4
    have h6 := h5.sub_const 1
    simpa using h6
  filter_upwards [h0.eventually (gt_mem_nhds one_pos), h3.eventually (gt_mem_nhds hη)] with n hn1 hn2 A hA
  rw [chaotic_marginal hf, volume_pi, indep_density volume hf.meas s]
  exact (marginal_close (over_measurable (ε n)) (hf.over (ε n)) hn1 hA).trans hn2.le

end PhysChem.Kinetic.Torus
