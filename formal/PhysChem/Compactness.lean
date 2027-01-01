import PhysChem.FreeEvolution

/-!
# Compactness from bounded kinetic energy and uniform decay

* `wint w f = ∫ w |f|²`, for a weight with values in `[0, ∞]`. It is lower semicontinuous on `L²`.
* `kin f = ∫ |2πξ|² |𝓕 f|²`, the kinetic energy `⟪f, -Δ f⟫`, which is `∞` when it is not finite.
* `isCompact_kin`: wave functions with bounded norm, bounded kinetic energy and uniformly small mass
  far away form a compact subset of `L²`.

Proof of compactness: pass to a weakly convergent subsequence. After a cut-off in frequency and in
space the functions converge pointwise and are bounded, so they converge in `L²`. The error of the
cut-offs is small, uniformly in the sequence.
-/

namespace PhysChem.Quantum

open MeasureTheory FourierTransform Filter Topology Set
open scoped SchwartzMap InnerProductSpace Real ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Weighted integrals -/

/-- `∫ w |f|²`. -/
noncomputable def wint (w : E → ℝ≥0∞) (f : L2 E) : ℝ≥0∞ := ∫⁻ x, w x * ‖f x‖ₑ ^ 2

theorem ofReal_norm_sq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem ofReal_norm_sq' (f : L2 E) : ENNReal.ofReal (‖f‖ ^ 2) = ‖f‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem meas_sq (f : L2 E) : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) volume :=
  (Lp.aestronglyMeasurable f).eNorm.pow_const 2

theorem wint_one (f : L2 E) : wint (fun _ => 1) f = ‖f‖ₑ ^ 2 := by
  rw [← ofReal_norm_sq', norm_sq_L2, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq f)
    (Eventually.of_forall fun _ => by positivity), wint]
  simp only [one_mul, ofReal_norm_sq]

theorem wint_mono {w w' : E → ℝ≥0∞} (h : ∀ x, w x ≤ w' x) (f : L2 E) : wint w f ≤ wint w' f :=
  lintegral_mono fun x => mul_le_mul_left (h x) _

theorem wint_congr {w : E → ℝ≥0∞} {f g : L2 E} (h : ∀ᵐ x, ‖f x‖ₑ = ‖g x‖ₑ) :
    wint w f = wint w g :=
  lintegral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

theorem wint_add_weight {w : E → ℝ≥0∞} (hw : Measurable w) (w' : E → ℝ≥0∞) (f : L2 E) :
    wint (fun x => w x + w' x) f = wint w f + wint w' f := by
  simp only [wint, add_mul]
  exact lintegral_add_left' (hw.aemeasurable.mul (meas_sq f)) _

theorem wint_const_mul {w : E → ℝ≥0∞} (hw : Measurable w) (c : ℝ≥0∞) (f : L2 E) :
    wint (fun x => c * w x) f = c * wint w f := by
  simp only [wint, mul_assoc]
  exact lintegral_const_mul'' _ (hw.aemeasurable.mul (meas_sq f))

theorem wint_sum {ι : Type*} (s : Finset ι) {w : ι → E → ℝ≥0∞} (hw : ∀ i, Measurable (w i))
    (f : L2 E) : wint (fun x => ∑ i ∈ s, w i x) f = ∑ i ∈ s, wint (w i) f := by
  simp only [wint, Finset.sum_mul]
  exact lintegral_finsetSum' _ fun i _ => (hw i).aemeasurable.mul (meas_sq f)

/-- A subsequence converges almost everywhere. -/
theorem exists_ae_subseq {u : ℕ → L2 E} {f : L2 E} (h : Tendsto u atTop (𝓝 f)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x, Tendsto (fun n => u (ns n) x) atTop (𝓝 (f x)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

theorem wint_closed {w : E → ℝ≥0∞} (hw : Measurable w) (C : ℝ≥0∞) :
    IsClosed {f : L2 E | wint w f ≤ C} := by
  refine IsSeqClosed.isClosed fun u f hu h => ?_
  obtain ⟨ns, -, hae⟩ := exists_ae_subseq h
  calc wint w f ≤ ∫⁻ x, liminf (fun n => w x * ‖u (ns n) x‖ₑ ^ 2) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        by_cases h0 : f x = 0
        · simp [h0]
        have h1 : Tendsto (fun n => ‖u (ns n) x‖ₑ ^ 2) atTop (𝓝 (‖f x‖ₑ ^ 2)) :=
          (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hx.eNorm
        have h2 := ENNReal.Tendsto.const_mul (a := w x) h1 (Or.inl (by simpa using h0))
        exact h2.liminf_eq.ge
    _ ≤ liminf (fun n => wint w (u (ns n))) atTop :=
        lintegral_liminf_le' fun n => hw.aemeasurable.mul (meas_sq _)
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hu (ns n))

theorem wint_lsc {w : E → ℝ≥0∞} (hw : Measurable w) : LowerSemicontinuous (wint w) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun C => wint_closed hw C

/-- Parallelogram identity. -/
theorem wint_parallelogram {w : E → ℝ≥0∞} (hw : Measurable w) (f g : L2 E) :
    wint w (f + g) + wint w (f - g) = 2 * wint w f + 2 * wint w g := by
  have hm : ∀ f : L2 E, AEMeasurable (fun x => w x * ‖f x‖ₑ ^ 2) volume :=
    fun f => hw.aemeasurable.mul (meas_sq f)
  rw [wint, wint, wint, wint, ← lintegral_add_left' (hm _), ← lintegral_const_mul'' _ (hm _),
    ← lintegral_const_mul'' _ (hm _), ← lintegral_add_left' ((hm _).const_mul _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x h1 h2
  rw [h1, h2, Pi.add_apply, Pi.sub_apply]
  have h3 : ‖f x + g x‖ₑ ^ 2 + ‖f x - g x‖ₑ ^ 2 = 2 * ‖f x‖ₑ ^ 2 + 2 * ‖g x‖ₑ ^ 2 := by
    simp only [← ofReal_norm_sq]
    have h2' : ∀ r : ℝ, 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := fun r => by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), h2', h2',
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have := parallelogram_law_with_norm ℝ (f x) (g x)
    congr 1; nlinarith
  rw [← mul_add, h3]; ring

theorem wint_smul (w : E → ℝ≥0∞) (c : ℂ) (f : L2 E) : wint w (c • f) = ‖c‖ₑ ^ 2 * wint w f := by
  rw [wint, wint, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x h
  rw [h, Pi.smul_apply, enorm_smul, mul_pow]; ring

theorem wint_add_le {w : E → ℝ≥0∞} (hw : Measurable w) (f g : L2 E) :
    wint w (f + g) ≤ 2 * wint w f + 2 * wint w g :=
  (wint_parallelogram hw f g) ▸ le_self_add

/-! ## Cut-offs -/

/-- `1_A f`. -/
noncomputable def cut {A : Set E} (hA : MeasurableSet A) (f : L2 E) : L2 E :=
  ((Lp.memLp f).indicator hA.nullMeasurableSet).toLp _

variable {A : Set E} (hA : MeasurableSet A)

theorem cut_coe (f : L2 E) : cut hA f =ᵐ[volume] A.indicator f := MemLp.coeFn_toLp _

theorem wint_cut (w : E → ℝ≥0∞) (f : L2 E) : wint w (cut hA f) = wint (A.indicator w) f := by
  refine lintegral_congr_ae ?_
  filter_upwards [cut_coe hA f] with x hx
  rw [hx]
  by_cases h : x ∈ A <;> simp [h]

theorem wint_cut_le (w : E → ℝ≥0∞) (f : L2 E) : wint w (cut hA f) ≤ wint w f := by
  rw [wint_cut]; exact wint_mono (fun x => indicator_le_self _ _ x) f

theorem norm_cut_le (f : L2 E) : ‖cut hA f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cut_coe hA f] with x hx
  rw [hx]; exact norm_indicator_le_norm_self _ _

theorem cut_sub (f g : L2 E) : cut hA (f - g) = cut hA f - cut hA g := by
  refine Lp.ext ?_
  filter_upwards [cut_coe hA f, cut_coe hA g, cut_coe hA (f - g), Lp.coeFn_sub f g,
    Lp.coeFn_sub (cut hA f) (cut hA g)] with x h1 h2 h3 h4 h5
  rw [h3, h5, Pi.sub_apply, h1, h2]
  by_cases h : x ∈ A
  · simp only [indicator_of_mem h]; exact h4
  · simp [h]

theorem cut_continuous : Continuous (cut hA) :=
  LipschitzWith.continuous (K := 1) <| LipschitzWith.of_dist_le_mul fun f g => by
    rw [dist_eq_norm, dist_eq_norm, ← cut_sub, NNReal.coe_one, one_mul]; exact norm_cut_le hA _

theorem sub_cut (f : L2 E) : f - cut hA f = cut hA.compl f := by
  refine Lp.ext ?_
  filter_upwards [cut_coe hA f, cut_coe hA.compl f, Lp.coeFn_sub f (cut hA f)] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]
  by_cases h : x ∈ A <;> simp [h]

theorem enorm_cut (f : L2 E) : ‖cut hA f‖ₑ ^ 2 = wint (A.indicator fun _ => 1) f := by
  rw [← wint_one, wint_cut]

include hA in
/-- The mass in a set is continuous on `L²`. -/
theorem mass_continuous : Continuous (wint (A.indicator fun _ => 1) : L2 E → ℝ≥0∞) := by
  have : (wint (A.indicator fun _ => 1) : L2 E → ℝ≥0∞) = fun f => ‖cut hA f‖ₑ ^ 2 :=
    funext fun f => (enorm_cut hA f).symm
  rw [this]
  exact (ENNReal.continuous_pow 2).comp (cut_continuous hA).eNorm

/-! ## Kinetic energy and cut-off in frequency -/

noncomputable def kinW (ξ : E) : ℝ≥0∞ := ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2)

omit [FiniteDimensional ℝ E] in
theorem kinW_meas : Measurable (kinW (E := E)) := by unfold kinW; fun_prop

/-- Kinetic energy `∫ |2πξ|² |𝓕 f|²`, in `[0, ∞]`. -/
noncomputable def kin (f : L2 E) : ℝ≥0∞ := wint kinW (𝓕 f : L2 E)

theorem fourier_continuous : Continuous (fun f : L2 E => (𝓕 f : L2 E)) :=
  (Lp.fourierTransformₗᵢ E ℂ).continuous

theorem kin_lsc : LowerSemicontinuous (kin (E := E)) :=
  fun f => (wint_lsc kinW_meas (𝓕 f : L2 E)).comp fourier_continuous.continuousAt

theorem fourier_add' (f g : L2 E) : (𝓕 (f + g) : L2 E) = 𝓕 f + 𝓕 g :=
  map_add (Lp.fourierTransformₗᵢ E ℂ) f g
theorem fourier_sub' (f g : L2 E) : (𝓕 (f - g) : L2 E) = 𝓕 f - 𝓕 g :=
  map_sub (Lp.fourierTransformₗᵢ E ℂ) f g
theorem fourier_smul' (c : ℂ) (f : L2 E) : (𝓕 (c • f) : L2 E) = c • 𝓕 f :=
  map_smul (Lp.fourierTransformₗᵢ E ℂ) c f

theorem kin_parallelogram (f g : L2 E) :
    kin (f + g) + kin (f - g) = 2 * kin f + 2 * kin g := by
  rw [kin, kin, fourier_add', fourier_sub']; exact wint_parallelogram kinW_meas _ _

theorem kin_smul (c : ℂ) (f : L2 E) : kin (c • f) = ‖c‖ₑ ^ 2 * kin f := by
  rw [kin, fourier_smul', wint_smul]; rfl

theorem kin_add_le (f g : L2 E) : kin (f + g) ≤ 2 * kin f + 2 * kin g :=
  (kin_parallelogram f g) ▸ le_self_add

theorem ball_meas (r : ℝ) : MeasurableSet (Metric.closedBall (0 : E) r) :=
  Metric.isClosed_closedBall.measurableSet

/-- Cut-off at frequency `M`. -/
noncomputable def low (M : ℝ) (f : L2 E) : L2 E := 𝓕⁻ (cut (ball_meas M) (𝓕 f : L2 E))

theorem fourier_low (M : ℝ) (f : L2 E) : (𝓕 (low M f) : L2 E) = cut (ball_meas M) (𝓕 f) :=
  fourier_fourierInv_eq _

theorem kin_low_le (M : ℝ) (f : L2 E) : kin (low M f) ≤ kin f := by
  rw [kin, fourier_low]; exact wint_cut_le _ _ _

theorem kin_low_lt_top (M : ℝ) (f : L2 E) : kin (low M f) < ⊤ := by
  rw [kin, fourier_low, wint_cut]
  refine lt_of_le_of_lt (wint_mono (w' := fun _ => ENNReal.ofReal ((2 * π * M) ^ 2) * 1)
    (fun ξ => ?_) _) ?_
  · by_cases h : ξ ∈ Metric.closedBall (0 : E) M
    · rw [indicator_of_mem h, mul_one]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)
    · rw [indicator_of_notMem h]; exact zero_le
  · rw [wint_const_mul measurable_const, wint_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

theorem norm_low_le (M : ℝ) (f : L2 E) : ‖low M f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_fourier_eq, fourier_low]
  exact (norm_cut_le _ _).trans_eq (Lp.norm_fourier_eq f)

theorem low_error {M : ℝ} (hM : 0 ≤ M) (f : L2 E) :
    ENNReal.ofReal ((2 * π * M) ^ 2) * ‖f - low M f‖ₑ ^ 2 ≤ kin f := by
  have h1 : ‖f - low M f‖ₑ ^ 2 = wint ((Metric.closedBall (0 : E) M)ᶜ.indicator fun _ => 1) (𝓕 f) := by
    rw [← ofReal_norm_sq', ← Lp.norm_fourier_eq, fourier_sub', fourier_low, sub_cut, ofReal_norm_sq',
      enorm_cut]
  rw [h1, ← wint_const_mul (measurable_const.indicator (ball_meas M).compl)]
  refine wint_mono (fun ξ => ?_) _
  by_cases h : ξ ∈ Metric.closedBall (0 : E) M
  · simp [h]
  · rw [indicator_of_mem h, mul_one]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_left (by simpa using (not_le.mp (by simpa using h)).le) (by positivity)

/-! ## The Fourier transform on `L¹ ∩ L²` -/

theorem fourierInv_ae {G : L2 E} (hG : Integrable G) :
    (𝓕⁻ G : L2 E) =ᵐ[volume] (𝓕⁻ (G : E → ℂ) : E → ℂ) := by
  have hc : Continuous (𝓕⁻ (G : E → ℂ) : E → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact (continuous_inner (𝕜 := ℝ) (E := E)).neg) hG
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) hc.locallyIntegrable fun g hg hs => ?_
  have hs' : HasCompactSupport fun x => ((g x : ℝ) : ℂ) := hs.comp_left Complex.ofReal_zero
  let φ : 𝓢(E, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hφ : ∀ x, φ x = ((g x : ℝ) : ℂ) := fun _ => rfl
  have h1 : ∫ x, φ x * (𝓕⁻ G : L2 E) x = ∫ x, (𝓕⁻ φ : 𝓢(E, ℂ)) x * G x := by
    rw [← distr_apply, ← distr_apply]
    have : distr (𝓕⁻ G : L2 E) = 𝓕⁻ (distr G) := (Lp.fourierInv_toTemperedDistribution_eq G).symm
    rw [this]; rfl
  have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure E))
    (ν := (volume : Measure E)) (L := -innerₗ E) (f := φ) (g := G) Real.continuous_fourierChar
    (by exact (continuous_inner (𝕜 := ℝ) (E := E)).neg) φ.integrable hG
  have h3 : ∀ x, (𝓕⁻ φ : 𝓢(E, ℂ)) x =
      VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E) φ x := fun x => by
    rw [SchwartzMap.fourierInv_coe]; rfl
  have h4 : VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E).flip (G : E → ℂ) =
      (𝓕⁻ (G : E → ℂ) : E → ℂ) := by
    funext x
    simp only [VectorFourier.fourierIntegral, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [real_inner_comm]
  simp only [smul_eq_mul, h4, ← h3] at h2
  calc ∫ x, g x • (𝓕⁻ G : L2 E) x = ∫ x, φ x * (𝓕⁻ G : L2 E) x := by
        simp only [hφ, Complex.real_smul]
    _ = ∫ x, φ x * (𝓕⁻ (G : E → ℂ) : E → ℂ) x := by rw [h1, h2]
    _ = _ := by simp only [hφ, Complex.real_smul]

/-- The plane wave with frequency cut-off. -/
theorem wave_memLp (M : ℝ) (x : E) : MemLp ((Metric.closedBall (0 : E) M).indicator
    fun v => Complex.exp (-((2 * π * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I)) 2 volume := by
  refine (memLp_indicator_const 2 (ball_meas (E := E) M).nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_closedBall_lt_top).ne)).of_le
    ((by fun_prop : Continuous fun v : E =>
      Complex.exp (-((2 * π * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.indicator
        (ball_meas M)) (Eventually.of_forall fun v => ?_)
  by_cases h : v ∈ Metric.closedBall (0 : E) M
  · rw [indicator_of_mem h, indicator_of_mem h, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      norm_one]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

noncomputable def wave (M : ℝ) (x : E) : L2 E := (wave_memLp M x).toLp _

theorem norm_wave (M : ℝ) (x : E) : ‖wave M x‖ ≤ ‖wave M (0 : E)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(wave_memLp M x).coeFn_toLp, (wave_memLp M (0 : E)).coeFn_toLp] with v h1 h2
  rw [wave, wave, h1, h2]
  by_cases h : v ∈ Metric.closedBall (0 : E) M
  · rw [indicator_of_mem h, indicator_of_mem h, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- After a frequency cut-off, point values are inner products. -/
theorem low_ae (M : ℝ) (f : L2 E) :
    low M f =ᵐ[volume] fun x => ⟪(𝓕⁻ (wave M x) : L2 E), f⟫_ℂ := by
  have hi : Integrable (cut (ball_meas M) (𝓕 f : L2 E)) := by
    refine Integrable.congr ?_ (cut_coe (ball_meas M) (𝓕 f : L2 E)).symm
    exact (integrable_indicator_iff (ball_meas M)).mpr
      (((Lp.memLp _).locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall _ _))
  refine (fourierInv_ae hi).trans (Eventually.of_forall fun x => ?_)
  change (𝓕⁻ (⇑(cut (ball_meas M) (𝓕 f : L2 E))) : E → ℂ) x = ⟪(𝓕⁻ (wave M x) : L2 E), f⟫_ℂ
  rw [← Lp.inner_fourier_eq, fourier_fourierInv_eq, L2.inner_def, Real.fourierInv_eq']
  refine integral_congr_ae ?_
  filter_upwards [(wave_memLp M x).coeFn_toLp, cut_coe (ball_meas M) (𝓕 f : L2 E)] with v h1 h2
  rw [wave, h1, h2]
  by_cases h : v ∈ Metric.closedBall (0 : E) M
  · rw [indicator_of_mem h, indicator_of_mem h, RCLike.inner_apply, ← Complex.exp_conj, smul_eq_mul,
      mul_comm]
    congr 2
    have h2c : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp [mul_comm, h2c]
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

/-! ## Weak compactness -/

instance : SecondCountableTopology (L2 E) :=
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  inferInstance

theorem exists_weak_limit {u : ℕ → L2 E} {r : ℝ} (hu : ∀ n, ‖u n‖ ≤ r) :
    ∃ (f : L2 E) (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ g, Tendsto (fun n => ⟪g, u (ns n)⟫_ℂ) atTop (𝓝 ⟪g, f⟫_ℂ) := by
  let D := InnerProductSpace.toDual ℂ (L2 E)
  obtain ⟨a, -, ns, hns, ha⟩ := WeakDual.isSeqCompact_closedBall (𝕜 := ℂ) (E := L2 E) 0 r
    (x := fun n => StrongDual.toWeakDual (D (u n))) fun n => by
      change D (u n) ∈ Metric.closedBall 0 r
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact hu n
  refine ⟨D.symm (WeakDual.toStrongDual a), ns, hns, fun g => ?_⟩
  have h1 := ((WeakDual.continuous_eval continuous_id g).tendsto a).comp ha
  have h2 := (Complex.continuous_conj.tendsto _).comp h1
  have e1 : ∀ n, ⟪g, u (ns n)⟫_ℂ = starRingEnd ℂ ((StrongDual.toWeakDual (D (u (ns n)))) g) :=
    fun n => (inner_conj_symm (𝕜 := ℂ) g (u (ns n))).symm
  have e2 : ⟪g, D.symm (WeakDual.toStrongDual a)⟫_ℂ = starRingEnd ℂ (a g) := by
    rw [← inner_conj_symm (𝕜 := ℂ), InnerProductSpace.toDual_symm_apply]; rfl
  simp only [e1, e2]
  exact h2

theorem cauchySeq_of_approx {F : Type*} [NormedAddCommGroup F] {u : ℕ → F}
    (h : ∀ ε > 0, ∃ v : ℕ → F, CauchySeq v ∧ ∀ n, ‖u n - v n‖ ≤ ε) : CauchySeq u := by
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨v, hv, huv⟩ := h (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hv (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1 ⊢
  have h2 : u n - u N = (u n - v n) + (v n - v N) - (u N - v N) := by abel
  rw [h2]
  have h3 := norm_sub_le ((u n - v n) + (v n - v N)) (u N - v N)
  have h4 := norm_add_le (u n - v n) (v n - v N)
  linarith [huv n, huv N]

theorem norm_le_of_enorm_sq {f : L2 E} {r : ℝ} (hr : 0 ≤ r) (h : ‖f‖ₑ ^ 2 ≤ ENNReal.ofReal (r ^ 2)) :
    ‖f‖ ≤ r := by
  rw [← ofReal_norm_sq', ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact le_of_sq_le_sq h hr

/-- **Compactness.** -/
theorem isCompact_kin {C : ℝ≥0∞} (hC : C ≠ ⊤) (R : ℕ → ℝ) {τ : ℕ → ℝ≥0∞}
    (hτ : Tendsto τ atTop (𝓝 0)) :
    IsCompact {f : L2 E | ‖f‖ₑ ^ 2 ≤ C ∧ kin f ≤ C ∧
      ∀ k, wint ((Metric.closedBall (0 : E) (R k))ᶜ.indicator fun _ => 1) f ≤ τ k} := by
  refine IsSeqCompact.isCompact fun u hu => ?_
  have hb : ∀ n, ‖u n‖ ≤ √C.toReal := fun n => norm_le_of_enorm_sq (Real.sqrt_nonneg _) (by
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]; exact (hu n).1)
  obtain ⟨f, ns, hns, hf⟩ := exists_weak_limit hb
  have hcauchy : CauchySeq (u ∘ ns) := by
    refine cauchySeq_of_approx fun ε hε => ?_
    have hε' : 0 < ENNReal.ofReal ((ε / 2) ^ 2) := by simp; positivity
    obtain ⟨k, hk⟩ := (hτ.eventually_le_const hε').exists
    obtain ⟨M, hM, hMC⟩ : ∃ M : ℝ, 0 < M ∧
        C ≤ ENNReal.ofReal ((2 * π * M) ^ 2) * ENNReal.ofReal ((ε / 2) ^ 2) := by
      refine ⟨(√C.toReal + 1) / (π * ε), by positivity, ?_⟩
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_toReal hC).symm.le.trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have : (2 * π * ((√C.toReal + 1) / (π * ε))) ^ 2 * (ε / 2) ^ 2 = (√C.toReal + 1) ^ 2 := by
        field_simp
      rw [this]
      nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := C)), Real.sqrt_nonneg C.toReal]
    have hB := ball_meas (E := E) (R k)
    refine ⟨fun n => cut hB (low M (u (ns n))), ?_, fun n => ?_⟩
    · have hco : ∀ g : L2 E, cut hB (low M g) =ᵐ[volume]
          (Metric.closedBall (0 : E) (R k)).indicator
            fun x => ⟪(𝓕⁻ (wave M x) : L2 E), g⟫_ℂ := fun g => by
        filter_upwards [cut_coe hB (low M g), low_ae M g] with x h1 h2
        rw [h1]
        by_cases h : x ∈ Metric.closedBall (0 : E) (R k) <;> simp [h, h2]
      have hn : ∀ x : E, ‖(𝓕⁻ (wave M x) : L2 E)‖ ≤ ‖wave M (0 : E)‖ := fun x => by
        rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq]; exact norm_wave M x
      refine (tendsto_L2 (f := cut hB (low M f)) (fun n => hco (u (ns n)))
        (G := (Metric.closedBall (0 : E) (R k)).indicator
          fun _ => ‖wave M (0 : E)‖ * (√C.toReal + ‖f‖)) ?_ ?_ ?_).cauchySeq
      · have : (fun x => (Metric.closedBall (0 : E) (R k)).indicator
            (fun _ => ‖wave M (0 : E)‖ * (√C.toReal + ‖f‖)) x ^ 2) =
            (Metric.closedBall (0 : E) (R k)).indicator
              fun _ => (‖wave M (0 : E)‖ * (√C.toReal + ‖f‖)) ^ 2 := by
          funext x
          by_cases h : x ∈ Metric.closedBall (0 : E) (R k) <;> simp [h]
        rw [this]
        exact (integrable_indicator_iff hB).mpr (integrableOn_const (measure_closedBall_lt_top).ne)
      · refine Eventually.of_forall fun n => ?_
        filter_upwards [hco f] with x hx
        rw [hx]
        by_cases h : x ∈ Metric.closedBall (0 : E) (R k)
        · simp only [indicator_of_mem h]
          rw [← inner_sub_right]
          refine (norm_inner_le_norm _ _).trans (mul_le_mul (hn x) ?_ (norm_nonneg _) (norm_nonneg _))
          exact (norm_sub_le _ _).trans (add_le_add_left (hb _) _)
        · simp [h]
      · filter_upwards [hco f] with x hx
        rw [hx]
        by_cases h : x ∈ Metric.closedBall (0 : E) (R k)
        · simp only [indicator_of_mem h]; exact hf _
        · simp only [indicator_of_notMem h]; exact tendsto_const_nhds
    · obtain ⟨-, h2, h3⟩ := hu (ns n)
      have e : (u ∘ ns) n - cut hB (low M (u (ns n))) =
          cut hB.compl (u (ns n)) + cut hB (u (ns n) - low M (u (ns n))) := by
        rw [cut_sub, ← sub_cut hB]; simp
      have a1 : ‖cut hB.compl (u (ns n))‖ ≤ ε / 2 :=
        norm_le_of_enorm_sq (by positivity) ((enorm_cut hB.compl _).le.trans ((h3 k).trans hk))
      have a2 : ‖u (ns n) - low M (u (ns n))‖ ≤ ε / 2 := by
        refine norm_le_of_enorm_sq (by positivity) ?_
        have hp : ENNReal.ofReal ((2 * π * M) ^ 2) ≠ 0 := by simp; positivity
        exact (ENNReal.mul_le_mul_iff_right hp ENNReal.ofReal_ne_top).mp
          (((low_error hM.le _).trans h2).trans hMC)
      rw [e]
      exact (norm_add_le _ _).trans (by linarith [(norm_cut_le hB (u (ns n) - low M (u (ns n)))).trans a2])
  obtain ⟨f', hf'⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨f', ?_, ns, hns, hf'⟩
  have c1 : IsClosed {f : L2 E | ‖f‖ₑ ^ 2 ≤ C} := by
    simp only [← wint_one]; exact wint_closed measurable_const C
  have c2 : IsClosed {f : L2 E | kin f ≤ C} :=
    lowerSemicontinuous_iff_isClosed_preimage.mp kin_lsc C
  refine ⟨c1.mem_of_tendsto hf' (Eventually.of_forall fun n => (hu _).1),
    c2.mem_of_tendsto hf' (Eventually.of_forall fun n => (hu _).2.1), fun k => ?_⟩
  exact (wint_closed (measurable_const.indicator (ball_meas (R k)).compl) (τ k)).mem_of_tendsto hf'
    (Eventually.of_forall fun n => (hu _).2.2 k)

end PhysChem.Quantum
