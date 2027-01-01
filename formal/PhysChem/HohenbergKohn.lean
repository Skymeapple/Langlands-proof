import PhysChem.DensityFunctional

/-!
# Density functional theory for atoms and molecules, and the Hohenberg–Kohn theorem

* `nuclear_isPotential`: the Coulomb potential of nuclei is admissible.
* `fermiEnergy_eq_operator`: the ground state energy of `DensityFunctional` is the infimum of
  `⟪ψ, H ψ⟫` for the self-adjoint molecular Hamiltonian `H` of `Coulomb`, over normalised
  antisymmetric wave functions in its domain.
* `levy_lieb_molecule`: that energy is `inf_ρ (F(ρ) + ∫ v dρ)`, with `F` independent of the nuclei.
* `hohenberg_kohn`: if two external potentials have ground states with the same density, and one of
  these states vanishes only on a null set, the potentials differ by a constant almost everywhere.

The condition on zeros is the usual gap in textbook proofs. For general potentials it is a unique
continuation theorem, which is not proved here, so it is an explicit hypothesis.
-/

namespace PhysChem.Quantum

open MeasureTheory FourierTransform Filter Topology Set
open scoped SchwartzMap InnerProductSpace Laplacian Real ENNReal NNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The frequency cut-off as an approximation -/

theorem isKin_iff {f k : L2 E} : IsKin f k ↔
    𝓕 k =ᵐ[volume] fun ξ => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f : L2 E) ξ := by
  refine ⟨IsKin.fourier_ae, fun h => ?_⟩
  have hn := normSq_temperate (E := E)
  have ht : (fun ξ : E => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    push_cast
    have := (Function.HasTemperateGrowth.const (E := E) (((2 * π) ^ 2 : ℝ) : ℂ)).mul hn
    convert this using 2
    push_cast; rfl
  have h1 := (distr_smul_iff ht).mpr h
  have e : 𝓕 (-Δ (distr f)) = TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : E => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) (distr (𝓕 f : L2 E)) := by
    rw [distr_fourier, TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_apply, neg_smul, neg_neg]
    rw [show (fun ξ : E => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
      (((2 * π) ^ 2 : ℝ) : ℂ) • fun ξ : E => ((‖ξ‖ ^ 2 : ℝ) : ℂ) by
        funext ξ; simp, TemperedDistribution.smulLeftCLM_smul hn, ← Complex.coe_smul,
      FourierTransform.fourier_smul, fourier_fourierInv_eq]
    rfl
  rw [← e, distr_fourier] at h1
  have h' := congrArg (fun T : 𝓢'(E, ℂ) => 𝓕⁻ T) h1
  simp only [fourierInv_fourier_eq] at h'
  exact h'

theorem low_mem (M : ℝ) (f : L2 E) : low M f ∈ (freeHamiltonian E).domain := by
  have hm : MemLp (fun ξ => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 (low M f) : L2 E) ξ) 2
      (volume : Measure E) := by
    refine (Lp.memLp (𝓕 (low M f) : L2 E)).of_le_mul (c := (2 * π) ^ 2 * M ^ 2)
      ((by fun_prop : Continuous fun ξ : E => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    have h0 : (𝓕 (low M f) : L2 E) =ᵐ[volume]
        (Metric.closedBall (0 : E) M).indicator (𝓕 f : L2 E) := by
      rw [fourier_low]; exact cut_coe (ball_meas M) (𝓕 f : L2 E)
    filter_upwards [h0] with ξ hξ
    rw [hξ]
    by_cases h : ξ ∈ Metric.closedBall (0 : E) M
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) 2)
        (by positivity)
    · simp [h]
  refine ⟨𝓕⁻ (hm.toLp _), isKin_iff.mpr ?_⟩
  rw [fourier_fourierInv_eq]
  exact hm.coeFn_toLp

theorem low_tendsto (f : L2 E) : Tendsto (fun n : ℕ => low n f) atTop (𝓝 f) := by
  have h1 : Tendsto (fun n : ℕ => cut (ball_meas (E := E) n) (𝓕 f : L2 E)) atTop (𝓝 (𝓕 f : L2 E)) := by
    refine tendsto_L2 (fun n => cut_coe (ball_meas (E := E) n) (𝓕 f : L2 E))
      (G := fun ξ => ‖(𝓕 f : L2 E) ξ‖) (integrable_norm_sq _) ?_ ?_
    · refine Eventually.of_forall fun n => Eventually.of_forall fun ξ => ?_
      by_cases h : ξ ∈ Metric.closedBall (0 : E) n <;> simp [h]
    · refine Eventually.of_forall fun ξ => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖ξ‖⌉₊] with n hn
      rw [indicator_of_mem]
      simpa using (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have h2 := ((Lp.fourierTransformₗᵢ E ℂ).symm.continuous.tendsto _).comp h1
  have h3 : (Lp.fourierTransformₗᵢ E ℂ).symm (𝓕 f : L2 E) = f :=
    (Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply f
  rw [h3] at h2
  exact h2

theorem kin_domain (u : (freeHamiltonian E).domain) :
    kin (u : L2 E) = ENNReal.ofReal (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re := by
  have h1 := isKin_iff.mp (distr_freeHamiltonian u : IsKin (u : L2 E) _)
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) (𝓕 (u : L2 E) : L2 E) (𝓕 (freeHamiltonian E u) : L2 E)
  have h2 : (∫ ξ, ⟪(𝓕 (u : L2 E) : L2 E) ξ, (𝓕 (freeHamiltonian E u) : L2 E) ξ⟫_ℂ).re =
      ∫ ξ, (⟪(𝓕 (u : L2 E) : L2 E) ξ, (𝓕 (freeHamiltonian E u) : L2 E) ξ⟫_ℂ).re :=
    (integral_re hi).symm
  have h3 : ∀ᵐ ξ, (⟪(𝓕 (u : L2 E) : L2 E) ξ, (𝓕 (freeHamiltonian E u) : L2 E) ξ⟫_ℂ).re =
      (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (u : L2 E) : L2 E) ξ‖ ^ 2 := by
    filter_upwards [h1] with ξ hξ
    rw [hξ, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  have hi' : Integrable fun ξ =>
      (⟪(𝓕 (u : L2 E) : L2 E) ξ, (𝓕 (freeHamiltonian E u) : L2 E) ξ⟫_ℂ).re := hi.re
  rw [h2, ofReal_integral_eq_lintegral_ofReal hi' (by
    filter_upwards [h3] with ξ hξ
    change (0 : ℝ) ≤ (⟪(𝓕 (u : L2 E) : L2 E) ξ, (𝓕 (freeHamiltonian E u) : L2 E) ξ⟫_ℂ).re
    rw [hξ]; positivity), kin, wint]
  refine lintegral_congr_ae ?_
  filter_upwards [h3] with ξ hξ
  rw [hξ, ENNReal.ofReal_mul (by positivity), ofReal_norm_sq, kinW]

/-- Coulomb potentials on the form domain, by approximation from `hardy_domain`. -/
theorem IsCoulombSum.wint_le {I : Type*} [Fintype I] {W : E → ℝ} {κ : I → ℝ} {v : I → Fin 3 → E}
    {a : I → Fin 3 → ℝ} (h : IsCoulombSum W κ v a) (hW : Measurable W) (f : L2 E) :
    wint (fun x => ‖W x‖ₑ ^ 2) f ≤ ENNReal.ofReal (4 * (∑ i, |κ i|) ^ 2) * kin f := by
  refine (wint_closed (hW.eNorm.pow_const 2) _).mem_of_tendsto (low_tendsto f)
    (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (mul_le_mul_right (kin_low_le n f) _)
  let u : (freeHamiltonian E).domain := ⟨low n f, low_mem n f⟩
  change wint (fun x => ‖W x‖ₑ ^ 2) (u : L2 E) ≤ _ * kin (u : L2 E)
  rw [kin_domain, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h.norm_mulOp_sq_le u))
  rw [ofReal_norm_sq', ← wint_one]
  refine lintegral_congr_ae ?_
  filter_upwards [mulOp_coe (hW := fun u => (h.memLp_and_bound u).1) u] with x hx
  rw [hx, eNorm_mul, mul_pow, one_mul]
  congr 2
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem ae_translate {P : E → Prop} (h : ∀ᵐ x, P x) (a : E) : ∀ᵐ x, P (x + a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h

end General

variable {N M q : ℕ}

/-! ## Algebra of form-bounded potentials -/

theorem FormBdd.const (c : ℝ) : FormBdd (N := N) fun _ => c := by
  refine ⟨measurable_const, ‖c‖₊ ^ 2, fun f => ?_⟩
  have h := wint_const_mul (measurable_const (a := (1 : ℝ≥0∞))) (‖c‖ₑ ^ 2) f
  rw [wint_one] at h
  simp only [mul_one] at h
  rw [h, ENNReal.coe_pow]
  exact mul_le_mul_right le_add_self _

theorem sq_enorm_add_le (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have e : ∀ a : ℝ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := fun a => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have h2 : ∀ r : ℝ, 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := fun r => by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [e, e, e, h2, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

theorem FormBdd.add {V W : Config N → ℝ} (hV : FormBdd V) (hW : FormBdd W) :
    FormBdd fun x => V x + W x := by
  obtain ⟨mV, C, hC⟩ := hV
  obtain ⟨mW, D, hD⟩ := hW
  refine ⟨mV.add mW, 2 * C + 2 * D, fun f => ?_⟩
  have m1 : Measurable fun x => ‖V x‖ₑ ^ 2 := mV.eNorm.pow_const 2
  have m2 : Measurable fun x => ‖W x‖ₑ ^ 2 := mW.eNorm.pow_const 2
  refine (wint_mono (fun x => sq_enorm_add_le _ _) f).trans ?_
  rw [wint_add_weight (m1.const_mul _), wint_const_mul m1, wint_const_mul m2]
  refine (add_le_add (mul_le_mul_right (hC f) _) (mul_le_mul_right (hD f) _)).trans_eq ?_
  push_cast; ring

theorem FormBdd.neg {V : Config N → ℝ} (hV : FormBdd V) : FormBdd fun x => -V x := by
  obtain ⟨mV, C, hC⟩ := hV
  exact ⟨mV.neg, C, fun f => by simpa only [eNorm_neg] using hC f⟩

theorem FormBdd.sub {V W : Config N → ℝ} (hV : FormBdd V) (hW : FormBdd W) :
    FormBdd fun x => V x - W x := by simpa only [sub_eq_add_neg] using hV.add hW.neg

theorem FormBdd.sum {ι : Type*} (s : Finset ι) {V : ι → Config N → ℝ} (hV : ∀ i, FormBdd (V i)) :
    FormBdd fun x => ∑ i ∈ s, V i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FormBdd.const (N := N) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hV i).add ih

theorem FormBdd.of_bounded {V : Config N → ℝ} (hm : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C) :
    FormBdd V := by
  obtain ⟨-, D, hD⟩ := FormBdd.const (N := N) C
  refine ⟨hm, D, fun f => (wint_mono (fun x => ?_) f).trans (hD f)⟩
  refine pow_le_pow_left₀ zero_le ?_ 2
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hC x).trans (le_abs_self C))

/-- Bounded measurable potentials are admissible. -/
theorem isPotential_of_bounded {v : R3 → ℝ} (hm : Measurable v) {C : ℝ} (hC : ∀ y, |v y| ≤ C) :
    IsPotential N v := ⟨hm, fun i => .of_bounded (hm.comp (pos_meas i)) fun x => hC _⟩

theorem IsPotential.add {v w : R3 → ℝ} (hv : IsPotential N v) (hw : IsPotential N w) :
    IsPotential N fun y => v y + w y := ⟨hv.1.add hw.1, fun i => (hv.2 i).add (hw.2 i)⟩

/-! ## Coulomb potentials -/

/-- The potential of nuclei with charges `Z` at `R`. -/
noncomputable def nuclear (Z : Fin M → ℝ) (R : Fin M → R3) (y : R3) : ℝ := -∑ k, Z k / ‖y - R k‖

theorem nuclear_meas (Z : Fin M → ℝ) (R : Fin M → R3) : Measurable (nuclear Z R) :=
  (Finset.measurable_sum _ fun k _ =>
    ((measurable_id.sub measurable_const).norm.const_div (Z k))).neg

theorem nuclear_isPotential (Z : Fin M → ℝ) (R : Fin M → R3) : IsPotential N (nuclear Z R) := by
  refine ⟨nuclear_meas Z R, fun i => ?_⟩
  have h : IsCoulombSum (fun x : Config N => nuclear Z R (pos x i)) (fun k => -Z k)
      (fun _ c => EuclideanSpace.single (i, c) 1) (fun k c => R k c) := by
    refine ⟨fun k => (coulomb_isCoulombSum (N := N) Z R 0).orth (Sum.inl (i, k)), fun x => ?_⟩
    rw [nuclear, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : √(rho (fun c => EuclideanSpace.single (i, c) (1 : ℝ)) (fun c => R k c) x) =
        ‖pos x i - R k‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [coord, pos, EuclideanSpace.inner_single_left]
    rw [this]; ring
  have hm : Measurable fun x : Config N => nuclear Z R (pos x i) := (nuclear_meas Z R).comp (pos_meas i)
  exact ⟨hm, _, fun f => (h.wint_le hm f).trans (mul_le_mul_right le_self_add _)⟩

theorem repulsion_formBdd (g : ℝ) : FormBdd (repulsion (N := N) g) := by
  have e : coulomb (N := N) (M := 0) (fun _ => 0) (fun _ => 0) g = repulsion g := by
    funext x; simp [coulomb, repulsion]
  have h := coulomb_isCoulombSum (N := N) (M := 0) (fun _ => 0) (fun _ => 0) g
  rw [e] at h
  exact ⟨repulsion_meas g, _, fun f =>
    (h.wint_le (repulsion_meas g) f).trans (mul_le_mul_right le_self_add _)⟩

/-! ## Potential energies as inner products -/

/-- `∫ V |f|²`. -/
noncomputable def vint (V : Config N → ℝ) (f : L2 (Config N)) : ℝ := ∫ x, V x * ‖f x‖ ^ 2

theorem FormBdd.exists_mul {V : Config N → ℝ} (hV : FormBdd V) : ∃ C : ℝ≥0, ∀ f, kin f ≠ ⊤ →
    ∃ g : L2 (Config N), g =ᵐ[volume] (fun x => (V x : ℂ) * f x) ∧
      ‖g‖ₑ ^ 2 ≤ C * (kin f + ‖f‖ₑ ^ 2) := by
  obtain ⟨mV, C, hC⟩ := hV
  refine ⟨C, fun f hf => ?_⟩
  have hm : AEStronglyMeasurable (fun x => (V x : ℂ) * f x) volume :=
    (Complex.measurable_ofReal.comp mV).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have e : ∀ x, ‖(V x : ℂ) * f x‖ₑ ^ 2 = ‖V x‖ₑ ^ 2 * ‖f x‖ₑ ^ 2 := fun x => by
    rw [eNorm_mul, mul_pow]
    congr 2
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hL : MemLp (fun x => (V x : ℂ) * f x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ⟨hm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    simp only [ofReal_norm_sq, e]
    exact (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf, by simp⟩))
  refine ⟨hL.toLp _, hL.coeFn_toLp, ?_⟩
  rw [← wint_one]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hC f)
  filter_upwards [hL.coeFn_toLp] with x hx
  rw [hx, e, one_mul]

theorem vint_inner {V : Config N → ℝ} {f g : L2 (Config N)}
    (hg : g =ᵐ[volume] fun x => (V x : ℂ) * f x) :
    Integrable (fun x => V x * ‖f x‖ ^ 2) ∧ vint V f = (⟪f, g⟫_ℂ).re := by
  have hi := L2.integrable_inner (𝕜 := ℂ) f g
  have e : (fun x => (⟪f x, g x⟫_ℂ).re) =ᵐ[volume] fun x => V x * ‖f x‖ ^ 2 := by
    filter_upwards [hg] with x hx
    rw [hx, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  refine ⟨hi.re.congr e, ?_⟩
  rw [vint, L2.inner_def, ← integral_congr_ae e]
  exact integral_re hi

theorem FormBdd.integrable {V : Config N → ℝ} (hV : FormBdd V) {f : L2 (Config N)}
    (hf : kin f ≠ ⊤) : Integrable fun x => V x * ‖f x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hV.exists_mul
  obtain ⟨g, hg, -⟩ := hC f hf
  exact (vint_inner hg).1

theorem vint_sub {V W : Config N → ℝ} (hV : FormBdd V) (hW : FormBdd W) {f : L2 (Config N)}
    (hf : kin f ≠ ⊤) : vint (fun x => V x - W x) f = vint V f - vint W f := by
  simp only [vint, sub_mul]
  exact integral_sub (hV.integrable hf) (hW.integrable hf)

/-- Polarisation. -/
theorem vint_polar {V : Config N → ℝ} (hV : FormBdd V) {f h g : L2 (Config N)} (hf : kin f ≠ ⊤)
    (hh : kin h ≠ ⊤) (hg : g =ᵐ[volume] fun x => (V x : ℂ) * f x) :
    vint V (f + h) - vint V (f - h) = 4 * (⟪h, g⟫_ℂ).re := by
  have k1 : kin (f + h) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) (kin_add_le f h)
  have k2 : kin (f - h) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hf, ENNReal.mul_ne_top (by simp) hh⟩)
    (le_trans (le_add_self (b := kin (f + h))) (kin_parallelogram f h).le)
  rw [vint, vint, ← integral_sub (hV.integrable k1) (hV.integrable k2), L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) h g
  rw [show (∫ x, ⟪h x, g x⟫_ℂ).re = ∫ x, (⟪h x, g x⟫_ℂ).re from (integral_re hi).symm,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hg, Lp.coeFn_add f h, Lp.coeFn_sub f h] with x h1 h2 h3
  rw [h1, h2, h3, Pi.add_apply, Pi.sub_apply, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Continuity of the potential energy along the frequency cut-off. -/
theorem vint_low_tendsto {V : Config N → ℝ} (hV : FormBdd V) {f : L2 (Config N)} (hf : kin f ≠ ⊤) :
    Tendsto (fun n : ℕ => vint V (low n f)) atTop (𝓝 (vint V f)) := by
  obtain ⟨C, hC⟩ := hV.exists_mul
  set B : ℝ := √(C * (kin f + ‖f‖ₑ ^ 2) : ℝ≥0∞).toReal with hB
  have hfin : (C * (kin f + ‖f‖ₑ ^ 2) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hf, by simp⟩)
  have hb : ∀ g : L2 (Config N), ‖g‖ₑ ^ 2 ≤ C * (kin f + ‖f‖ₑ ^ 2) → ‖g‖ ≤ B := fun g hg =>
    norm_le_of_enorm_sq (Real.sqrt_nonneg _) (by
      rw [hB, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]; exact hg)
  obtain ⟨G, hG, hG'⟩ := hC f hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => ‖low n f - f‖ * (2 * B)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (low_tendsto f)).mul_const (2 * B)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  obtain ⟨H, hH, hH'⟩ := hC (low n f) (kin_low_lt_top n f).ne
  have hHb : ‖H‖ ≤ B := by
    refine hb H (hH'.trans (mul_le_mul_right (add_le_add (kin_low_le n f) ?_) _))
    rw [← ofReal_norm_sq', ← ofReal_norm_sq']
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_low_le n f) 2)
  have hsymm : ⟪f, H⟫_ℂ = ⟪G, low n f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG, hH] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  rw [(vint_inner hH).2, (vint_inner hG).2, ← inner_conj_symm (𝕜 := ℂ) f G, Complex.conj_re]
  have e : (⟪low n f, H⟫_ℂ).re - (⟪G, f⟫_ℂ).re =
      (⟪low n f - f, H⟫_ℂ).re + (⟪G, low n f - f⟫_ℂ).re := by
    rw [inner_sub_left, inner_sub_right, Complex.sub_re, Complex.sub_re, hsymm]; ring
  rw [e, Real.norm_eq_abs]
  have i1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (low n f - f) H)
  have i2 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) G (low n f - f))
  have i3 := mul_le_mul_of_nonneg_left hHb (norm_nonneg (low n f - f))
  have i4 := mul_le_mul_of_nonneg_right (hb G hG') (norm_nonneg (low n f - f))
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## Quadratic forms on wave functions -/

/-- `⟪ψ, (-Δ + W) ψ⟫`. -/
noncomputable def qform (W : Config N → ℝ) (ψ : Wave N q) : ℝ :=
  ∑ s, ((kin (ψ s)).toReal + vint W (ψ s))

/-- The total potential. -/
noncomputable def fullPot (g : ℝ) (v : R3 → ℝ) (x : Config N) : ℝ :=
  repulsion g x + ∑ i, v (pos x i)

theorem fullPot_formBdd (g : ℝ) {v : R3 → ℝ} (hv : IsPotential N v) :
    FormBdd (fullPot (N := N) g v) := (repulsion_formBdd g).add (FormBdd.sum _ hv.2)

theorem repulsion_nonneg {g : ℝ} (hg : 0 ≤ g) (x : Config N) : 0 ≤ repulsion g x :=
  mul_nonneg hg (Finset.sum_nonneg fun _ _ => by positivity)

theorem wint_repulsion {g : ℝ} (hg : 0 ≤ g) {f : L2 (Config N)} (hf : kin f ≠ ⊤) :
    wint (fun x => ENNReal.ofReal (repulsion g x)) f = ENNReal.ofReal (vint (repulsion g) f) := by
  rw [vint, ofReal_integral_eq_lintegral_ofReal ((repulsion_formBdd g).integrable hf)
    (Eventually.of_forall fun x => mul_nonneg (repulsion_nonneg hg x) (by positivity)), wint]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (repulsion_nonneg hg x), ofReal_norm_sq]

theorem internal_ne_top {g : ℝ} (hg : 0 ≤ g) {ψ : Wave N q} :
    internal g ψ ≠ ⊤ ↔ ∀ s, kin (ψ s) ≠ ⊤ := by
  refine ⟨fun h s => ne_top_of_le_ne_top h (kin_le_internal g ψ s), fun h => ?_⟩
  refine ENNReal.sum_ne_top.mpr fun s _ => ENNReal.add_ne_top.mpr ⟨h s, ?_⟩
  rw [wint_repulsion hg (h s)]; exact ENNReal.ofReal_ne_top

theorem integral_dens {v : R3 → ℝ} (hv : IsPotential N v) {ψ : Wave N q} (hk : ∀ s, kin (ψ s) ≠ ⊤) :
    ∫ y, v y ∂(dens ψ) = ∑ s, ∑ i, vint (fun x => v (pos x i)) (ψ s) := by
  have hm : ∀ s, AEMeasurable (fun x => ‖ψ s x‖₊ ^ 2) (volume : Measure (Config N)) := fun s =>
    (Lp.aestronglyMeasurable (ψ s)).aemeasurable.nnnorm.pow_const 2
  have e : ∀ s, ((volume : Measure (Config N)).withDensity fun x => ‖ψ s x‖ₑ ^ 2) =
      (volume : Measure (Config N)).withDensity fun x => ((‖ψ s x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := fun s => by
    congr 1
  have e2 : ∀ s i, ∀ x, (‖ψ s x‖₊ ^ 2 : ℝ≥0) • v (pos x i) = v (pos x i) * ‖ψ s x‖ ^ 2 := fun s i x => by
    rw [NNReal.smul_def, smul_eq_mul, mul_comm]; push_cast; rfl
  have h1 : ∀ s i, Integrable v
      (((volume : Measure (Config N)).withDensity fun x => ‖ψ s x‖ₑ ^ 2).map fun x => pos x i) := by
    intro s i
    rw [integrable_map_measure hv.1.aestronglyMeasurable (pos_meas i).aemeasurable, e,
      integrable_withDensity_iff_integrable_smul₀ (hm s)]
    simp only [Function.comp_apply, e2]
    exact (hv.2 i).integrable (hk s)
  rw [dens, integral_finsetSum_measure fun s _ => integrable_finsetSum_measure.mpr fun i _ => h1 s i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum_measure fun i _ => h1 s i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (pos_meas i).aemeasurable hv.1.aestronglyMeasurable, e,
    integral_withDensity_eq_integral_smul₀ (hm s)]
  simp only [e2, vint]

theorem totalEnergy_eq {g : ℝ} (hg : 0 ≤ g) {v : R3 → ℝ} (hv : IsPotential N v) {ψ : Wave N q}
    (hk : ∀ s, kin (ψ s) ≠ ⊤) : totalEnergy g v ψ = qform (fullPot g v) ψ := by
  rw [totalEnergy, integral_dens hv hk, internal, qform, ENNReal.toReal_sum fun s _ =>
    ENNReal.add_ne_top.mpr ⟨hk s, by rw [wint_repulsion hg (hk s)]; exact ENNReal.ofReal_ne_top⟩,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : 0 ≤ vint (repulsion g) (ψ s) :=
    integral_nonneg fun x => mul_nonneg (repulsion_nonneg hg x) (by positivity)
  rw [wint_repulsion hg (hk s), ENNReal.toReal_add (hk s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h0, add_assoc]
  congr 1
  simp only [vint, fullPot, add_mul, Finset.sum_mul]
  rw [integral_add ((repulsion_formBdd g).integrable (hk s))
    (integrable_finsetSum _ fun i _ => (hv.2 i).integrable (hk s)),
    integral_finsetSum _ fun i _ => (hv.2 i).integrable (hk s)]

/-! ## Exchange symmetry and the frequency cut-off -/

theorem swapL_toL2 (σ : Equiv.Perm (Fin N)) (f : 𝓢(Config N, ℂ)) : swapL σ (toL2 f) =
    toL2 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (swapIso σ).toContinuousLinearEquiv f) := by
  refine Lp.ext ?_
  have h1 := (swapIso σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (toL2_coe f)
  filter_upwards [swapL_coe σ (toL2 f), h1, toL2_coe
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (swapIso σ).toContinuousLinearEquiv f)]
    with x h1 h2 h3
  rw [h1, h3]; exact h2

theorem fourier_toL2 (φ : 𝓢(Config N, ℂ)) : (𝓕 (toL2 φ) : L2 (Config N)) = toL2 (𝓕 φ) :=
  SchwartzMap.toLp_fourier_eq φ

theorem fourier_swap_schwartz (σ : Equiv.Perm (Fin N)) (φ : 𝓢(Config N, ℂ)) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (swapIso σ).toContinuousLinearEquiv φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (swapIso σ).toContinuousLinearEquiv (𝓕 φ) := by
  ext x
  have h := Real.fourier_comp_linearIsometry (swapIso σ) (φ : Config N → ℂ) x
  have h1 : (𝓕 φ : 𝓢(Config N, ℂ)) (swapIso σ x) = 𝓕 (φ : Config N → ℂ) (swapIso σ x) := by
    rw [SchwartzMap.fourier_coe]
  rw [SchwartzMap.fourier_coe]
  exact h.trans h1.symm

theorem fourier_swapL (σ : Equiv.Perm (Fin N)) (f : L2 (Config N)) :
    (𝓕 (swapL σ f) : L2 (Config N)) = swapL σ (𝓕 f) := by
  have hd : DenseRange (toL2 (E := Config N)) :=
    SchwartzMap.denseRange_toLpCLM (E := Config N) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top
  have c1 : Continuous fun f : L2 (Config N) => (𝓕 (swapL σ f) : L2 (Config N)) :=
    fourier_continuous.comp (swapL σ).continuous
  have c2 : Continuous fun f : L2 (Config N) => swapL σ (𝓕 f : L2 (Config N)) :=
    (swapL σ).continuous.comp fourier_continuous
  refine hd.induction_on (p := fun f => (𝓕 (swapL σ f) : L2 (Config N)) = swapL σ (𝓕 f)) f
    (isClosed_eq c1 c2) fun φ => ?_
  rw [swapL_toL2, fourier_toL2, fourier_toL2, swapL_toL2, fourier_swap_schwartz]

theorem low_swapL (M : ℝ) (σ : Equiv.Perm (Fin N)) (f : L2 (Config N)) :
    low M (swapL σ f) = swapL σ (low M f) := by
  refine (Lp.fourierTransformₗᵢ (Config N) ℂ).injective ?_
  change (𝓕 (low M (swapL σ f)) : L2 (Config N)) = 𝓕 (swapL σ (low M f))
  rw [fourier_low, fourier_swapL, fourier_swapL, fourier_low]
  refine Lp.ext ?_
  have h1 := (swapIso σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (cut_coe (ball_meas M) (𝓕 f : L2 (Config N)))
  filter_upwards [cut_coe (ball_meas M) (swapL σ (𝓕 f : L2 (Config N))), swapL_coe σ (𝓕 f : L2 (Config N)),
    swapL_coe σ (cut (ball_meas M) (𝓕 f : L2 (Config N))), h1] with x h2 h3 h4 h5
  rw [h2, h4]
  refine Eq.trans ?_ h5.symm
  simp only [Function.comp_apply]
  by_cases h : x ∈ Metric.closedBall (0 : Config N) M
  · have h' : swapIso σ x ∈ Metric.closedBall (0 : Config N) M := by
      simpa [LinearIsometryEquiv.norm_map] using h
    rw [indicator_of_mem h, indicator_of_mem h', h3]
  · have h' : swapIso σ x ∉ Metric.closedBall (0 : Config N) M := by
      simpa [LinearIsometryEquiv.norm_map] using h
    rw [indicator_of_notMem h, indicator_of_notMem h']

theorem low_smul (M : ℝ) (c : ℂ) (f : L2 (Config N)) : low M (c • f) = c • low M f := by
  refine (Lp.fourierTransformₗᵢ (Config N) ℂ).injective ?_
  change (𝓕 (low M (c • f)) : L2 (Config N)) = 𝓕 (c • low M f)
  rw [fourier_low, fourier_smul', fourier_smul', fourier_low]
  refine Lp.ext ?_
  filter_upwards [cut_coe (ball_meas M) (c • (𝓕 f : L2 (Config N))), Lp.coeFn_smul c (𝓕 f : L2 (Config N)),
    Lp.coeFn_smul c (cut (ball_meas M) (𝓕 f : L2 (Config N))), cut_coe (ball_meas M) (𝓕 f : L2 (Config N))]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4]
  by_cases h : x ∈ Metric.closedBall (0 : Config N) M <;> simp [h, h2]

theorem Antisym.low {ψ : Wave N q} (h : Antisym ψ) (M : ℝ) :
    Antisym fun s => Quantum.low M (ψ s) := fun σ s => by
  simp only
  rw [← low_swapL, h σ s, low_smul]

theorem Antisym.add {ψ φ : Wave N q} (h : Antisym ψ) (h' : Antisym φ) :
    Antisym fun s => ψ s + φ s := fun σ s => by
  simp only
  rw [map_add, h σ s, h' σ s, smul_add]

theorem Antisym.smul {ψ : Wave N q} (h : Antisym ψ) (c : ℂ) : Antisym fun s => c • ψ s := fun σ s => by
  simp only
  rw [map_smul, h σ s, smul_comm]

/-! ## Normalisation -/

theorem exists_normalized {χ : Wave N q} (h : Antisym χ) (h0 : ∃ s, χ s ≠ 0) :
    ∃ c : ℂ, IsFermi (fun s => c • χ s) ∧ ‖c‖ ^ 2 * ∑ s, ‖χ s‖ ^ 2 = 1 := by
  set n := ∑ s, ‖χ s‖ ^ 2 with hn
  have hpos : 0 < n := by
    obtain ⟨s, hs⟩ := h0
    have h1 : 0 < ‖χ s‖ := norm_pos_iff.mpr hs
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun s => ‖χ s‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ s))
  have hc : ‖(((√n)⁻¹ : ℝ) : ℂ)‖ ^ 2 * n = 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  refine ⟨(((√n)⁻¹ : ℝ) : ℂ), ⟨h.smul _, ?_⟩, hc⟩
  simp only [← ofReal_norm_sq', norm_smul, mul_pow]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.mul_sum, hc, ENNReal.ofReal_one]

theorem vint_smul (V : Config N → ℝ) (c : ℂ) (f : L2 (Config N)) :
    vint V (c • f) = ‖c‖ ^ 2 * vint V f := by
  rw [vint, vint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, norm_smul]; ring

theorem kin_smul_toReal (c : ℂ) (f : L2 (Config N)) : (kin (c • f)).toReal = ‖c‖ ^ 2 * (kin f).toReal := by
  rw [kin_smul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm]

theorem qform_smul (W : Config N → ℝ) (c : ℂ) (ψ : Wave N q) :
    qform W (fun s => c • ψ s) = ‖c‖ ^ 2 * qform W ψ := by
  simp only [qform, kin_smul_toReal, vint_smul, Finset.mul_sum, mul_add]

/-- A lower bound for normalised states holds for all antisymmetric functions. -/
theorem scale_le {m : ℝ} {W : Config N → ℝ} (P : L2 (Config N) → Prop) (hP : ∀ (c : ℂ) f, P f → P (c • f))
    (h : ∀ ψ : Wave N q, IsFermi ψ → (∀ s, P (ψ s)) → m ≤ qform W ψ) {χ : Wave N q} (hχ : Antisym χ)
    (hPχ : ∀ s, P (χ s)) : m * ∑ s, ‖χ s‖ ^ 2 ≤ qform W χ := by
  by_cases h0 : ∃ s, χ s ≠ 0
  · obtain ⟨c, hc, hn⟩ := exists_normalized hχ h0
    have h1 := h _ hc fun s => hP c _ (hPχ s)
    rw [qform_smul] at h1
    have h2 : 0 ≤ ∑ s, ‖χ s‖ ^ 2 := by positivity
    calc _ ≤ (‖c‖ ^ 2 * qform W χ) * ∑ s, ‖χ s‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h2
      _ = (‖c‖ ^ 2 * ∑ s, ‖χ s‖ ^ 2) * qform W χ := by ring
      _ = _ := by rw [hn, one_mul]
  · push Not at h0
    have h1 := qform_smul W 0 χ
    simp only [zero_smul, norm_zero] at h1
    have h2 : χ = fun _ => 0 := funext h0
    have h3 : qform W χ = 0 := by rw [h2, h1]; ring
    rw [h3]; simp [h0]

/-! ## The molecular Hamiltonian -/

theorem schrodinger_energy {W : Config N → ℝ}
    (hW : ∀ u : (freeHamiltonian (Config N)).domain,
      MemLp (fun x => (W x : ℂ) * (u : L2 (Config N)) x) 2 volume)
    (u : (freeHamiltonian (Config N)).domain) :
    (⟪(u : L2 (Config N)), freeHamiltonian (Config N) u + mulOp W hW u⟫_ℂ).re =
      (kin (u : L2 (Config N))).toReal + vint W (u : L2 (Config N)) := by
  rw [inner_add_right, Complex.add_re, (vint_inner (mulOp_coe u)).2, kin_domain,
    ENNReal.toReal_ofReal (freeHamiltonian_nonneg u)]

theorem operator_energy (Z : Fin M → ℝ) (R : Fin M → R3) (g : ℝ)
    (u : (molecularHamiltonian N Z R g).domain) :
    (⟪(u : L2 (Config N)), molecularHamiltonian N Z R g u⟫_ℂ).re =
      (kin (u : L2 (Config N))).toReal + vint (fullPot g (nuclear Z R)) (u : L2 (Config N)) := by
  have e : fullPot (N := N) g (nuclear Z R) = coulomb Z R g := by
    funext x; simp only [fullPot, nuclear, repulsion, coulomb, Finset.sum_neg_distrib]; ring
  rw [e]
  exact schrodinger_energy (fun u => ((coulomb_isCoulombSum Z R g).memLp_and_bound u).1) u

/-- **The ground state energy is that of the self-adjoint molecular Hamiltonian** on antisymmetric
wave functions. -/
theorem fermiEnergy_eq_operator (Z : Fin M → ℝ) (R : Fin M → R3) {g : ℝ} (hg : 0 ≤ g) :
    fermiEnergy N q g (nuclear Z R) =
      ⨅ ψ : {ψ : (Fin N → Fin q) → (molecularHamiltonian N Z R g).domain //
        IsFermi fun s => (ψ s : L2 (Config N))},
        ∑ s, (⟪(ψ.1 s : L2 (Config N)), molecularHamiltonian N Z R g (ψ.1 s)⟫_ℂ).re := by
  set H := molecularHamiltonian N Z R g with hH
  have hv := nuclear_isPotential (N := N) Z R
  have hW := fullPot_formBdd (N := N) g hv
  have hkd : ∀ u : H.domain, kin (u : L2 (Config N)) ≠ ⊤ := fun u => by
    rw [kin_domain (u : (freeHamiltonian (Config N)).domain)]; exact ENNReal.ofReal_ne_top
  have hE : ∀ ψ : (Fin N → Fin q) → H.domain,
      ∑ s, (⟪(ψ s : L2 (Config N)), H (ψ s)⟫_ℂ).re =
        qform (fullPot g (nuclear Z R)) fun s => (ψ s : L2 (Config N)) := fun ψ =>
    Finset.sum_congr rfl fun s _ => operator_energy Z R g (ψ s)
  have hlow : ∀ ψ : (Fin N → Fin q) → H.domain, IsFermi (fun s => (ψ s : L2 (Config N))) →
      fermiEnergy N q g (nuclear Z R) ≤ ∑ s, (⟪(ψ s : L2 (Config N)), H (ψ s)⟫_ℂ).re := fun ψ hψ => by
    rw [hE, ← totalEnergy_eq hg hv fun s => hkd (ψ s)]
    exact fermiEnergy_le hv hψ ((internal_ne_top hg).mpr fun s => hkd (ψ s))
  have hup : ∀ ψ : Wave N q, IsFermi ψ → (∀ s, kin (ψ s) ≠ ⊤) →
      (⨅ ψ : {ψ : (Fin N → Fin q) → H.domain // IsFermi fun s => (ψ s : L2 (Config N))},
        ∑ s, (⟪(ψ.1 s : L2 (Config N)), H (ψ.1 s)⟫_ℂ).re) ≤ qform (fullPot g (nuclear Z R)) ψ := by
    intro ψ hψ hk
    set m := ⨅ ψ : {ψ : (Fin N → Fin q) → H.domain // IsFermi fun s => (ψ s : L2 (Config N))},
        ∑ s, (⟪(ψ.1 s : L2 (Config N)), H (ψ.1 s)⟫_ℂ).re with hm
    have h1 : ∀ φ : Wave N q, IsFermi φ → (∀ s, φ s ∈ H.domain) →
        m ≤ qform (fullPot g (nuclear Z R)) φ := fun φ hφ hd => by
      rw [← hE fun s => ⟨φ s, hd s⟩]
      exact ciInf_le (f := fun ψ : {ψ : (Fin N → Fin q) → H.domain //
          IsFermi fun s => (ψ s : L2 (Config N))} => ∑ s, (⟪(ψ.1 s : L2 (Config N)), H (ψ.1 s)⟫_ℂ).re)
        ⟨fermiEnergy N q g (nuclear Z R), by rintro _ ⟨ψ, rfl⟩; exact hlow ψ.1 ψ.2⟩
        ⟨fun s => ⟨φ s, hd s⟩, hφ⟩
    have h2 : ∀ n : ℕ, m * ∑ s, ‖low n (ψ s)‖ ^ 2 ≤
        ∑ s, ((kin (ψ s)).toReal + vint (fullPot g (nuclear Z R)) (low n (ψ s))) := fun n => by
      refine (scale_le (· ∈ H.domain) (fun c f hf => H.domain.smul_mem c hf) h1
        (hψ.antisym.low n) fun s => low_mem n (ψ s)).trans ?_
      exact Finset.sum_le_sum fun s _ => add_le_add
        (ENNReal.toReal_mono (hk s) (kin_low_le n (ψ s))) le_rfl
    have hn : ∑ s, ‖ψ s‖ ^ 2 = 1 := by
      have := hψ.norm
      simp only [← ofReal_norm_sq'] at this
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_eq_one] at this
      exact this
    have l1 : Tendsto (fun n : ℕ => m * ∑ s, ‖low n (ψ s)‖ ^ 2) atTop (𝓝 (m * ∑ s, ‖ψ s‖ ^ 2)) :=
      (tendsto_finsetSum _ fun s _ => (low_tendsto (ψ s)).norm.pow 2).const_mul m
    have l2 : Tendsto (fun n : ℕ => ∑ s, ((kin (ψ s)).toReal +
        vint (fullPot g (nuclear Z R)) (low n (ψ s)))) atTop
        (𝓝 (∑ s, ((kin (ψ s)).toReal + vint (fullPot g (nuclear Z R)) (ψ s)))) :=
      tendsto_finsetSum _ fun s _ => (vint_low_tendsto hW (hk s)).const_add _
    have := le_of_tendsto_of_tendsto' l1 l2 h2
    rwa [hn, mul_one] at this
  rcases isEmpty_or_nonempty {ψ : (Fin N → Fin q) → H.domain //
      IsFermi fun s => (ψ s : L2 (Config N))} with he | hne
  · have : IsEmpty {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤} := ⟨fun ⟨ψ, hψ, hi⟩ => by
      have hz : ∀ n : ℕ, ∀ s, low n (ψ s) = 0 := by
        intro n
        by_contra hcon
        push Not at hcon
        obtain ⟨c, hc, -⟩ := exists_normalized (hψ.antisym.low n) hcon
        exact he.false ⟨fun s => ⟨c • low n (ψ s), H.domain.smul_mem c (low_mem n (ψ s))⟩, hc⟩
      have hz' : ∀ s, ψ s = 0 := fun s =>
        tendsto_nhds_unique (low_tendsto (ψ s)) (by simp only [hz]; exact tendsto_const_nhds)
      have := hψ.norm
      simp [hz'] at this⟩
    rw [fermiEnergy, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]
  · have : Nonempty {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤} := by
      obtain ⟨ψ, hψ⟩ := hne
      have hi : internal g (fun s => (ψ s : L2 (Config N))) ≠ ⊤ :=
        (internal_ne_top hg).mpr fun s => hkd (ψ s)
      exact ⟨⟨_, hψ, hi⟩⟩
    refine le_antisymm (le_ciInf fun ψ => hlow ψ.1 ψ.2) (le_ciInf fun ψ => ?_)
    have hk := (internal_ne_top hg).mp ψ.2.2
    rw [totalEnergy_eq hg hv hk]
    exact hup ψ.1 ψ.2.1 hk

/-- **Exact density functional theory for atoms and molecules.** One functional `levyLieb N q g`, the
same for all nuclei, gives the ground state energy of every molecular Hamiltonian. -/
theorem levy_lieb_molecule (Z : Fin M → ℝ) (R : Fin M → R3) {g : ℝ} (hg : 0 ≤ g) :
    (⨅ ψ : {ψ : (Fin N → Fin q) → (molecularHamiltonian N Z R g).domain //
        IsFermi fun s => (ψ s : L2 (Config N))},
        ∑ s, (⟪(ψ.1 s : L2 (Config N)), molecularHamiltonian N Z R g (ψ.1 s)⟫_ℂ).re) =
      ⨅ ρ : {ρ : Measure R3 // levyLieb N q g ρ ≠ ⊤},
        ((levyLieb N q g ρ.1).toReal + ∫ y, nuclear Z R y ∂ρ.1) := by
  rw [← fermiEnergy_eq_operator Z R hg, groundEnergy_eq_iInf_density (nuclear_isPotential Z R) g]

/-! ## Hohenberg–Kohn -/

/-- `ψ` is a ground state for the external potential `v`. -/
structure IsGround (g : ℝ) (v : R3 → ℝ) (ψ : Wave N q) : Prop where
  fermi : IsFermi ψ
  finite : internal g ψ ≠ ⊤
  energy : totalEnergy g v ψ = fermiEnergy N q g v

/-- Ground states with the same density are ground states for both potentials. -/
theorem IsGround.of_dens_eq {g : ℝ} {v w : R3 → ℝ} (hv : IsPotential N v) (hw : IsPotential N w)
    {ψ φ : Wave N q} (h : IsGround g v ψ) (h' : IsGround g w φ) (hd : dens ψ = dens φ) :
    IsGround g w ψ := by
  refine ⟨h.fermi, h.finite, le_antisymm ?_ (fermiEnergy_le hw h.fermi h.finite)⟩
  have h1 := fermiEnergy_le hv h'.fermi h'.finite
  rw [← h.energy, totalEnergy, totalEnergy, hd] at h1
  rw [← h'.energy, totalEnergy, totalEnergy, hd]
  linarith

theorem qform_diff {V W : Config N → ℝ} (hV : FormBdd V) (hW : FormBdd W) {ψ : Wave N q}
    (hk : ∀ s, kin (ψ s) ≠ ⊤) : qform V ψ - qform W ψ = ∑ s, vint (fun x => V x - W x) (ψ s) := by
  rw [qform, qform, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [vint_sub hV hW (hk s)]; ring

theorem vint_parallelogram {V : Config N → ℝ} (hV : FormBdd V) {f h : L2 (Config N)}
    (hf : kin f ≠ ⊤) (hh : kin h ≠ ⊤) (k1 : kin (f + h) ≠ ⊤) (k2 : kin (f - h) ≠ ⊤) :
    vint V (f + h) + vint V (f - h) = 2 * vint V f + 2 * vint V h := by
  simp only [vint]
  rw [← integral_add (hV.integrable k1) (hV.integrable k2), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hV.integrable hf).const_mul 2) ((hV.integrable hh).const_mul 2)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f h, Lp.coeFn_sub f h] with x h2 h3
  rw [h2, h3, Pi.add_apply, Pi.sub_apply]
  have := parallelogram_law_with_norm ℝ (f x) (h x)
  linear_combination V x * this

theorem qform_parallelogram {V : Config N → ℝ} (hV : FormBdd V) {ψ φ : Wave N q}
    (hψ : ∀ s, kin (ψ s) ≠ ⊤) (hφ : ∀ s, kin (φ s) ≠ ⊤) (k1 : ∀ s, kin (ψ s + φ s) ≠ ⊤)
    (k2 : ∀ s, kin (ψ s - φ s) ≠ ⊤) :
    qform V (fun s => ψ s + φ s) + qform V (fun s => ψ s - φ s) = 2 * qform V ψ + 2 * qform V φ := by
  simp only [qform]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := vint_parallelogram hV (hψ s) (hφ s) (k1 s) (k2 s)
  have h2 := congrArg ENNReal.toReal (kin_parallelogram (ψ s) (φ s))
  rw [ENNReal.toReal_add (k1 s) (k2 s), ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (hψ s))
    (ENNReal.mul_ne_top (by simp) (hφ s)), ENNReal.toReal_mul, ENNReal.toReal_mul] at h2
  simp only [ENNReal.toReal_ofNat] at h2
  linarith

/-- A common null vector of two non-negative forms `-Δ + V`, `-Δ + W` lies in the kernel of `V - W`. -/
theorem mul_eq_zero_of_common {V W : Config N → ℝ} (hV : FormBdd V) (hW : FormBdd W)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) x, V (swapIso σ x) - W (swapIso σ x) = V x - W x)
    (pV : ∀ χ : Wave N q, Antisym χ → (∀ s, kin (χ s) ≠ ⊤) → 0 ≤ qform V χ)
    (pW : ∀ χ : Wave N q, Antisym χ → (∀ s, kin (χ s) ≠ ⊤) → 0 ≤ qform W χ)
    {ψ : Wave N q} (ha : Antisym ψ) (hk : ∀ s, kin (ψ s) ≠ ⊤) (zV : qform V ψ = 0)
    (zW : qform W ψ = 0) (s : Fin N → Fin q) : ∀ᵐ x, ((V x - W x : ℝ) : ℂ) * ψ s x = 0 := by
  have hU := hV.sub hW
  obtain ⟨C, hC⟩ := hU.exists_mul
  choose G hG hG' using fun s => hC (ψ s) (hk s)
  have hGa : Antisym G := by
    intro σ s
    refine Lp.ext ?_
    have q1 := (swapIso σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (hG (s ∘ σ.symm))
    have q2 : swapL σ (ψ (s ∘ σ.symm)) =ᵐ[volume] ((Equiv.Perm.sign σ : ℤ) : ℂ) • ⇑(ψ s) := by
      rw [ha σ s]; exact Lp.coeFn_smul _ _
    filter_upwards [swapL_coe σ (G (s ∘ σ.symm)), q1, q2, swapL_coe σ (ψ (s ∘ σ.symm)), hG s,
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (G s)] with x h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h6, Pi.smul_apply, h5, hsym, ← h4, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have key : ∀ n : ℕ, ∑ s, (⟪low n (G s), G s⟫_ℂ).re = 0 := by
    intro n
    set a := ∑ s, (⟪low n (G s), G s⟫_ℂ).re with hadef
    set φ : Wave N q := fun s => low n (G s) with hφ
    have hφk : ∀ s, kin (φ s) ≠ ⊤ := fun s => (kin_low_lt_top n (G s)).ne
    have hφa : Antisym φ := hGa.low n
    set c := qform V φ + qform W φ with hc
    have hqV := pV φ hφa hφk
    have hqW := pW φ hφa hφk
    have hbound : ∀ t : ℝ, 0 < t → |a| ≤ t * c := by
      intro t ht
      let η : Wave N q := fun s => (t : ℂ) • φ s
      have hηk : ∀ s, kin (η s) ≠ ⊤ := fun s => by
        simp only [η, kin_smul]; exact ENNReal.mul_ne_top (by simp) (hφk s)
      have hηa : Antisym η := hφa.smul _
      have k1 : ∀ s, kin (ψ s + η s) ≠ ⊤ := fun s => ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (hk s), ENNReal.mul_ne_top (by simp) (hηk s)⟩)
        (kin_add_le _ _)
      have k2 : ∀ s, kin (ψ s - η s) ≠ ⊤ := fun s => ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (hk s), ENNReal.mul_ne_top (by simp) (hηk s)⟩)
        (le_trans (le_add_self (b := kin (ψ s + η s))) (kin_parallelogram (ψ s) (η s)).le)
      have a1 : Antisym fun s => ψ s + η s := ha.add hηa
      have a2 : Antisym fun s => ψ s - η s := by
        have := ha.add (hηa.smul (-1))
        simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using this
      have e1 := qform_parallelogram hV hk hηk k1 k2
      have e2 := qform_parallelogram hW hk hηk k1 k2
      have e3 : qform V η = t ^ 2 * qform V φ := by
        simp only [η]; rw [qform_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have e4 : qform W η = t ^ 2 * qform W φ := by
        simp only [η]; rw [qform_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have p1 := pV _ a1 k1
      have p2 := pV _ a2 k2
      have p3 := pW _ a1 k1
      have p4 := pW _ a2 k2
      have d1 := qform_diff hV hW k1
      have d2 := qform_diff hV hW k2
      have d3 : ∑ s, vint (fun x => V x - W x) (ψ s + η s) -
          ∑ s, vint (fun x => V x - W x) (ψ s - η s) = 4 * (t * a) := by
        rw [← Finset.sum_sub_distrib, hadef, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [vint_polar hU (hk s) (hηk s) (hG s)]
        simp only [η, φ]
        rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
      rw [zV, e3] at e1
      rw [zW, e4] at e2
      have b : |4 * (t * a)| ≤ 2 * t ^ 2 * c := by
        rw [abs_le, hc]; constructor <;> nlinarith
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at b
      have b2 : t * |a| ≤ t * (t * c) := by
        nlinarith [mul_nonneg (sq_nonneg t) (add_nonneg hqV hqW)]
      exact le_of_mul_le_mul_left b2 ht
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * c) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.mul_const c
    exact abs_nonpos_iff.mp (ge_of_tendsto' hlim fun n => hbound _ Nat.one_div_pos_of_nat)
  have hlim : Tendsto (fun n : ℕ => ∑ s, (⟪low n (G s), G s⟫_ℂ).re) atTop
      (𝓝 (∑ s, (⟪G s, G s⟫_ℂ).re)) :=
    tendsto_finsetSum _ fun s _ => (Complex.continuous_re.tendsto _).comp
      ((low_tendsto (G s)).inner tendsto_const_nhds)
  simp only [key] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hre : ∀ s, (⟪G s, G s⟫_ℂ).re = ‖G s‖ ^ 2 := fun s => by
    rw [inner_self_eq_norm_sq_to_K]
    exact (congrArg Complex.re (Complex.ofReal_pow ‖G s‖ 2).symm).trans (Complex.ofReal_re _)
  simp only [hre] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by positivity).mp h0 s (Finset.mem_univ s)
  have h2 : G s = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  filter_upwards [hG s, Lp.coeFn_zero ℂ 2 (volume : Measure (Config N))] with x h3 h4
  rw [← h3, h2, h4]; rfl

theorem fullPot_swap (v w : R3 → ℝ) (σ : Equiv.Perm (Fin N)) (x : Config N) :
    ∑ i, (v (pos (swapIso σ x) i) - w (pos (swapIso σ x) i)) = ∑ i, (v (pos x i) - w (pos x i)) := by
  simp only [pos_swapIso]
  exact Equiv.sum_comp σ.symm fun i => v (pos x i) - w (pos x i)

theorem vint_const (c : ℝ) (f : L2 (Config N)) : vint (fun _ => c) f = c * ‖f‖ ^ 2 := by
  rw [vint, integral_const_mul, norm_sq_L2]

/-- A common ground state fixes the sum of the differences wherever it does not vanish. -/
theorem common_ground {g : ℝ} (hg : 0 ≤ g) {v w : R3 → ℝ} (hv : IsPotential N v) (hw : IsPotential N w)
    {ψ : Wave N q} (h : IsGround g v ψ) (h' : IsGround g w ψ) (s : Fin N → Fin q) :
    ∀ᵐ x, ψ s x ≠ 0 →
      ∑ i, (v (pos x i) - w (pos x i)) = fermiEnergy N q g v - fermiEnergy N q g w := by
  have hk := (internal_ne_top hg).mp h.finite
  have shift : ∀ {u : R3 → ℝ} (_ : IsPotential N u) (χ : Wave N q), (∀ s, kin (χ s) ≠ ⊤) →
      qform (fun x => fullPot g u x - fermiEnergy N q g u) χ =
        qform (fullPot g u) χ - fermiEnergy N q g u * ∑ s, ‖χ s‖ ^ 2 := fun {u} hu χ hχ => by
    rw [qform, qform, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [vint_sub (fullPot_formBdd g hu) (FormBdd.const _) (hχ s), vint_const]; ring
  have pos' : ∀ {u : R3 → ℝ} (_ : IsPotential N u) (χ : Wave N q), Antisym χ → (∀ s, kin (χ s) ≠ ⊤) →
      0 ≤ qform (fun x => fullPot g u x - fermiEnergy N q g u) χ := fun {u} hu χ ha hχ => by
    rw [shift hu χ hχ, sub_nonneg]
    refine scale_le (fun f => kin f ≠ ⊤) (fun c f hf => ?_) (fun φ hφ hφk => ?_) ha hχ
    · rw [kin_smul]; exact ENNReal.mul_ne_top (by simp) hf
    · rw [← totalEnergy_eq hg hu hφk]
      exact fermiEnergy_le hu hφ ((internal_ne_top hg).mpr hφk)
  have hn : ∑ s, ‖ψ s‖ ^ 2 = 1 := by
    have := h.fermi.norm
    simp only [← ofReal_norm_sq'] at this
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_eq_one] at this
    exact this
  have zero : ∀ {u : R3 → ℝ} (_ : IsPotential N u), IsGround g u ψ →
      qform (fun x => fullPot g u x - fermiEnergy N q g u) ψ = 0 := fun {u} hu hgr => by
    rw [shift hu ψ hk, hn, mul_one, ← totalEnergy_eq hg hu hk, hgr.energy, sub_self]
  have e : ∀ x : Config N, (fullPot g v x - fermiEnergy N q g v) - (fullPot g w x - fermiEnergy N q g w) =
      ∑ i, (v (pos x i) - w (pos x i)) - (fermiEnergy N q g v - fermiEnergy N q g w) := fun x => by
    simp only [fullPot, Finset.sum_sub_distrib]; ring
  have main := mul_eq_zero_of_common ((fullPot_formBdd g hv).sub (.const _))
    ((fullPot_formBdd g hw).sub (.const _)) (fun σ x => by rw [e, e, fullPot_swap])
    (pos' hv) (pos' hw) h.fermi.antisym hk (zero hv h) (zero hw h') s
  filter_upwards [main] with x hx hne
  rw [e] at hx
  have := (mul_eq_zero.mp hx).resolve_right hne
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp this)

/-- Move particle `i` by `y`. -/
noncomputable def shift (i : Fin N) (y : R3) : Config N :=
  WithLp.toLp 2 fun p => if p.1 = i then y p.2 else 0

theorem pos_shift (i : Fin N) (x : Config N) (y : R3) : pos (x + shift i y) i = pos x i + y := by
  ext k; simp [pos, shift]

theorem pos_shift_ne {i j : Fin N} (h : j ≠ i) (x : Config N) (y : R3) :
    pos (x + shift i y) j = pos x j := by
  ext k; simp [pos, shift, h]

theorem sum_shift (u : R3 → ℝ) (i : Fin N) (x : Config N) (y : R3) :
    ∑ j, u (pos (x + shift i y) j) = ∑ j, u (pos x j) + (u (pos x i + y) - u (pos x i)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => u (pos x j)) (Finset.mem_univ i), pos_shift,
    Finset.sum_congr rfl fun j hj => by rw [pos_shift_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- If `Σ_i u(x_i)` is constant then `u` is constant. -/
theorem const_of_sum_const {u : R3 → ℝ} (hu : Measurable u) (i : Fin N) {c : ℝ}
    (h : ∀ᵐ x : Config N, ∑ j, u (pos x j) = c) : ∃ d : ℝ, ∀ᵐ y, u y = d := by
  have h1 : ∀ y : R3, ∀ᵐ x : Config N, u (pos x i + y) = u (pos x i) := by
    intro y
    have h2 := ae_translate (E := Config N) (P := fun x => ∑ j, u (pos x j) = c) h (shift i y)
    filter_upwards [h, h2] with x h3 h4
    rw [sum_shift, h3] at h4
    linarith
  have hm : MeasurableSet {p : Config N × R3 | u (pos p.1 i + p.2) = u (pos p.1 i)} :=
    measurableSet_eq_fun (hu.comp (((pos_meas i).comp measurable_fst).add measurable_snd))
      (hu.comp ((pos_meas i).comp measurable_fst))
  have h2 : ∀ᵐ x : Config N, ∀ᵐ y : R3, u (pos x i + y) = u (pos x i) :=
    (Measure.ae_ae_comm hm).mpr (Eventually.of_forall h1)
  obtain ⟨x, hx⟩ := h2.exists
  refine ⟨u (pos x i), ?_⟩
  have h3 := ae_translate (E := R3) (P := fun y => u (pos x i + y) = u (pos x i)) hx (-pos x i)
  filter_upwards [h3] with y hy
  simpa using hy

/-- **Hohenberg–Kohn.** If ground states for `v` and `w` have the same density, and the first vanishes
only on a null set, then `v` and `w` differ by a constant. -/
theorem hohenberg_kohn {g : ℝ} (hg : 0 ≤ g) (hN : 0 < N) {v w : R3 → ℝ} (hv : IsPotential N v)
    (hw : IsPotential N w) {ψ φ : Wave N q} (h : IsGround g v ψ) (h' : IsGround g w φ)
    (hd : dens ψ = dens φ) (hne : ∀ᵐ x, ∃ s, ψ s x ≠ 0) : ∃ d : ℝ, ∀ᵐ y, v y - w y = d := by
  have h1 := h.of_dens_eq hv hw h' hd
  refine const_of_sum_const (u := fun y => v y - w y) (hv.1.sub hw.1) (⟨0, hN⟩ : Fin N)
    (c := fermiEnergy N q g v - fermiEnergy N q g w) ?_
  filter_upwards [hne, ae_all_iff.mpr fun s => common_ground hg hv hw h h1 s] with x ⟨s, hs⟩ h2
  exact h2 s hs

end PhysChem.Quantum
