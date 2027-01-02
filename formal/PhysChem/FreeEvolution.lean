import PhysChem.Coulomb

/-!
# The free quantum evolution and its commutation with position and momentum

`evol ħ t = exp(-i t (-ħ²Δ/2) / ħ)` on `L²(E)`, defined as a Fourier multiplier. Mass is `1`.

* `evol_continuous`, `evol_hasDerivAt`: strong continuity, and differentiability on the domain of `-Δ`.
* `IsPos.evol`, `IsMom.evol`: `X U(t) = U(t) (X + t P)` and `P U(t) = U(t) P`.
* `IsMom.mul`: `P (V f) = V (P f) - iħ (∂V) f`.
-/

namespace PhysChem.Quantum

open MeasureTheory TemperedDistribution FourierTransform Filter Topology LineDeriv
open scoped SchwartzMap InnerProductSpace Laplacian Real ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## `L²` tools -/

theorem norm_sq_L2 (f : L2 E) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have h : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).trans (Complex.ofReal_pow _ _).symm
    rw [← h, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).trans (Complex.ofReal_pow _ _).symm
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

theorem integrable_norm_sq (f : L2 E) : Integrable fun x => ‖f x‖ ^ 2 :=
  (Lp.memLp f).integrable_norm_pow two_ne_zero

/-- Dominated convergence in `L²`. -/
theorem tendsto_L2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → L2 E} {f : L2 E}
    {φ : ι → E → ℂ} {G : E → ℝ} (hφ : ∀ t, F t =ᵐ[volume] φ t) (hG : Integrable fun x => G x ^ 2)
    (hb : ∀ᶠ t in l, ∀ᵐ x, ‖φ t x - f x‖ ≤ G x)
    (hl : ∀ᵐ x, Tendsto (fun t => φ t x) l (𝓝 (f x))) : Tendsto F l (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ t, ‖F t - f‖ ^ 2 = ∫ x, ‖φ t x - f x‖ ^ 2 := fun t => by
    rw [norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F t) f, hφ t] with x h2 h3
    rw [h2, Pi.sub_apply, h3]
  have h2 : Tendsto (fun t => ‖F t - f‖ ^ 2) l (𝓝 0) := by
    simp only [h1]
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => G x ^ 2) ?_ ?_ hG ?_
    · refine Eventually.of_forall fun t => ?_
      have : AEStronglyMeasurable (φ t) volume := (Lp.aestronglyMeasurable (F t)).congr (hφ t)
      exact (this.sub (Lp.aestronglyMeasurable f)).norm.pow 2
    · filter_upwards [hb] with t ht
      filter_upwards [ht] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    · filter_upwards [hl] with x hx
      have := ((hx.sub_const (f x)).norm).pow 2
      simpa using this
  have h3 := h2.sqrt
  simpa using h3

/-! ## Bounded smooth multipliers -/

variable (E) in
/-- A bounded function of temperate growth. -/
structure Mult where
  toFun : E → ℂ
  temp : toFun.HasTemperateGrowth
  bdd : ∃ C, ∀ x, ‖toFun x‖ ≤ C

theorem Mult.memLp (g : Mult E) : MemLp g.toFun ∞ (volume : Measure E) := by
  obtain ⟨C, hC⟩ := g.bdd
  exact memLp_top_of_bound g.temp.1.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Multiplication by `g`, as a function. -/
noncomputable def Mult.fn (g : Mult E) (f : L2 E) : L2 E := g.memLp.toLp _ • f

theorem Mult.coe_fn (g : Mult E) (f : L2 E) : g.fn f =ᵐ[volume] fun x => g.toFun x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (g.memLp.toLp _) f, g.memLp.coeFn_toLp] with x h1 h2
  rw [Mult.fn, h1, Pi.smul_apply', h2, smul_eq_mul]

/-- Multiplication by `g` on `L²`. -/
noncomputable def Mult.op (g : Mult E) : L2 E →L[ℂ] L2 E :=
  LinearMap.mkContinuous
    { toFun := g.fn
      map_add' := fun f f' => by
        refine Lp.ext ?_
        filter_upwards [g.coe_fn (f + f'), g.coe_fn f, g.coe_fn f', Lp.coeFn_add f f',
          Lp.coeFn_add (g.fn f) (g.fn f')] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]; ring
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [g.coe_fn (c • f), g.coe_fn f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (g.fn f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    ‖g.memLp.toLp _‖ fun f => Lp.norm_smul_le _ _

theorem Mult.coe (g : Mult E) (f : L2 E) : g.op f =ᵐ[volume] fun x => g.toFun x * f x := by
  exact g.coe_fn f

theorem Mult.distr (g : Mult E) (f : L2 E) : distr (g.op f) = smulLeftCLM ℂ g.toFun (distr f) :=
  Lp.toTemperedDistribution_smul_eq (r := 2) (q := 2) (p := ∞) (μ := volume) g.temp g.memLp f

theorem Mult.norm_le (g : Mult E) {C : ℝ} (hC : ∀ x, ‖g.toFun x‖ ≤ C) (f : L2 E) :
    ‖g.op f‖ ≤ C * ‖f‖ := by
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_L2, norm_sq_L2, ← integral_const_mul]
  refine integral_mono_ae (integrable_norm_sq _) ((integrable_norm_sq f).const_mul _) ?_
  filter_upwards [g.coe f] with x hx
  rw [hx, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (sq_nonneg _)

theorem Mult.symm (g : Mult E) (hg : ∀ x, (starRingEnd ℂ) (g.toFun x) = g.toFun x) (f f' : L2 E) :
    ⟪g.op f, f'⟫_ℂ = ⟪f, g.op f'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coe f, g.coe f'] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, hg]
  ring

/-! ## Distributions -/

/-- Product rule. -/
theorem lineDeriv_smulLeft {g dg : E → ℂ} {v : E} (hg : g.HasTemperateGrowth)
    (hdg : dg.HasTemperateGrowth) (h : ∀ x, fderiv ℝ g x v = dg x) (T : 𝓢'(E, ℂ)) :
    ∂_{v} (smulLeftCLM ℂ g T) = smulLeftCLM ℂ dg T + smulLeftCLM ℂ g (∂_{v} T) := by
  ext φ
  have e : SchwartzMap.smulLeftCLM ℂ g (-∂_{v} φ) =
      SchwartzMap.smulLeftCLM ℂ dg φ + -∂_{v} (SchwartzMap.smulLeftCLM ℂ g φ) := by
    ext x
    have h1 : ∂_{v} (SchwartzMap.smulLeftCLM ℂ g φ) x = g x * ∂_{v} φ x + dg x * φ x := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have h2 : (SchwartzMap.smulLeftCLM ℂ g φ : E → ℂ) = fun x => g x * φ x := by
        funext y; rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
      rw [h2, fderiv_fun_mul (hg.1.differentiable (by simp) x) (SchwartzMap.hasFDerivAt φ x).differentiableAt]
      simp [h, mul_comm]
    simp only [_root_.add_apply, _root_.neg_apply, h1,
      SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hdg, smul_eq_mul]
    ring
  change T (SchwartzMap.smulLeftCLM ℂ g (-∂_{v} φ)) =
    T (SchwartzMap.smulLeftCLM ℂ dg φ) + T (-∂_{v} (SchwartzMap.smulLeftCLM ℂ g φ))
  rw [e, map_add]

theorem distr_fourier (f : L2 E) : distr (𝓕 f) = 𝓕 (distr f) :=
  (Lp.fourier_toTemperedDistribution_eq f).symm

/-! ## The evolution -/

theorem phase_temperate (c : ℝ) :
    (fun ξ : E => Complex.exp (((c * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
  have h : (fun ξ : E => c * ‖ξ‖ ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).mul (Function.hasTemperateGrowth_norm_sq E)
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- `exp(i c ‖ξ‖²)`. -/
noncomputable def phase (c : ℝ) : Mult E where
  toFun ξ := Complex.exp (((c * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)
  temp := phase_temperate c
  bdd := ⟨1, fun ξ => (Complex.norm_exp_ofReal_mul_I _).le⟩

/-- The rate of the phase: `ħ (2π)² / 2`. -/
noncomputable def rate (ħ : ℝ) : ℝ := ħ * (2 * π) ^ 2 / 2

/-- Free evolution for time `t`. -/
noncomputable def evol (ħ t : ℝ) : L2 E →L[ℂ] L2 E :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (phase (-(rate ħ * t))).op ∘L
    (Lp.fourierTransformₗᵢ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap

theorem evol_eq (ħ t : ℝ) (f : L2 E) : evol ħ t f = 𝓕⁻ ((phase (-(rate ħ * t))).op (𝓕 f)) := rfl

theorem fourier_evol (ħ t : ℝ) (f : L2 E) :
    𝓕 (evol ħ t f) = (phase (-(rate ħ * t))).op (𝓕 f) :=
  fourier_fourierInv_eq (E := L2 E) ((phase (-(rate ħ * t))).op (𝓕 f))

theorem L2_ext_fourier {f g : L2 E} (h : 𝓕 f = 𝓕 g) : f = g := by
  exact (Lp.fourierTransformₗᵢ E ℂ).injective h

theorem phase_phase (c d : ℝ) (f : L2 E) : (phase c).op ((phase d).op f) = (phase (c + d)).op f := by
  refine Lp.ext ?_
  filter_upwards [(phase c).coe ((phase d).op f), (phase d).coe f, (phase (c + d)).coe f] with x h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  simp only [phase, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem phase_zero (f : L2 E) : (phase 0).op f = f := by
  refine Lp.ext ?_
  filter_upwards [(phase 0).coe f] with x h1
  rw [h1]; simp [phase]

theorem evol_zero (ħ : ℝ) (f : L2 E) : evol ħ 0 f = f :=
  L2_ext_fourier (by rw [fourier_evol, mul_zero, neg_zero, phase_zero])

theorem evol_evol (ħ s t : ℝ) (f : L2 E) : evol ħ s (evol ħ t f) = evol ħ (s + t) f :=
  L2_ext_fourier (by rw [fourier_evol, fourier_evol, fourier_evol, phase_phase]; ring_nf)

theorem evol_neg_evol (ħ t : ℝ) (f : L2 E) : evol ħ (-t) (evol ħ t f) = f := by
  rw [evol_evol, neg_add_cancel, evol_zero]

theorem evol_evol_neg (ħ t : ℝ) (f : L2 E) : evol ħ t (evol ħ (-t) f) = f := by
  rw [evol_evol, add_neg_cancel, evol_zero]

theorem phase_norm_le (c : ℝ) (f : L2 E) : ‖(phase c).op f‖ ≤ ‖f‖ :=
  ((phase c).norm_le (fun ξ => (Complex.norm_exp_ofReal_mul_I _).le) f).trans_eq (one_mul _)

theorem norm_evol_le (ħ t : ℝ) (f : L2 E) : ‖evol ħ t f‖ ≤ ‖f‖ := by
  rw [← Lp.norm_fourier_eq (evol ħ t f), fourier_evol, ← Lp.norm_fourier_eq f]
  exact phase_norm_le _ _

theorem norm_evol (ħ t : ℝ) (f : L2 E) : ‖evol ħ t f‖ = ‖f‖ :=
  (norm_evol_le ħ t f).antisymm (by simpa [evol_neg_evol] using norm_evol_le ħ (-t) (evol ħ t f))

theorem inner_evol_evol (ħ t : ℝ) (f g : L2 E) : ⟪evol ħ t f, evol ħ t g⟫_ℂ = ⟪f, g⟫_ℂ :=
  LinearIsometry.inner_map_map ⟨(evol ħ t : L2 E →L[ℂ] L2 E).toLinearMap, norm_evol ħ t⟩ f g

theorem inner_evol_left (ħ t : ℝ) (f g : L2 E) : ⟪evol ħ t f, g⟫_ℂ = ⟪f, evol ħ (-t) g⟫_ℂ := by
  rw [← inner_evol_evol ħ t f, evol_evol_neg]

theorem phase_continuous (r : ℝ) (f : L2 E) : Continuous fun t : ℝ => (phase (-(r * t))).op f := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_L2 (φ := fun s ξ => (phase (E := E) (-(r * s))).toFun ξ * f ξ)
    (G := fun ξ => 2 * ‖f ξ‖) (fun s => Mult.coe _ f) ?_ ?_ ?_
  · simpa [mul_pow] using (integrable_norm_sq f).const_mul 4 |>.congr
      (Eventually.of_forall fun x => by ring)
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [(phase (E := E) (-(r * t))).coe f] with ξ h
    rw [h, ← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    simp only [phase, Complex.norm_exp_ofReal_mul_I]
    norm_num
  · filter_upwards [(phase (E := E) (-(r * t))).coe f] with ξ h
    rw [h]
    have : Continuous fun s : ℝ => (phase (E := E) (-(r * s))).toFun ξ * f ξ := by
      simp only [phase]; fun_prop
    exact this.tendsto t

theorem evol_continuous (ħ : ℝ) (f : L2 E) : Continuous fun t => evol ħ t f :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp (phase_continuous (rate ħ) (𝓕 f))

/-- Joint continuity. -/
theorem evol_continuous₂ {ħ : ℝ} {s : ℝ → ℝ} {f : ℝ → L2 E} (hs : Continuous s)
    (hf : Continuous f) : Continuous fun t => evol ħ (s t) (f t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 : Tendsto (fun u => ‖f u - f t‖) (𝓝 t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto t)
  have h2 : Tendsto (fun u => ‖evol ħ (s u) (f t) - evol ħ (s t) (f t)‖) (𝓝 t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((evol_continuous ħ (f t)).comp hs).tendsto t)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) (by simpa using h1.add h2)
  calc _ = ‖evol ħ (s u) (f u - f t) + (evol ħ (s u) (f t) - evol ħ (s t) (f t))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_evol])

/-! ## Multiplication by an unbounded function, in the sense of distributions -/

theorem distr_apply (f : L2 E) (φ : 𝓢(E, ℂ)) : distr f φ = ∫ x, φ x * f x :=
  Lp.toTemperedDistribution_apply f φ

theorem distr_smul_iff {g : E → ℂ} (hg : g.HasTemperateGrowth) {f h : L2 E} :
    distr h = smulLeftCLM ℂ g (distr f) ↔ h =ᵐ[volume] fun x => g x * f x := by
  have hr : ∀ φ : 𝓢(E, ℂ), smulLeftCLM ℂ g (distr f) φ = ∫ x, φ x * (g x * f x) := fun φ => by
    rw [smulLeftCLM_apply_apply, distr_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]; ring
  constructor
  · intro H
    have hloc : LocallyIntegrable (fun x => g x * f x) (volume : Measure E) := by
      rw [← locallyIntegrableOn_univ]
      exact (locallyIntegrableOn_univ.mpr ((Lp.memLp f).locallyIntegrable one_le_two)).continuousOn_mul
        hg.1.continuous.continuousOn isOpen_univ.isLocallyClosed
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp h).locallyIntegrable one_le_two) hloc ?_
    intro χ hχ hc
    have h1 : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hc.comp_left rfl
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
    have h3 := DFunLike.congr_fun H (h1.toSchwartzMap h2)
    rw [hr, distr_apply] at h3
    simpa using h3
  · intro H
    ext φ
    rw [hr, distr_apply]
    refine integral_congr_ae ?_
    filter_upwards [H] with x hx
    rw [hx]

/-! ## Position, momentum and kinetic energy -/

/-- `g = ⟨x, v⟩ f`. -/
def IsPos (v : E) (f g : L2 E) : Prop :=
  distr g = smulLeftCLM ℂ (fun x : E => ((⟪x, v⟫_ℝ : ℝ) : ℂ)) (distr f)

/-- `h = -iħ ∂_v f`. -/
def IsMom (ħ : ℝ) (v : E) (f h : L2 E) : Prop :=
  distr h = (-(ħ * Complex.I)) • ∂_{v} (distr f)

/-- `k = -Δ f`. -/
def IsKin (f k : L2 E) : Prop := distr k = -Δ (distr f)

theorem inner_temperate (v : E) : (fun x : E => ((⟪x, v⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

theorem normSq_temperate : (fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq E)

theorem distr_evol (ħ t : ℝ) (f : L2 E) :
    distr (evol ħ t f) = fourierMultiplierCLM ℂ (phase (E := E) (-(rate ħ * t))).toFun (distr f) := by
  rw [fourierMultiplierCLM_apply, ← distr_fourier, ← Mult.distr, evol_eq]
  exact (Lp.fourierInv_toTemperedDistribution_eq _).symm

theorem two_pi_I_ne : (2 * π * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero]

theorem isMom_iff {ħ : ℝ} {v : E} {f h : L2 E} : IsMom ħ v f h ↔
    𝓕 (distr h) = (2 * π * ħ : ℂ) • smulLeftCLM ℂ (fun ξ : E => ((⟪ξ, v⟫_ℝ : ℝ) : ℂ)) (𝓕 (distr f)) := by
  have e : 𝓕 ((-(ħ * Complex.I)) • ∂_{v} (distr f)) =
      (2 * π * ħ : ℂ) • smulLeftCLM ℂ (fun ξ : E => ((⟪ξ, v⟫_ℝ : ℝ) : ℂ)) (𝓕 (distr f)) := by
    rw [FourierTransform.fourier_smul, fourier_lineDerivOp_eq, smul_smul]
    congr 1
    linear_combination (-(2 * π * ħ) : ℂ) * Complex.I_mul_I
  rw [IsMom, ← e]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have h' := congrArg (fun T : 𝓢'(E, ℂ) => 𝓕⁻ T) h
  simpa only [fourierInv_fourier_eq] using h'

theorem IsMom.evol {ħ : ℝ} {v : E} {f h : L2 E} (H : IsMom ħ v f h) (t : ℝ) :
    IsMom ħ v (evol ħ t f) (evol ħ t h) := by
  have hp := (phase (E := E) (-(rate ħ * t))).temp
  rw [IsMom, distr_evol, distr_evol, H, lineDeriv_eq_fourierMultiplierCLM,
    lineDeriv_eq_fourierMultiplierCLM, map_smul, map_smul,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (inner_temperate v) hp,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hp (inner_temperate v), mul_comm (Mult.toFun _)]

theorem IsKin.evol {ħ : ℝ} {f k : L2 E} (H : IsKin f k) (t : ℝ) :
    IsKin (evol ħ t f) (evol ħ t k) := by
  have hp := (phase (E := E) (-(rate ħ * t))).temp
  have hn := normSq_temperate (E := E)
  have e : ∀ T : 𝓢'(E, ℂ), -Δ T = ((2 * π) ^ 2 : ℂ) •
      fourierMultiplierCLM ℂ (fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)) T := fun T => by
    rw [laplacian_eq_fourierMultiplierCLM, neg_smul, neg_neg, ← Complex.coe_smul]
    push_cast; rfl
  rw [IsKin, distr_evol, distr_evol, H, e, e, map_smul,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hn hp,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hp hn, mul_comm (Mult.toFun _)]

/-- Derivative of the phase. -/
theorem fderiv_phase (c : ℝ) (ξ v : E) : fderiv ℝ (phase (E := E) c).toFun ξ v =
    (2 * c * Complex.I) * (((⟪ξ, v⟫_ℝ : ℝ) : ℂ) * (phase (E := E) c).toFun ξ) := by
  have h1 : HasFDerivAt (fun ξ : E => c * ‖ξ‖ ^ 2) (c • (2 • innerSL ℝ ξ)) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_mul c
  have h2 : HasFDerivAt (phase (E := E) c).toFun _ ξ :=
    ((Complex.ofRealCLM.hasFDerivAt.comp ξ h1).mul_const Complex.I).cexp
  rw [h2.fderiv]
  simp [phase]
  ring

/-- `X U(t) = U(t) (X + t P)`. -/
theorem IsPos.evol {ħ : ℝ} {v : E} {f g h : L2 E} (Hx : IsPos v f g) (Hp : IsMom ħ v f h) (t : ℝ) :
    IsPos v (evol ħ t f) (evol ħ t (g + (t : ℂ) • h)) := by
  set c := -(rate ħ * t) with hc
  have hm := (phase (E := E) c).temp
  have hv := inner_temperate v
  have hdm : (fun ξ : E => (2 * c * Complex.I) *
      (((⟪ξ, v⟫_ℝ : ℝ) : ℂ) * (phase (E := E) c).toFun ξ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (hv.mul hm)
  set F := distr f with hF
  set m := (phase (E := E) c).toFun with hmdef
  have h1 : ∂_{v} (smulLeftCLM ℂ m (𝓕 F)) =
      (2 * c * Complex.I) • smulLeftCLM ℂ m (smulLeftCLM ℂ (fun x : E => ((⟪x, v⟫_ℝ : ℝ) : ℂ)) (𝓕 F)) +
      (-(2 * π * Complex.I)) • smulLeftCLM ℂ m (𝓕 (distr g)) := by
    rw [lineDeriv_smulLeft hm hdm (fderiv_phase c · v), lineDerivOp_fourier_eq, ← Hx,
      FourierTransform.fourier_smul, map_smul, smulLeftCLM_smulLeftCLM_apply hv hm]
    congr 1
    rw [show (fun ξ : E => (2 * c * Complex.I) * (((⟪ξ, v⟫_ℝ : ℝ) : ℂ) * m ξ)) =
      (2 * c * Complex.I) • ((fun x : E => ((⟪x, v⟫_ℝ : ℝ) : ℂ)) * m) from rfl,
      smulLeftCLM_smul (hv.mul hm)]
    rfl
  have h2 := fourierInv_lineDerivOp_eq (smulLeftCLM ℂ m (𝓕 F)) v
  have h3 := isMom_iff.mp Hp
  have h4 : smulLeftCLM ℂ m (𝓕 (distr h)) = (2 * π * ħ : ℂ) •
      smulLeftCLM ℂ m (smulLeftCLM ℂ (fun x : E => ((⟪x, v⟫_ℝ : ℝ) : ℂ)) (𝓕 F)) := by
    rw [h3, map_smul]
  rw [IsPos, distr_evol, distr_evol, fourierMultiplierCLM_apply, fourierMultiplierCLM_apply,
    distr_add, distr_smul, FourierTransform.fourier_add, FourierTransform.fourier_smul, map_add,
    map_smul, h4]
  refine smul_right_injective _ (neg_ne_zero.mpr two_pi_I_ne) ?_
  change -(2 * π * Complex.I) • _ = -(2 * π * Complex.I) • _
  rw [← h2, h1, ← FourierTransform.fourierInv_smul]
  congr 1
  rw [smul_add, smul_smul, smul_smul, add_comm]
  congr 2
  rw [hc, rate]; push_cast; ring

/-- `P (V f) = V (P f) - iħ (∂V) f`. -/
theorem IsMom.mul {ħ : ℝ} {v : E} {f h : L2 E} (H : IsMom ħ v f h) (V dV : Mult E)
    (hd : ∀ x, fderiv ℝ V.toFun x v = dV.toFun x) :
    IsMom ħ v (V.op f) (V.op h - (ħ * Complex.I) • dV.op f) := by
  rw [IsMom, distr_sub, distr_smul, V.distr, V.distr, dV.distr,
    lineDeriv_smulLeft V.temp dV.temp hd, H, map_smul, smul_add]
  rw [sub_eq_add_neg, add_comm]
  exact congrArg₂ (· + ·) (neg_smul _ _).symm rfl

theorem IsPos.mul {v : E} {f g : L2 E} (H : IsPos v f g) (V : Mult E) :
    IsPos v (V.op f) (V.op g) := by
  have hv := inner_temperate v
  rw [IsPos, V.distr, V.distr, H, smulLeftCLM_smulLeftCLM_apply hv V.temp,
    smulLeftCLM_smulLeftCLM_apply V.temp hv, mul_comm V.toFun]

/-! ## Differentiability in time -/

theorem IsKin.fourier_ae {f k : L2 E} (H : IsKin f k) :
    𝓕 k =ᵐ[volume] fun ξ => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f : L2 E) ξ := by
  have hn := normSq_temperate (E := E)
  have ht : (fun ξ : E => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    push_cast
    have := (Function.HasTemperateGrowth.const (E := E) (((2 * π) ^ 2 : ℝ) : ℂ)).mul hn
    convert this using 2
    push_cast; rfl
  refine (distr_smul_iff ht).mp ?_
  rw [distr_fourier, distr_fourier, H, laplacian_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_apply, neg_smul, neg_neg]
  rw [show (fun ξ : E => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) =
    (((2 * π) ^ 2 : ℝ) : ℂ) • fun ξ : E => ((‖ξ‖ ^ 2 : ℝ) : ℂ) by
      funext ξ; simp, smulLeftCLM_smul hn, ← Complex.coe_smul, FourierTransform.fourier_smul,
    fourier_fourierInv_eq]
  rfl

theorem exp_sub_le (a b : ℝ) :
    ‖Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖ ≤ |b - a| := by
  have h1 : Complex.exp ((b : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- `exp(-i r n s)`, the phase at `‖ξ‖² = n`. -/
noncomputable def ph (r n s : ℝ) : ℂ := Complex.exp (((-(r * s) * n : ℝ) : ℂ) * Complex.I)

theorem ph_slope_bound (r n s t : ℝ) (hst : s ≠ t) (z : ℂ) :
    ‖(((s - t)⁻¹ : ℝ) : ℂ) * ((ph r n s - ph r n t) * z) -
      (-((r * n : ℝ) : ℂ) * Complex.I) * ph r n t * z‖ ≤ 2 * (|r * n| * ‖z‖) := by
  have h0 : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
  have b1 : ‖(((s - t)⁻¹ : ℝ) : ℂ) * ((ph r n s - ph r n t) * z)‖ ≤ |r * n| * ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_mul_le_iff₀ h0]
    refine (exp_sub_le _ _).trans_eq ?_
    rw [← abs_mul, abs_eq_abs]; right; ring
  have b2 : ‖(-((r * n : ℝ) : ℂ) * Complex.I) * ph r n t * z‖ = |r * n| * ‖z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, ph, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by rw [b2]; linarith

theorem ph_slope_tendsto (r n t : ℝ) (z : ℂ) :
    Tendsto (fun s => (((s - t)⁻¹ : ℝ) : ℂ) * ((ph r n s - ph r n t) * z)) (𝓝[≠] t)
      (𝓝 ((-((r * n : ℝ) : ℂ) * Complex.I) * ph r n t * z)) := by
  have h4 : HasDerivAt (fun s : ℝ => -(r * s) * n) (-(r * 1) * n) t :=
    (((hasDerivAt_id t).const_mul r).fun_neg).mul_const _
  have h5 : HasDerivAt (fun s => ph r n s) ((-((r * n : ℝ) : ℂ) * Complex.I) * ph r n t) t := by
    refine ((h4.ofReal_comp).mul_const Complex.I).cexp.congr_deriv ?_
    simp only [ph]; push_cast; ring
  refine ((hasDerivAt_iff_tendsto_slope.mp h5).mul_const z).congr fun s => ?_
  rw [slope_def_module, Complex.real_smul]; ring

theorem phase_coe (r s : ℝ) (f : L2 E) :
    (phase (E := E) (-(r * s))).op f =ᵐ[volume] fun ξ => ph r (‖ξ‖ ^ 2) s * f ξ :=
  (phase (E := E) (-(r * s))).coe f

theorem phase_hasDerivAt {ħ : ℝ} {F K : L2 E}
    (hk : K =ᵐ[volume] fun ξ => (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * F ξ) (t : ℝ) :
    HasDerivAt (fun s => (phase (E := E) (-(rate ħ * s))).op F)
      ((-(ħ / 2 * Complex.I)) • (phase (E := E) (-(rate ħ * t))).op K) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hR : ((-(ħ / 2 * Complex.I)) • (phase (E := E) (-(rate ħ * t))).op K : L2 E) =ᵐ[volume]
      fun ξ => (-((rate ħ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) * ph (rate ħ) (‖ξ‖ ^ 2) t * F ξ := by
    filter_upwards [hk, phase_coe (rate ħ) t K,
      Lp.coeFn_smul (-(ħ / 2 * Complex.I)) ((phase (E := E) (-(rate ħ * t))).op K)] with ξ h1 h2 h3
    rw [h3, Pi.smul_apply, h2, h1, smul_eq_mul, rate]; push_cast; ring
  refine tendsto_L2 (φ := fun s ξ => (((s - t)⁻¹ : ℝ) : ℂ) *
    ((ph (rate ħ) (‖ξ‖ ^ 2) s - ph (rate ħ) (‖ξ‖ ^ 2) t) * F ξ)) (G := fun ξ => |ħ| * ‖K ξ‖)
    (fun s => ?_) ?_ ?_ ?_
  · rw [slope_def_module]
    filter_upwards [phase_coe (rate ħ) s F, phase_coe (rate ħ) t F,
      Lp.coeFn_smul ((s - t)⁻¹ : ℝ) ((phase (E := E) (-(rate ħ * s))).op F -
        (phase (E := E) (-(rate ħ * t))).op F),
      Lp.coeFn_sub ((phase (E := E) (-(rate ħ * s))).op F)
        ((phase (E := E) (-(rate ħ * t))).op F)] with ξ h1 h2 h3 h4
    rw [h3, Pi.smul_apply, h4, Pi.sub_apply, h1, h2, Complex.real_smul]; ring
  · refine ((integrable_norm_sq K).const_mul (|ħ| ^ 2)).congr (Eventually.of_forall fun ξ => ?_)
    simp only [mul_pow]
  · refine eventually_nhdsWithin_of_forall fun s hs => ?_
    filter_upwards [hk, hR] with ξ h1 h2
    rw [h2]
    refine (ph_slope_bound _ _ s t hs _).trans_eq ?_
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), rate, abs_mul, abs_div,
      abs_mul, abs_of_nonneg (sq_nonneg (2 * π)), abs_of_nonneg (sq_nonneg ‖ξ‖), abs_two]
    ring
  · filter_upwards [hR] with ξ h2
    rw [h2]
    exact ph_slope_tendsto _ _ _ _

/-- `iħ d/dt U(t) f = -(ħ²/2) Δ U(t) f`. -/
theorem evol_hasDerivAt {ħ : ℝ} {f k : L2 E} (H : IsKin f k) (t : ℝ) :
    HasDerivAt (fun s => evol ħ s f) ((-(ħ / 2 * Complex.I)) • evol ħ t k) t := by
  let T : L2 E →L[ℝ] L2 E :=
    (Lp.fourierTransformₗᵢ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  refine (T.hasFDerivAt.comp_hasDerivAt t (phase_hasDerivAt (ħ := ħ) H.fourier_ae t)).congr_deriv ?_
  exact map_smul (Lp.fourierTransformₗᵢ E ℂ).symm _ _

end PhysChem.Quantum
