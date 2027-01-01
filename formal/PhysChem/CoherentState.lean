import PhysChem.Hardy
import PhysChem.Semiclassical

/-!
# Coherent states: an explicit `O(ħ)` error

The coherent state at `(q, p)` is proportional to `exp(-‖y - q‖² / 2ħ + i ⟨p, y⟩ / ħ)`.

* `exists_trajectory`: Newton's equations have a solution for all times.
* `coherent_spread`: the spread of the normalised coherent state around `(q, p)` is `ħ d`.
* `coherent_follows_classical`: its evolution stays within mean square distance
  `ħ d e^{(1 + L)|t|}` of the classical trajectory.
-/

namespace PhysChem.Quantum

open MeasureTheory FourierTransform Filter Topology Finset LineDeriv
open scoped SchwartzMap InnerProductSpace Laplacian Real ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Exponentials of temperate functions -/

theorem exp_deriv_bound {Ψ : E → ℂ} {L : E → E →L[ℝ] ℂ} (hL : L.HasTemperateGrowth)
    (hs : ContDiff ℝ (⊤ : ℕ∞) fun y => Complex.exp (Ψ y))
    (hd : ∀ y, fderiv ℝ (fun y => Complex.exp (Ψ y)) y = Complex.exp (Ψ y) • L y) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ m ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ m (fun y => Complex.exp (Ψ y)) y‖ ≤ C * (1 + ‖y‖) ^ k * ‖Complex.exp (Ψ y)‖ := by
  induction n with
  | zero =>
    refine ⟨0, 1, zero_le_one, fun m hm y => ?_⟩
    obtain rfl : m = 0 := by omega
    simp
  | succ n ih =>
    obtain ⟨k, C, hC, h⟩ := ih
    obtain ⟨k', C', hC', h'⟩ := hL.norm_iteratedFDeriv_le_uniform n
    refine ⟨k + k', C + 2 ^ n * (C * C'), by positivity, fun m hm y => ?_⟩
    have hy : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hpk : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ hy (Nat.le_add_right _ _)
    rcases Nat.lt_or_ge n m with hm' | hm'
    · obtain rfl : m = n + 1 := by omega
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun y => Complex.exp (Ψ y)) =
        fun y => Complex.exp (Ψ y) • L y from funext hd]
      refine (norm_iteratedFDeriv_smul_le (n := n) (N := (⊤ : ℕ∞)) hs hL.1 y
        (by exact_mod_cast le_top)).trans ?_
      calc _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
            (C * C' * (1 + ‖y‖) ^ (k + k') * ‖Complex.exp (Ψ y)‖) := by
            refine sum_le_sum fun i hi => ?_
            have hi' : i ≤ n := by have := mem_range.mp hi; omega
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine (mul_le_mul (h i hi' y) (h' (n - i) (Nat.sub_le _ _) y) (norm_nonneg _)
              (by positivity)).trans_eq ?_
            rw [pow_add]; ring
        _ = 2 ^ n * (C * C') * (1 + ‖y‖) ^ (k + k') * ‖Complex.exp (Ψ y)‖ := by
            rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (norm_nonneg _)
            linarith
    · refine (h m hm' y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine mul_le_mul (by linarith [show 0 ≤ 2 ^ n * (C * C') by positivity]) hpk (by positivity)
        (by positivity)

theorem pow_mul_exp_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k * Real.exp (-(a * r ^ 2)) ≤ C := by
  refine ⟨k.factorial / a ^ k * Real.exp (2 * a), fun r hr => ?_⟩
  have h1 : (a * (1 + r)) ^ k / k.factorial ≤ Real.exp (a * (1 + r)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h2 : (1 + r) ^ k ≤ k.factorial / a ^ k * Real.exp (a * (1 + r)) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ k.factorial / a ^ k * Real.exp (a * (1 + r)) * Real.exp (-(a * r ^ 2)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = k.factorial / a ^ k * Real.exp (a * (1 + r) + -(a * r ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg ha.le (sq_nonneg (r - 1)), mul_nonneg ha.le hr]

/-! ## The coherent state -/

/-- Exponent of the coherent state. -/
noncomputable def cexpo (ħ : ℝ) (q p y : E) : ℂ :=
  ((-(2 * ħ)⁻¹ * ‖y - q‖ ^ 2 : ℝ) : ℂ) + ((ħ⁻¹ * ⟪p, y⟫_ℝ : ℝ) : ℂ) * Complex.I

noncomputable def cexpoD (ħ : ℝ) (q p y : E) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (-(ħ⁻¹) • innerSL ℝ (y - q)) +
    Complex.I • Complex.ofRealCLM.comp (ħ⁻¹ • innerSL ℝ p)

theorem cexpo_hasFDerivAt (ħ : ℝ) (q p y : E) : HasFDerivAt (cexpo ħ q p) (cexpoD ħ q p y) y := by
  have h1 : HasFDerivAt (fun y => -(2 * ħ)⁻¹ * ‖y - q‖ ^ 2) (-(ħ⁻¹) • innerSL ℝ (y - q)) y := by
    have := ((hasFDerivAt_id y).sub_const q).norm_sq.const_mul (-(2 * ħ)⁻¹)
    refine this.congr_fderiv ?_
    ext v
    simp; ring
  have h2 : HasFDerivAt (fun y => ħ⁻¹ * ⟪p, y⟫_ℝ) (ħ⁻¹ • innerSL ℝ p) y :=
    (innerSL ℝ p).hasFDerivAt.const_mul ħ⁻¹
  exact (Complex.ofRealCLM.hasFDerivAt.comp y h1).add
    ((Complex.ofRealCLM.hasFDerivAt.comp y h2).mul_const Complex.I)

theorem cexpoD_temperate (ħ : ℝ) (q p : E) : (cexpoD ħ q p).HasTemperateGrowth := by
  let T : E →L[ℝ] E →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp (-(ħ⁻¹) • innerSL ℝ)
  have e : cexpoD ħ q p = fun y => T y +
      (-T q + Complex.I • Complex.ofRealCLM.comp (ħ⁻¹ • innerSL ℝ p)) := by
    funext y; ext v; simp [cexpoD, T]; ring
  rw [e]
  exact T.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)

theorem cexp_smooth (ħ : ℝ) (q p : E) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => Complex.exp (cexpo ħ q p y) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : E => -(2 * ħ)⁻¹ * ‖y - q‖ ^ 2 :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y : E => ħ⁻¹ * ⟪p, y⟫_ℝ :=
    contDiff_const.mul (innerSL ℝ p).contDiff
  exact ((Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).cexp

theorem norm_cexp (ħ : ℝ) (q p y : E) :
    ‖Complex.exp (cexpo ħ q p y)‖ = Real.exp (-((2 * ħ)⁻¹ * ‖y - q‖ ^ 2)) := by
  rw [Complex.norm_exp, cexpo, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero, neg_mul]

/-- The unnormalised coherent state as a Schwartz function. -/
noncomputable def gaussS {ħ : ℝ} (hħ : 0 < ħ) (q p : E) : 𝓢(E, ℂ) where
  toFun y := Complex.exp (cexpo ħ q p y)
  smooth' := cexp_smooth ħ q p
  decay' k n := by
    obtain ⟨j, C, hC, h⟩ := exp_deriv_bound (cexpoD_temperate ħ q p) (cexp_smooth ħ q p)
      (fun y => (cexpo_hasFDerivAt ħ q p y).cexp.fderiv) n
    obtain ⟨M, hM⟩ := pow_mul_exp_bound (show 0 < (2 * ħ)⁻¹ by positivity) (k + j)
    refine ⟨C * (1 + ‖q‖) ^ (k + j) * M, fun y => ?_⟩
    have h1 : 1 + ‖y‖ ≤ (1 + ‖q‖) * (1 + ‖y - q‖) := by
      have := norm_le_norm_sub_add y q
      nlinarith [norm_nonneg q, norm_nonneg (y - q), mul_nonneg (norm_nonneg q) (norm_nonneg (y - q))]
    have h2 : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    have h3 := hM ‖y - q‖ (norm_nonneg _)
    calc _ ≤ (1 + ‖y‖) ^ k * (C * (1 + ‖y‖) ^ j * ‖Complex.exp (cexpo ħ q p y)‖) :=
          mul_le_mul h2 (h n le_rfl y) (norm_nonneg _) (by positivity)
      _ = C * (1 + ‖y‖) ^ (k + j) * Real.exp (-((2 * ħ)⁻¹ * ‖y - q‖ ^ 2)) := by
          rw [norm_cexp, pow_add]; ring
      _ ≤ C * ((1 + ‖q‖) * (1 + ‖y - q‖)) ^ (k + j) * Real.exp (-((2 * ħ)⁻¹ * ‖y - q‖ ^ 2)) := by
          gcongr
      _ = C * (1 + ‖q‖) ^ (k + j) *
          ((1 + ‖y - q‖) ^ (k + j) * Real.exp (-((2 * ħ)⁻¹ * ‖y - q‖ ^ 2))) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem gaussS_deriv {ħ : ℝ} (hħ : 0 < ħ) (q p v y : E) :
    ∂_{v} (gaussS hħ q p) y =
      (((-(ħ⁻¹) * ⟪y - q, v⟫_ℝ : ℝ) : ℂ) + ((ħ⁻¹ * ⟪p, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * gaussS hħ q p y := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (cexpo_hasFDerivAt ħ q p y).cexp
  change fderiv ℝ (fun y => Complex.exp (cexpo ħ q p y)) y v = _ * Complex.exp (cexpo ħ q p y)
  rw [h.fderiv]
  simp [cexpoD, inner_sub_left]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Schwartz functions are states. -/
noncomputable def schwartzState (ħ : ℝ) (f : 𝓢(E, ℂ)) : Pre E :=
  (toL2 f, fun i => toL2 (SchwartzMap.smulLeftCLM ℂ (fun x : E => ((⟪x, bas i⟫_ℝ : ℝ) : ℂ)) f),
    fun i => toL2 ((-(ħ * Complex.I) : ℂ) • ∂_{(bas i : E)} f), toL2 (-Δ f))

theorem schwartz_isState (ħ : ℝ) (f : 𝓢(E, ℂ)) : IsState ħ (schwartzState ħ f) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · refine (distr_smul_iff (inner_temperate (bas i))).mpr ?_
    filter_upwards [toL2_coe (SchwartzMap.smulLeftCLM ℂ (fun x : E => ((⟪x, bas i⟫_ℝ : ℝ) : ℂ)) f),
      toL2_coe f] with x h1 h2
    change toL2 (SchwartzMap.smulLeftCLM ℂ (fun x : E => ((⟪x, bas i⟫_ℝ : ℝ) : ℂ)) f) x = _ * toL2 f x
    rw [h1, h2, SchwartzMap.smulLeftCLM_apply_apply (inner_temperate (bas i)), smul_eq_mul]
  · change distr (toL2 _) = _ • ∂_{_} (distr (toL2 f))
    rw [distr_toL2, distr_toL2, TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq, map_smul]
  · change distr (toL2 _) = -Δ (distr (toL2 f))
    rw [distr_toL2, distr_toL2, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq, map_neg]

/-- A multiple of the coherent state has spread `ħ d ‖ψ‖²`. -/
theorem gauss_spread {ħ : ℝ} (hħ : 0 < ħ) (q p : E) (c : ℂ) :
    phaseSpread ħ (toL2 (c • gaussS hħ q p)) q p =
      ENNReal.ofReal (ħ * Module.finrank ℝ E * ‖toL2 (c • gaussS hħ q p)‖ ^ 2) := by
  set f := c • gaussS hħ q p with hf
  have hder : ∀ v y : E, ∂_{v} f y =
      (((-(ħ⁻¹) * ⟪y - q, v⟫_ℝ : ℝ) : ℂ) + ((ħ⁻¹ * ⟪p, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * f y := by
    intro v y
    rw [hf, lineDerivOp_smul]
    change c * ∂_{v} (gaussS hħ q p) y = _ * (c * gaussS hħ q p y)
    rw [gaussS_deriv]; ring
  have hz := schwartz_isState ħ f
  change phaseSpread ħ (schwartzState ħ f).1 q p = _
  rw [hz.phaseSpread, spreadS]
  congr 1
  have hX : ∀ i, ‖Xd (schwartzState ħ f) q i‖ ^ 2 = ħ / 2 * ‖toL2 f‖ ^ 2 := by
    intro i
    have hsq : ∀ x, ‖((⟪x - q, bas i⟫_ℝ : ℝ) : ℂ) * f x‖ ^ 2 = ⟪x - q, bas i⟫_ℝ ^ 2 * ‖f x‖ ^ 2 :=
      fun x => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have e1 : ‖Xd (schwartzState ħ f) q i‖ ^ 2 = ∫ x, ⟪x - q, bas i⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
      rw [norm_sq_L2]
      refine integral_congr_ae ?_
      filter_upwards [Xd_coe hz q i, toL2_coe f] with x h1 h2
      rw [h1, show (schwartzState ħ f).1 x = f x from h2, hsq]
    have e2 : ‖toL2 f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
      rw [norm_sq_L2]
      refine integral_congr_ae ?_
      filter_upwards [toL2_coe f] with x h2
      rw [h2]
    have ht : (fun x : E => ⟪x - q, bas i⟫_ℝ).HasTemperateGrowth := by fun_prop
    let u : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : E => ⟪x - q, bas i⟫_ℝ) f
    have hu : ∀ x, u x = ⟪x - q, bas i⟫_ℝ • f x := fun x =>
      SchwartzMap.smulLeftCLM_apply_apply ht f x
    have hdu : ∀ x, ∂_{(bas i : E)} u x = f x + ⟪x - q, bas i⟫_ℝ • ∂_{(bas i : E)} f x := by
      intro x
      have d1 : HasFDerivAt (fun x : E => ⟪x - q, bas i⟫_ℝ) (innerSL ℝ (bas i : E)) x := by
        have := (innerSL ℝ (bas i : E)).hasFDerivAt (x := x) |>.sub_const ⟪(bas i : E), q⟫_ℝ
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp [inner_sub_left, real_inner_comm]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        show (u : E → ℂ) = fun x => ⟪x - q, bas i⟫_ℝ • f x from funext hu,
        (d1.fun_smul (SchwartzMap.hasFDerivAt f x)).fderiv]
      simp [add_comm]
    have hin : ∀ x, ⟪f x, ∂_{(bas i : E)} f x⟫_ℝ = -(ħ⁻¹) * ⟪x - q, bas i⟫_ℝ * ‖f x‖ ^ 2 := by
      intro x
      rw [hder, Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; ring
    have hff : ∀ x, ⟪f x, f x⟫_ℝ = ‖f x‖ ^ 2 := fun x => real_inner_self_eq_norm_sq _
    have ibp := integral_inner_deriv u f (bas i)
    have i1 : Integrable fun x => ‖f x‖ ^ 2 :=
      (integrable_inner f f).congr (Eventually.of_forall hff)
    have i2 : Integrable fun x => ⟪x - q, bas i⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
      refine (integrable_inner u u).congr (Eventually.of_forall fun x => ?_)
      simp only [hu, real_inner_smul_left, real_inner_smul_right, hff]; ring
    have l1 : ∫ x, ⟪u x, ∂_{(bas i : E)} f x⟫_ℝ = -(ħ⁻¹) * ∫ x, ⟪x - q, bas i⟫_ℝ ^ 2 * ‖f x‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hu, real_inner_smul_left, hin]; ring
    have l2 : ∫ x, ⟪∂_{(bas i : E)} u x, f x⟫_ℝ =
        ∫ x, ‖f x‖ ^ 2 + -(ħ⁻¹) * (⟪x - q, bas i⟫_ℝ ^ 2 * ‖f x‖ ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hdu, inner_add_left, real_inner_smul_left, hff]
      rw [real_inner_comm (f x) (∂_{(bas i : E)} f x), hin]; ring
    rw [l1, l2, integral_add i1 (i2.const_mul _), integral_const_mul] at ibp
    rw [e1, e2]
    field_simp at ibp ⊢
    linarith
  have hP : ∀ i, ‖Pd (schwartzState ħ f) p i‖ = ‖Xd (schwartzState ħ f) q i‖ := by
    intro i
    have e : Pd (schwartzState ħ f) p i = Complex.I • Xd (schwartzState ħ f) q i := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((schwartzState ħ f).2.2.1 i)
          (((⟪p, bas i⟫_ℝ : ℝ) : ℂ) • (schwartzState ħ f).1),
        Lp.coeFn_smul ((⟪p, bas i⟫_ℝ : ℝ) : ℂ) (schwartzState ħ f).1,
        Lp.coeFn_smul Complex.I (Xd (schwartzState ħ f) q i), Xd_coe hz q i, toL2_coe f,
        toL2_coe ((-(ħ * Complex.I) : ℂ) • ∂_{(bas i : E)} f)] with x h1 h2 h3 h4 h5 h6
      rw [Pd, h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4,
        show (schwartzState ħ f).1 x = f x from h5,
        show (schwartzState ħ f).2.2.1 i x = -(ħ * Complex.I) * ∂_{(bas i : E)} f x from h6, hder]
      have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
      simp only [smul_eq_mul]; push_cast; field_simp
      linear_combination (-(⟪p, bas i⟫_ℝ : ℂ) * f x) * Complex.I_mul_I
    rw [e, norm_smul, Complex.norm_I, one_mul]
  simp only [hP, hX, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem toL2_smul (c : ℂ) (f : 𝓢(E, ℂ)) : toL2 (c • f) = c • toL2 f :=
  distr_injective (by rw [distr_smul, distr_toL2, distr_toL2, map_smul])

theorem gaussS_ne_zero {ħ : ℝ} (hħ : 0 < ħ) (q p : E) : toL2 (gaussS hħ q p) ≠ 0 := by
  intro h
  have h1 : ∀ᵐ x : E, False := by
    filter_upwards [toL2_coe (gaussS hħ q p), Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h2
    rw [h, h2] at h1
    exact Complex.exp_ne_zero (cexpo ħ q p x) h1.symm
  simp at h1
  exact NeZero.ne (volume : Measure E) h1

/-- The normalised coherent state at `(q, p)`. -/
noncomputable def coherent {ħ : ℝ} (hħ : 0 < ħ) (q p : E) : L2 E :=
  toL2 (((‖toL2 (gaussS hħ q p)‖⁻¹ : ℝ) : ℂ) • gaussS hħ q p)

theorem norm_coherent {ħ : ℝ} (hħ : 0 < ħ) (q p : E) : ‖coherent hħ q p‖ = 1 := by
  rw [coherent, toL2_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (gaussS_ne_zero hħ q p))]

/-- The spread of a coherent state is `ħ d`. -/
theorem coherent_spread {ħ : ℝ} (hħ : 0 < ħ) (q p : E) :
    phaseSpread ħ (coherent hħ q p) q p = ENNReal.ofReal (ħ * Module.finrank ℝ E) := by
  have h := gauss_spread hħ q p ((‖toL2 (gaussS hħ q p)‖⁻¹ : ℝ) : ℂ)
  have h1 := norm_coherent hħ q p
  rw [coherent] at h1 ⊢
  rw [h, h1]; norm_num

/-! ## Classical trajectories -/

theorem SmoothBounded.exists_lipschitz {V : E → ℝ} (hV : SmoothBounded V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b, ‖gradient V a - gradient V b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨C, hC⟩ := hV.bdd 2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ V) := hV.smooth.fderiv_right (by simp)
  have h1 : LipschitzWith C.toNNReal (fderiv ℝ V) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by simp)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC0, ← norm_iteratedFDeriv_one,
      norm_iteratedFDeriv_fderiv]
    exact hC x
  refine ⟨C, hC0, fun a b => ?_⟩
  have h2 := h1.dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0] at h2
  rwa [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

/-- Newton's equations have a solution for all times. -/
theorem exists_trajectory {V : E → ℝ} (hV : SmoothBounded V) (q p : E) :
    ∃ x y : ℝ → E, x 0 = q ∧ y 0 = p ∧ IsTrajectory V x y := by
  obtain ⟨L, hL0, hL⟩ := hV.exists_lipschitz
  let B : ℝ → E × E → E × E := fun _ z => (z.2, -gradient V z.1)
  suffices hb : ∀ T : ℝ, ∃ K : ℝ≥0, ∀ t, |t| ≤ T → LipschitzWith K (B t) ∧ ‖B t 0‖ ≤ K by
    obtain ⟨α, h0, hα⟩ := exists_global B (fun _ => continuous_const) hb (q, p)
    exact ⟨fun t => (α t).1, fun t => (α t).2, congrArg Prod.fst h0, congrArg Prod.snd h0,
      fun t => ⟨(hα t).fst, (hα t).snd⟩⟩
  refine fun T => ⟨⟨1 + L + ‖gradient V 0‖, by positivity⟩, fun t _ => ⟨?_, ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : ‖(z - w).1‖ ≤ ‖z - w‖ := norm_fst_le _
    have h2 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le _
    have h3 := hL w.1 z.1
    rw [norm_sub_rev w.1] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 hL0
    have h5 := mul_nonneg hL0 (norm_nonneg (z - w))
    have h6 := mul_nonneg (norm_nonneg (gradient V 0)) (norm_nonneg (z - w))
    have h7 := norm_nonneg (z - w)
    refine max_le ?_ ?_
    · change ‖(z - w).2‖ ≤ (1 + L + ‖gradient V 0‖) * ‖z - w‖
      linarith
    · change ‖-gradient V z.1 - -gradient V w.1‖ ≤ (1 + L + ‖gradient V 0‖) * ‖z - w‖
      rw [neg_sub_neg]
      refine h3.trans (h4.trans ?_)
      linarith
  · change ‖((0 : E), -gradient V 0)‖ ≤ 1 + L + ‖gradient V 0‖
    simp [Prod.norm_def]; linarith

/-- **Explicit `O(ħ)` error.** The coherent state at `(q, p)` evolves, for all times, within mean
square distance `ħ d e^{(1 + L)|t|}` of the classical trajectory that starts at `(q, p)`. -/
theorem coherent_follows_classical {ħ L : ℝ} (hħ : 0 < ħ) (hL0 : 0 ≤ L) {V : E → ℝ}
    (hV : SmoothBounded V) (hL : ∀ a b, ‖gradient V a - gradient V b‖ ≤ L * ‖a - b‖) (q p : E) :
    ∃ (x y : ℝ → E) (ψ : ℝ → L2 E), x 0 = q ∧ y 0 = p ∧ IsTrajectory V x y ∧
      ψ 0 = coherent hħ q p ∧ IsSolution ħ hV ψ ∧ ∀ t, ‖ψ t‖ = 1 ∧
        phaseSpread ħ (ψ t) (x t) (y t) ≤
          ENNReal.ofReal (ħ * Module.finrank ℝ E * Real.exp ((1 + L) * |t|)) := by
  obtain ⟨x, y, hx, hy, hT⟩ := exists_trajectory hV q p
  have hsp := coherent_spread hħ q p
  obtain ⟨ψ, h0, hψ⟩ := exists_solution hħ hV (ψ₀ := coherent hħ q p) (schwartz_isState ħ _).kin
    (q := q) (p := p) (by rw [hsp]; exact ENNReal.ofReal_ne_top)
  refine ⟨x, y, ψ, hx, hy, hT, h0, hψ, fun t => ⟨by rw [hψ.norm_eq, h0, norm_coherent], ?_⟩⟩
  refine (quantum_follows_classical hħ hL0 hV hL hψ hT t).trans_eq ?_
  rw [h0, hx, hy, hsp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

end PhysChem.Quantum
