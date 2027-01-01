import PhysChem.Schrodinger

/-!
# Quantum evolution follows classical evolution

`phaseSpread ħ ψ q p` is the mean square distance of position and momentum from the point `(q, p)` of
phase space, in the state `ψ`. If `ψ` solves the Schrödinger equation with potential `V`, and
`(x, p)` solves Newton's equations `x' = p`, `p' = -∇V(x)` (mass `1`), then

`phaseSpread ħ (ψ t) (x t) (p t) ≤ e^{(1 + L)|t|} · phaseSpread ħ (ψ 0) (x 0) (p 0)`,

where `L` is a Lipschitz constant of `∇V`. There is no error term and no restriction on `ħ`. For a
coherent state the initial spread is `ħ d`, so the mean square error is at most `ħ d e^{(1 + L)|t|}`.
-/

namespace PhysChem.Quantum

open MeasureTheory FourierTransform Filter Topology Finset
open scoped InnerProductSpace Real ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mean square distance of `(X, P)` from `(q, p)`. The momentum distribution is that of the Fourier
transform, with `P = 2πħ ξ`. -/
noncomputable def phaseSpread (ħ : ℝ) (ψ : L2 E) (q p : E) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖x - q‖ ^ 2 * ‖ψ x‖ ^ 2)) +
    ∫⁻ ξ, ENNReal.ofReal (‖(2 * π * ħ) • ξ - p‖ ^ 2 * ‖(𝓕 ψ : L2 E) ξ‖ ^ 2)

/-- Newton's equations for mass `1`. -/
def IsTrajectory (V : E → ℝ) (x p : ℝ → E) : Prop :=
  ∀ t, HasDerivAt x (p t) t ∧ HasDerivAt p (-gradient V (x t)) t

/-! ## Spread in terms of states -/

theorem sum_sq_coord (v : E) : ∑ i, ⟪v, bas i⟫_ℝ ^ 2 = ‖v‖ ^ 2 :=
  (stdOrthonormalBasis ℝ E).sum_sq_inner_left v

theorem spread_eq {G : Fin (Module.finrank ℝ E) → L2 E} {F : L2 E} {w : E → E}
    (h : ∀ i, G i =ᵐ[volume] fun ξ => ((⟪w ξ, bas i⟫_ℝ : ℝ) : ℂ) * F ξ) :
    Integrable (fun ξ => ‖w ξ‖ ^ 2 * ‖F ξ‖ ^ 2) ∧
      ∑ i, ‖G i‖ ^ 2 = ∫ ξ, ‖w ξ‖ ^ 2 * ‖F ξ‖ ^ 2 := by
  have e : (fun ξ => ∑ i, ‖G i ξ‖ ^ 2) =ᵐ[volume] fun ξ => ‖w ξ‖ ^ 2 * ‖F ξ‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr h] with ξ hξ
    rw [← sum_sq_coord (w ξ), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [hξ i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hi : Integrable (fun ξ => ∑ i, ‖G i ξ‖ ^ 2) :=
    integrable_finsetSum _ fun i _ => integrable_norm_sq (G i)
  refine ⟨hi.congr e, ?_⟩
  rw [← integral_congr_ae e, integral_finsetSum _ fun i _ => integrable_norm_sq (G i)]
  exact sum_congr rfl fun i _ => norm_sq_L2 _

theorem lspread_eq {G : Fin (Module.finrank ℝ E) → L2 E} {F : L2 E} {w : E → E}
    (h : ∀ i, G i =ᵐ[volume] fun ξ => ((⟪w ξ, bas i⟫_ℝ : ℝ) : ℂ) * F ξ) :
    ∫⁻ ξ, ENNReal.ofReal (‖w ξ‖ ^ 2 * ‖F ξ‖ ^ 2) = ENNReal.ofReal (∑ i, ‖G i‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := spread_eq h
  rw [h2, ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ => by positivity)]

/-- `(X - q) ψ`. -/
noncomputable def Xd (z : Pre E) (q : E) (i : Fin (Module.finrank ℝ E)) : L2 E :=
  z.2.1 i - ((⟪q, bas i⟫_ℝ : ℝ) : ℂ) • z.1

/-- `(P - p) ψ`. -/
noncomputable def Pd (z : Pre E) (p : E) (i : Fin (Module.finrank ℝ E)) : L2 E :=
  z.2.2.1 i - ((⟪p, bas i⟫_ℝ : ℝ) : ℂ) • z.1

theorem Xd_coe {ħ : ℝ} {z : Pre E} (h : IsState ħ z) (q : E) (i) :
    Xd z q i =ᵐ[volume] fun x => ((⟪x - q, bas i⟫_ℝ : ℝ) : ℂ) * z.1 x := by
  filter_upwards [(distr_smul_iff (inner_temperate (bas i))).mp (h.pos i),
    Lp.coeFn_sub (z.2.1 i) (((⟪q, bas i⟫_ℝ : ℝ) : ℂ) • z.1),
    Lp.coeFn_smul ((⟪q, bas i⟫_ℝ : ℝ) : ℂ) z.1] with x h1 h2 h3
  rw [Xd, h2, Pi.sub_apply, h1, h3, Pi.smul_apply, smul_eq_mul, inner_sub_left]; push_cast; ring

theorem IsMom.fourier_ae {ħ : ℝ} {v : E} {f h : L2 E} (H : IsMom ħ v f h) :
    𝓕 h =ᵐ[volume] fun ξ => ((⟪(2 * π * ħ) • ξ, v⟫_ℝ : ℝ) : ℂ) * (𝓕 f : L2 E) ξ := by
  have h1 := isMom_iff.mp H
  have hv := inner_temperate v
  have e : (fun ξ : E => ((⟪(2 * π * ħ) • ξ, v⟫_ℝ : ℝ) : ℂ)) =
      (2 * π * ħ : ℂ) • fun ξ : E => ((⟪ξ, v⟫_ℝ : ℝ) : ℂ) := by
    funext ξ; simp [real_inner_smul_left]
  have ht : (fun ξ : E => ((⟪(2 * π * ħ) • ξ, v⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  refine (distr_smul_iff ht).mp ?_
  rw [distr_fourier, distr_fourier, h1, e, TemperedDistribution.smulLeftCLM_smul hv]
  rfl

theorem Pd_coe {ħ : ℝ} {z : Pre E} (h : IsState ħ z) (p : E) (i) :
    𝓕 (Pd z p i) =ᵐ[volume] fun ξ => ((⟪(2 * π * ħ) • ξ - p, bas i⟫_ℝ : ℝ) : ℂ) * (𝓕 z.1 : L2 E) ξ := by
  have e : 𝓕 (Pd z p i) = 𝓕 (z.2.2.1 i) - ((⟪p, bas i⟫_ℝ : ℝ) : ℂ) • 𝓕 z.1 := by
    change Lp.fourierTransformₗᵢ E ℂ _ = _
    rw [Pd, map_sub, map_smul]; rfl
  rw [e]
  filter_upwards [(h.mom i).fourier_ae,
    Lp.coeFn_sub (𝓕 (z.2.2.1 i)) (((⟪p, bas i⟫_ℝ : ℝ) : ℂ) • 𝓕 z.1),
    Lp.coeFn_smul ((⟪p, bas i⟫_ℝ : ℝ) : ℂ) (𝓕 z.1)] with x h1 h2 h3
  rw [h2, Pi.sub_apply, h1, h3, Pi.smul_apply, smul_eq_mul, inner_sub_left]; push_cast; ring

/-- The spread as a finite sum of squared norms. -/
noncomputable def spreadS (z : Pre E) (q p : E) : ℝ := ∑ i, ‖Xd z q i‖ ^ 2 + ∑ i, ‖Pd z p i‖ ^ 2

theorem IsState.phaseSpread {ħ : ℝ} {z : Pre E} (h : IsState ħ z) (q p : E) :
    phaseSpread ħ z.1 q p = ENNReal.ofReal (spreadS z q p) := by
  rw [Quantum.phaseSpread, lspread_eq (w := fun x => x - q) (Xd_coe h q),
    lspread_eq (w := fun ξ => (2 * π * ħ) • ξ - p) (Pd_coe h p), spreadS,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [Lp.norm_fourier_eq]

/-! ## The estimate -/

section Estimate

variable {ħ L : ℝ} {V : E → ℝ} (hV : SmoothBounded V) {x p : ℝ → E} {Φ : ℝ → Pre E}

theorem inner_gradient (y v : E) : ⟪gradient V y, v⟫_ℝ = fderiv ℝ V y v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- `(∂_i V(X) - ∂_i V(q)) ψ`. -/
noncomputable def Gd (f : L2 E) (q : E) (i : Fin (Module.finrank ℝ E)) : L2 E :=
  (hV.deriv (bas i)).mult.op f - ((fderiv ℝ V q (bas i) : ℝ) : ℂ) • f

theorem sum_Gd_le (hL : ∀ a b, ‖gradient V a - gradient V b‖ ≤ L * ‖a - b‖) {z : Pre E}
    (h : IsState ħ z) (q : E) :
    ∑ i, ‖Gd hV z.1 q i‖ ^ 2 ≤ L ^ 2 * ∑ i, ‖Xd z q i‖ ^ 2 := by
  have hG : ∀ i, Gd hV z.1 q i =ᵐ[volume]
      fun y => ((⟪gradient V y - gradient V q, bas i⟫_ℝ : ℝ) : ℂ) * z.1 y := fun i => by
    filter_upwards [(hV.deriv (bas i)).mult.coe z.1,
      Lp.coeFn_sub ((hV.deriv (bas i)).mult.op z.1) (((fderiv ℝ V q (bas i) : ℝ) : ℂ) • z.1),
      Lp.coeFn_smul ((fderiv ℝ V q (bas i) : ℝ) : ℂ) z.1] with y h1 h2 h3
    rw [Gd, h2, Pi.sub_apply, h1, h3, Pi.smul_apply, smul_eq_mul, inner_sub_left, inner_gradient,
      inner_gradient]
    simp only [SmoothBounded.mult]; push_cast; ring
  obtain ⟨i1, e1⟩ := spread_eq hG
  obtain ⟨i2, e2⟩ := spread_eq (w := fun y => y - q) (Xd_coe h q)
  rw [e1, e2, ← integral_const_mul]
  refine integral_mono i1 (i2.const_mul _) fun y => ?_
  change ‖gradient V y - gradient V q‖ ^ 2 * ‖z.1 y‖ ^ 2 ≤ L ^ 2 * (‖y - q‖ ^ 2 * ‖z.1 y‖ ^ 2)
  rw [← mul_assoc, ← mul_pow L]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL y q) 2) (sq_nonneg _)

theorem coord_hasDerivAt {x : ℝ → E} {x' : E} {t : ℝ} (h : HasDerivAt x x' t) (v : E) :
    HasDerivAt (fun s => ((⟪x s, v⟫_ℝ : ℝ) : ℂ)) ((⟪x', v⟫_ℝ : ℝ) : ℂ) t := by
  have h1 := (h.inner ℝ (hasDerivAt_const t v)).ofReal_comp
  simpa using h1

theorem re_inner_evol_pot (t : ℝ) (D : L2 E) :
    (⟪evol ħ (-t) D, (-(Complex.I / ħ)) • evol ħ (-t) (hV.mult.op D)⟫_ℂ).re = 0 :=
  re_inner_neg_I ħ (by rw [inner_evol_evol, inner_evol_evol, hV.symm])

/-- Derivative of the position error. -/
theorem Xd_deriv (hd : ∀ t, HasDerivAt Φ (gen ħ hV t (Φ t)) t) (hx : IsTrajectory V x p)
    (i) (t : ℝ) : HasDerivAt (fun s => ‖Xd (freeS ħ s (Φ s)) (x s) i‖ ^ 2)
      (2 * (⟪Xd (freeS ħ t (Φ t)) (x t) i, Pd (freeS ħ t (Φ t)) (p t) i⟫_ℂ).re) t := by
  let A : ℝ → L2 E := fun s => (Φ s).2.1 i + (s : ℂ) • (Φ s).2.2.1 i - ((⟪x s, bas i⟫_ℝ : ℝ) : ℂ) • (Φ s).1
  have hA : ∀ s, Xd (freeS ħ s (Φ s)) (x s) i = evol ħ s (A s) := fun s => by
    simp only [Xd, freeS_apply, A, map_sub, map_smul]
  have hA' : A t = evol ħ (-t) (Xd (freeS ħ t (Φ t)) (x t) i) := by rw [hA, evol_neg_evol]
  have hB : (Φ t).2.2.1 i - ((⟪p t, bas i⟫_ℝ : ℝ) : ℂ) • (Φ t).1 =
      evol ħ (-t) (Pd (freeS ħ t (Φ t)) (p t) i) := by
    simp only [Pd, freeS_apply, map_sub, map_smul, evol_neg_evol]
  have d1 := (hd t).fst
  have d2 := hasDerivAt_pi.mp (hd t).snd.fst i
  have d3 := hasDerivAt_pi.mp (hd t).snd.snd.fst i
  have d4 : HasDerivAt A _ t := (d2.fun_add ((hasDerivAt_id t).ofReal_comp.fun_smul d3)).fun_sub
    ((coord_hasDerivAt (hx t).1 (bas i)).fun_smul d1)
  set D := Xd (freeS ħ t (Φ t)) (x t) i with hD
  have d5 : HasDerivAt A (evol ħ (-t) (Pd (freeS ħ t (Φ t)) (p t) i) +
      (-(Complex.I / ħ)) • evol ħ (-t) (hV.mult.op D)) t := by
    refine d4.congr_deriv ?_
    rw [← hB, hD]
    simp only [gen, _root_.smul_apply, ContinuousLinearMap.comp_apply, freeS_apply (t := -t), potS_apply,
      Xd, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_sub, map_smul, map_add, id,
      Complex.ofReal_neg, Complex.ofReal_one]
    module
  have d6 := hasDerivAt_norm_sq' d5
  have e : (fun s => ‖Xd (freeS ħ s (Φ s)) (x s) i‖ ^ 2) = fun s => ‖A s‖ ^ 2 := by
    funext s; rw [hA, norm_evol]
  rw [e]
  refine d6.congr_deriv ?_
  rw [hA', inner_add_right, Complex.add_re, re_inner_evol_pot, add_zero, inner_evol_evol]

/-- Derivative of the momentum error. -/
theorem Pd_deriv (hħ : ħ ≠ 0) (hd : ∀ t, HasDerivAt Φ (gen ħ hV t (Φ t)) t) (hx : IsTrajectory V x p)
    (i) (t : ℝ) : HasDerivAt (fun s => ‖Pd (freeS ħ s (Φ s)) (p s) i‖ ^ 2)
      (-(2 * (⟪Pd (freeS ħ t (Φ t)) (p t) i, Gd hV (freeS ħ t (Φ t)).1 (x t) i⟫_ℂ).re)) t := by
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  let A : ℝ → L2 E := fun s => (Φ s).2.2.1 i - ((⟪p s, bas i⟫_ℝ : ℝ) : ℂ) • (Φ s).1
  have hA : ∀ s, Pd (freeS ħ s (Φ s)) (p s) i = evol ħ s (A s) := fun s => by
    simp only [Pd, freeS_apply, A, map_sub, map_smul]
  have hA' : A t = evol ħ (-t) (Pd (freeS ħ t (Φ t)) (p t) i) := by rw [hA, evol_neg_evol]
  have hf : (Φ t).1 = evol ħ (-t) (freeS ħ t (Φ t)).1 := by rw [freeS_apply, evol_neg_evol]
  have d1 := (hd t).fst
  have d3 := hasDerivAt_pi.mp (hd t).snd.snd.fst i
  have d4 : HasDerivAt A _ t := d3.fun_sub ((coord_hasDerivAt (hx t).2 (bas i)).fun_smul d1)
  set D := Pd (freeS ħ t (Φ t)) (p t) i with hD
  have d5 : HasDerivAt A (-evol ħ (-t) (Gd hV (freeS ħ t (Φ t)).1 (x t) i) +
      (-(Complex.I / ħ)) • evol ħ (-t) (hV.mult.op D)) t := by
    refine d4.congr_deriv ?_
    have hI : (-(Complex.I / ħ)) * (ħ * Complex.I) = 1 := by
      field_simp; linear_combination -Complex.I_mul_I
    rw [inner_neg_left, inner_gradient, hf, hD]
    set ψ := (freeS ħ t (Φ t)) with hψ
    simp only [gen, _root_.smul_apply, ContinuousLinearMap.comp_apply, freeS_apply (t := -t), potS_apply,
      Pd, Gd, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_sub, map_smul, smul_sub, smul_smul, hI,
      Complex.ofReal_neg, ← hψ]
    module
  have d6 := hasDerivAt_norm_sq' d5
  have e : (fun s => ‖Pd (freeS ħ s (Φ s)) (p s) i‖ ^ 2) = fun s => ‖A s‖ ^ 2 := by
    funext s; rw [hA, norm_evol]
  rw [e]
  refine d6.congr_deriv ?_
  rw [hA', inner_add_right, Complex.add_re, re_inner_evol_pot, add_zero, inner_neg_right,
    inner_evol_evol, Complex.neg_re, mul_neg]

theorem abs_re_inner_le (f g : L2 E) : |(⟪f, g⟫_ℂ).re| ≤ ‖f‖ * ‖g‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem state_spread_le (hħ : ħ ≠ 0) (hL0 : 0 ≤ L)
    (hL : ∀ a b, ‖gradient V a - gradient V b‖ ≤ L * ‖a - b‖) (hs : ∀ t, IsState ħ (Φ t))
    (hd : ∀ t, HasDerivAt Φ (gen ħ hV t (Φ t)) t) (hx : IsTrajectory V x p) (t : ℝ) :
    spreadS (freeS ħ t (Φ t)) (x t) (p t) ≤
      spreadS (Φ 0) (x 0) (p 0) * Real.exp ((1 + L) * |t|) := by
  let S : ℝ → ℝ := fun s => spreadS (freeS ħ s (Φ s)) (x s) (p s)
  have hS0 : ∀ s, 0 ≤ S s := fun s => by simp only [S, spreadS]; positivity
  have hS : S 0 = spreadS (Φ 0) (x 0) (p 0) := by
    have : freeS ħ 0 (Φ 0) = Φ 0 := by simp [freeS_apply, evol_zero]
    simp only [S, this]
  have hder : ∀ s, HasDerivAt S _ s := fun s =>
    (HasDerivAt.fun_sum (u := univ) fun i _ => Xd_deriv hV hd hx i s).fun_add
      (HasDerivAt.fun_sum (u := univ) fun i _ => Pd_deriv hV hħ hd hx i s)
  have hbound := norm_le_exp_of_deriv (K := 1 + L) (T := |t| + 1) (fun s _ => hder s) (fun s _ => ?_)
    (lt_add_one |t|)
  · rwa [Real.norm_of_nonneg (hS0 t), Real.norm_of_nonneg (hS0 0), hS] at hbound
  rw [Real.norm_of_nonneg (hS0 s), Real.norm_eq_abs]
  set z := freeS ħ s (Φ s) with hz
  set a : Fin (Module.finrank ℝ E) → ℝ := fun i => ‖Xd z (x s) i‖ with ha
  set b : Fin (Module.finrank ℝ E) → ℝ := fun i => ‖Pd z (p s) i‖ with hb
  set g : Fin (Module.finrank ℝ E) → ℝ := fun i => ‖Gd hV z.1 (x s) i‖ with hg
  have hG : ∑ i, g i ^ 2 ≤ L ^ 2 * ∑ i, a i ^ 2 := sum_Gd_le hV hL ((hs s).free s) (x s)
  have h1 : |∑ i, 2 * (⟪Xd z (x s) i, Pd z (p s) i⟫_ℂ).re| ≤ ∑ i, 2 * (a i * b i) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (abs_re_inner_le _ _) two_pos.le)
  have h2 : |∑ i, -(2 * (⟪Pd z (p s) i, Gd hV z.1 (x s) i⟫_ℂ).re)| ≤ ∑ i, 2 * (b i * g i) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_neg, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_re_inner_le _ _) two_pos.le)
  have h3 : ∑ i, 2 * (a i * b i) ≤ ∑ i, a i ^ 2 + ∑ i, b i ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]
  have h4 : ∑ i, 2 * (b i * g i) ≤ L * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) := by
    rw [← mul_sum]
    have c1 := sum_mul_sq_le_sq_mul_sq univ b g
    have n1 : 0 ≤ ∑ i, a i ^ 2 := by positivity
    have n2 : 0 ≤ ∑ i, b i ^ 2 := by positivity
    refine le_of_sq_le_sq ?_ (by positivity)
    have c2 : (∑ i, b i * g i) ^ 2 ≤ (∑ i, b i ^ 2) * (L ^ 2 * ∑ i, a i ^ 2) :=
      c1.trans (mul_le_mul_of_nonneg_left hG n2)
    nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg (∑ i, a i ^ 2 - ∑ i, b i ^ 2))]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (1 + L) * (∑ i, a i ^ 2 + ∑ i, b i ^ 2) := by linarith

end Estimate

/-! ## From wave functions to states -/

theorem exists_coord_mul {c : ℝ} {q : E} {F : L2 E}
    (h : ∫⁻ ξ, ENNReal.ofReal (‖c • ξ - q‖ ^ 2 * ‖F ξ‖ ^ 2) ≠ ⊤) (v : E) :
    ∃ G : L2 E, G =ᵐ[volume] fun ξ => ((⟪c • ξ, v⟫_ℝ : ℝ) : ℂ) * F ξ := by
  have hF := Lp.aestronglyMeasurable F
  have m1 : AEStronglyMeasurable (fun ξ => ‖c • ξ - q‖ * ‖F ξ‖) (volume : Measure E) :=
    (by fun_prop : Continuous fun ξ : E => ‖c • ξ - q‖).aestronglyMeasurable.mul hF.norm
  have i1 : Integrable (fun ξ => ‖c • ξ - q‖ ^ 2 * ‖F ξ‖ ^ 2) := by
    refine ⟨(m1.pow 2).congr (Eventually.of_forall fun ξ => mul_pow _ _ 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    exact lt_top_iff_ne_top.mpr h
  have l1 : MemLp (fun ξ => ‖c • ξ - q‖ * ‖F ξ‖) 2 (volume : Measure E) := by
    refine (memLp_two_iff_integrable_sq m1).mpr (i1.congr (Eventually.of_forall fun ξ => ?_))
    simp only [mul_pow]
  have m2 : ∀ w : E, AEStronglyMeasurable (fun ξ => ((⟪c • ξ - w, v⟫_ℝ : ℝ) : ℂ) * F ξ)
      (volume : Measure E) := fun w =>
    (by fun_prop : Continuous fun ξ : E => ((⟪c • ξ - w, v⟫_ℝ : ℝ) : ℂ)).aestronglyMeasurable.mul hF
  have l2 : MemLp (fun ξ => ((⟪c • ξ - q, v⟫_ℝ : ℝ) : ℂ) * F ξ) 2 (volume : Measure E) := by
    refine l1.of_le_mul (c := ‖v‖) (m2 q) (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ ‖c • ξ - q‖ * ‖F ξ‖ by positivity),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_comm]; exact norm_inner_le_norm (𝕜 := ℝ) _ _
  have l3 : MemLp (fun ξ => ((⟪c • ξ, v⟫_ℝ : ℝ) : ℂ) * F ξ) 2 (volume : Measure E) := by
    refine (l2.add ((Lp.memLp F).const_mul ((⟪q, v⟫_ℝ : ℝ) : ℂ))).ae_eq
      (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, inner_sub_left]; push_cast; ring
  exact ⟨l3.toLp _, l3.coeFn_toLp⟩

theorem exists_isState {ħ : ℝ} {ψ k : L2 E} (hk : IsKin ψ k) {q p : E}
    (h : phaseSpread ħ ψ q p ≠ ⊤) : ∃ z : Pre E, IsState ħ z ∧ z.1 = ψ := by
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp h
  choose g hg using fun i => exists_coord_mul (c := 1) (q := q) (by simpa using h1)
    (bas i : E)
  choose l hl using fun i => exists_coord_mul h2 (bas i : E)
  refine ⟨(ψ, g, fun i => 𝓕⁻ (l i), k), ⟨fun i => ?_, fun i => ?_, hk⟩, rfl⟩
  · refine (distr_smul_iff (inner_temperate (bas i))).mpr ?_
    simpa using hg i
  · refine isMom_iff.mpr ?_
    have hv := inner_temperate (bas i : E)
    have e : (fun ξ : E => ((⟪(2 * π * ħ) • ξ, bas i⟫_ℝ : ℝ) : ℂ)) =
        (2 * π * ħ : ℂ) • fun ξ : E => ((⟪ξ, bas i⟫_ℝ : ℝ) : ℂ) := by
      funext ξ; simp [real_inner_smul_left]
    have ht : (fun ξ : E => ((⟪(2 * π * ħ) • ξ, bas i⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have h3 := (distr_smul_iff ht).mpr (hl i)
    rw [e, TemperedDistribution.smulLeftCLM_smul hv, distr_fourier] at h3
    rw [← distr_fourier, fourier_fourierInv_eq (E := L2 E), h3]
    rfl

/-! ## Main theorems -/

/-- **Existence**, for initial states with finite spread and `-Δψ₀ ∈ L²`. Uniqueness is
`IsSolution.unique`. -/
theorem exists_solution {ħ : ℝ} (hħ : 0 < ħ) {V : E → ℝ} (hV : SmoothBounded V) {ψ₀ k : L2 E}
    (hk : IsKin ψ₀ k) {q p : E} (h : phaseSpread ħ ψ₀ q p ≠ ⊤) :
    ∃ ψ, ψ 0 = ψ₀ ∧ IsSolution ħ hV ψ := by
  obtain ⟨z, hz, rfl⟩ := exists_isState hk h
  obtain ⟨Φ, h0, hs, hd⟩ := exists_state hħ.ne' hV hz
  exact ⟨_, by rw [evol_zero, h0], isSolution_of_state hħ.ne' hs hd⟩

/-- **Quantum evolution follows classical evolution.** -/
theorem quantum_follows_classical {ħ L : ℝ} (hħ : 0 < ħ) (hL0 : 0 ≤ L) {V : E → ℝ}
    (hV : SmoothBounded V) (hL : ∀ a b, ‖gradient V a - gradient V b‖ ≤ L * ‖a - b‖)
    {ψ : ℝ → L2 E} (hψ : IsSolution ħ hV ψ) {x p : ℝ → E} (hx : IsTrajectory V x p) (t : ℝ) :
    phaseSpread ħ (ψ t) (x t) (p t) ≤
      ENNReal.ofReal (Real.exp ((1 + L) * |t|)) * phaseSpread ħ (ψ 0) (x 0) (p 0) := by
  by_cases htop : phaseSpread ħ (ψ 0) (x 0) (p 0) = ⊤
  · rw [htop, ENNReal.mul_top (by simp [Real.exp_pos])]; exact le_top
  obtain ⟨k, hk, -⟩ := hψ 0
  obtain ⟨z, hz, hz1⟩ := exists_isState hk htop
  obtain ⟨Φ, h0, hs, hd⟩ := exists_state hħ.ne' hV hz
  have e := IsSolution.unique (isSolution_of_state hħ.ne' hs hd) hψ (by rw [evol_zero, h0, hz1])
  have h1 : ψ t = (freeS ħ t (Φ t)).1 := (congrFun e t).symm
  have h2 : ψ 0 = (Φ 0).1 := by rw [h0, hz1]
  rw [h1, h2, ((hs t).free t).phaseSpread, (hs 0).phaseSpread,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  exact ENNReal.ofReal_le_ofReal (state_spread_le hV hħ.ne' hL0 hL hs hd hx t)

end PhysChem.Quantum
