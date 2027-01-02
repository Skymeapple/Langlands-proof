import PhysChem.Helium

/-!
# The hydrogen molecular ion: a certified interval, and the chemical bond

* `gauss_attraction`: the nuclear attraction of a Gaussian centred elsewhere is `2π/p · F₀(p|C-c|²)`, with
  the Boys function `F₀(t) = ∫₀¹ exp(-t s²) ds`.
* `boys_ge`: rational lower bounds for `F₀`.
* `h2plus_interval`: one electron and two protons at distance `4`: `-1 ≤ E ≤ -0.51`.
* `h2plus_bond`: there the molecule, including the repulsion of the protons, lies below a hydrogen atom
  and a distant proton.

Units are those of `molecularHamiltonian`: length `1` is half a Bohr radius, energy `1` is two Hartree. The
protons are fixed. The trial function is one Gaussian on each proton; the accurate value is about `-0.551`.
-/

namespace PhysChem.Quantum
open MeasureTheory Filter Topology Set Module
open scoped SchwartzMap LineDeriv InnerProductSpace Real ENNReal NNReal

/-- The Boys function `F₀(t) = ∫₀¹ exp(-t s²) ds`. -/
noncomputable def boys (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (-(t * s ^ 2))

/-- `s ↦ s/√(1-s²)` maps `(0,1)` onto `(0,∞)`. -/
theorem sub_deriv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => s / √(1 - s ^ 2)) ((1 - s ^ 2)⁻¹ * (√(1 - s ^ 2))⁻¹) s := by
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    simpa using ((hasDerivAt_id s).pow 2).const_sub 1
  have h2 := (hasDerivAt_id s).fun_div (h1.sqrt h0.ne') (Real.sqrt_pos.mpr h0).ne'
  refine h2.congr_deriv ?_
  have h3 := Real.sqrt_pos.mpr h0
  have h4 := Real.sq_sqrt h0.le
  have h5 : √(1 - s ^ 2) ^ 2 * √(1 - s ^ 2) = (1 - s ^ 2) * √(1 - s ^ 2) := by rw [h4]
  simp only [id]
  field_simp
  rw [h4]; ring

theorem sub_image : (fun s : ℝ => s / √(1 - s ^ 2)) '' Ioo 0 1 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact div_pos hs.1 (Real.sqrt_pos.mpr h0)
  · intro hu
    have hu' : 0 < u := hu
    have h1 : 0 < 1 + u ^ 2 := by positivity
    have h2 := Real.sqrt_pos.mpr h1
    refine ⟨u / √(1 + u ^ 2), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one h2]; exact Real.lt_sqrt_of_sq_lt (by linarith)
    · have h3 : 1 - (u / √(1 + u ^ 2)) ^ 2 = (√(1 + u ^ 2))⁻¹ ^ 2 := by
        rw [div_pow, inv_pow, Real.sq_sqrt h1.le]; field_simp; ring
      simp only [h3, Real.sqrt_sq (inv_pos.mpr h2).le]
      field_simp

theorem sub_inj : InjOn (fun s : ℝ => s / √(1 - s ^ 2)) (Ioo 0 1) := by
  intro s hs t ht h
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h2 : s ^ 2 / (1 - s ^ 2) = t ^ 2 / (1 - t ^ 2) := by
    have := congrArg (· ^ 2) h
    simpa only [div_pow, Real.sq_sqrt h0.le, Real.sq_sqrt h1.le] using this
  rw [div_eq_div_iff h0.ne' h1.ne'] at h2
  have h3 : s ^ 2 = t ^ 2 := by linarith
  exact (sq_eq_sq₀ hs.1.le ht.1.le).mp h3

/-- `1/r` as a superposition of Gaussians. -/
theorem inv_eq_gauss {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    ENNReal.ofReal (1 / r) = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal
      (2 * √(p / π) * ((1 - s ^ 2)⁻¹ * (√(1 - s ^ 2))⁻¹) * Real.exp (-(p * s ^ 2 / (1 - s ^ 2) * r ^ 2))) := by
  have hpr : 0 < p * r ^ 2 := by positivity
  have h1 := integral_gaussian_Ioi (p * r ^ 2)
  have h2 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (2 * √(p / π) * Real.exp (-(p * r ^ 2) * u ^ 2)) =
      ENNReal.ofReal (1 / r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (((integrable_exp_neg_mul_sq hpr).integrableOn).const_mul _)
      (Eventually.of_forall fun u => by positivity), integral_const_mul, h1]
    congr 1
    have h3 : √(p / π) * √(π / (p * r ^ 2)) = 1 / r := by
      rw [← Real.sqrt_mul (by positivity), show p / π * (π / (p * r ^ 2)) = (1 / r) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    linear_combination h3
  rw [← h2, ← sub_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun s hs => (sub_deriv hs).hasDerivWithinAt) sub_inj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h4 := Real.sqrt_pos.mpr h0
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_pow, Real.sq_sqrt h0.le,
    show -(p * r ^ 2) * (s ^ 2 / (1 - s ^ 2)) = -(p * s ^ 2 / (1 - s ^ 2) * r ^ 2) by ring]
  congr 1; ring

theorem gauss_shift {b : ℝ} (c : R3) (F : R3 → ℝ) :
    ∫ y : R3, F (y - c) * Real.exp (-b * ‖y - c‖ ^ 2) = ∫ y : R3, F y * Real.exp (-b * ‖y‖ ^ 2) :=
  integral_sub_right_eq_self (fun y : R3 => F y * Real.exp (-b * ‖y‖ ^ 2)) c

/-- Product of two Gaussians. -/
theorem gauss_product {a b : ℝ} (h : 0 < a + b) (y A B : R3) :
    a * ‖y - A‖ ^ 2 + b * ‖y - B‖ ^ 2 =
      (a + b) * ‖y - (a + b)⁻¹ • (a • A + b • B)‖ ^ 2 + a * b / (a + b) * ‖A - B‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp; ring

/-- **Nuclear attraction of a Gaussian with centre `c`.** -/
theorem gauss_attraction {p : ℝ} (hp : 0 < p) (c C : R3) :
    Integrable (fun y : R3 => 1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2)) ∧
    ∫ y : R3, 1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2) = 2 * π / p * boys (p * ‖C - c‖ ^ 2) := by
  have hm1 : Measurable fun y : R3 => 1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2) := by fun_prop
  have h1 : ∫⁻ y : R3, ENNReal.ofReal (1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2)) =
      ENNReal.ofReal (2 * π / p * boys (p * ‖C - c‖ ^ 2)) := by
    have hae : ∀ᵐ y : R3, y ≠ C := by
      have := measure_singleton (μ := (volume : Measure R3)) C
      exact measure_eq_zero_iff_ae_notMem.mp this
    let K : R3 → ℝ → ℝ≥0∞ := fun y s => ENNReal.ofReal (Real.exp (-p * ‖y - c‖ ^ 2)) * ENNReal.ofReal
      (2 * √(p / π) * ((1 - s ^ 2)⁻¹ * (√(1 - s ^ 2))⁻¹) * Real.exp (-(p * s ^ 2 / (1 - s ^ 2) * ‖y - C‖ ^ 2)))
    have e1 : ∫⁻ y : R3, ENNReal.ofReal (1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2)) =
        ∫⁻ y : R3, ∫⁻ s in Ioo (0 : ℝ) 1, K y s := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le, inv_eq_gauss hp
        (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [e1, lintegral_lintegral_swap (by
      refine Measurable.aemeasurable ?_
      have : Measurable fun z : R3 × ℝ => K z.1 z.2 := by
        refine Measurable.mul (by fun_prop) (Measurable.ennreal_ofReal ?_)
        have h3 : Measurable fun z : R3 × ℝ => 1 - z.2 ^ 2 := by fun_prop
        exact (((h3.inv.mul h3.sqrt.inv).const_mul _)).mul
          ((((((measurable_snd.pow_const 2).const_mul p).div h3).mul
            ((measurable_fst.sub_const C).norm.pow_const 2)).neg).exp)
      exact this)]
    have e2 : ∀ s ∈ Ioo (0 : ℝ) 1, ∫⁻ y : R3, K y s =
        ENNReal.ofReal (2 * π / p * Real.exp (-(p * ‖C - c‖ ^ 2 * s ^ 2))) := by
      intro s hs
      have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      let w := p * s ^ 2 / (1 - s ^ 2)
      have hw : 0 < w := by have := hs.1; positivity
      have hpw : p + w = p / (1 - s ^ 2) := by simp only [w]; field_simp; ring
      let P := (p + w)⁻¹ • (p • c + w • C)
      have h4 : ∀ y : R3, K y s = ENNReal.ofReal ((2 * √(p / π) * ((1 - s ^ 2)⁻¹ * (√(1 - s ^ 2))⁻¹) *
          Real.exp (-(p * ‖C - c‖ ^ 2 * s ^ 2))) * Real.exp (-(p + w) * ‖y - P‖ ^ 2)) := fun y => by
        simp only [K]
        have h6 := Real.sqrt_pos.mpr h0
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        have h5 : p * w / (p + w) = p * s ^ 2 := by rw [hpw]; simp only [w]; field_simp
        have h7 := gauss_product (by positivity : 0 < p + w) y c C
        rw [h5, norm_sub_rev c C] at h7
        have h8 : Real.exp (-p * ‖y - c‖ ^ 2) * Real.exp (-(w * ‖y - C‖ ^ 2)) =
            Real.exp (-(p * ‖C - c‖ ^ 2 * s ^ 2)) * Real.exp (-(p + w) * ‖y - P‖ ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
        change Real.exp (-p * ‖y - c‖ ^ 2) * (_ * Real.exp (-(w * ‖y - C‖ ^ 2))) = _
        linear_combination (2 * √(p / π) * ((1 - s ^ 2)⁻¹ * (√(1 - s ^ 2))⁻¹)) * h8
      have h9 : ∫ y : R3, Real.exp (-(p + w) * ‖y - P‖ ^ 2) = π / (p + w) * √(π / (p + w)) :=
        (integral_sub_right_eq_self (fun y : R3 => Real.exp (-(p + w) * ‖y‖ ^ 2)) P).trans
          (gauss_norm (by positivity))
      have h10 : Integrable fun y : R3 => Real.exp (-(p + w) * ‖y - P‖ ^ 2) :=
        integrable_of_integral_pos (by rw [h9]; positivity)
      have h6 := Real.sqrt_pos.mpr h0
      simp only [h4]
      rw [← ofReal_integral_eq_lintegral_ofReal (h10.const_mul _)
        (Eventually.of_forall fun y => by positivity), integral_const_mul, h9, hpw]
      congr 1
      have h11 : √(p / π) * √(π / (p / (1 - s ^ 2))) = √(1 - s ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
      have h12 : π / (p / (1 - s ^ 2)) = π / p * (1 - s ^ 2) := by field_simp
      calc _ = 2 * ((1 - s ^ 2)⁻¹ * (√(1 - s ^ 2))⁻¹) * Real.exp (-(p * ‖C - c‖ ^ 2 * s ^ 2)) *
            (π / (p / (1 - s ^ 2))) * (√(p / π) * √(π / (p / (1 - s ^ 2)))) := by ring
        _ = _ := by rw [h11, h12]; field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioo e2]
    have hc : Continuous fun s : ℝ => 2 * π / p * Real.exp (-(p * ‖C - c‖ ^ 2 * s ^ 2)) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun s => by positivity), integral_const_mul, boys,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h0 : ∀ y : R3, 0 ≤ 1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2) := fun y => by positivity
  have hb : 0 ≤ boys (p * ‖C - c‖ ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => (Real.exp_pos _).le
  refine ⟨⟨hm1.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0), h1]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm1.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal (by positivity)]

theorem boys_zero : boys 0 = 1 := by simp [boys]

/-- A certified lower bound: `F₀(t) ≥ e^(-t) Σ_{k<n} t^k/k! ∫ (1-s²)^k`. -/
theorem boys_ge {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-t) * ∑ k ∈ Finset.range n, t ^ k / k.factorial * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ k ≤ boys t := by
  have h1 : Real.exp (-t) * ∑ k ∈ Finset.range n, t ^ k / k.factorial * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ k =
      ∫ s in (0 : ℝ)..1, Real.exp (-t) * ∑ k ∈ Finset.range n, (t * (1 - s ^ 2)) ^ k / k.factorial := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; rw [mul_pow]; ring
  rw [h1, boys]
  refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  have h2 : 0 ≤ t * (1 - s ^ 2) := mul_nonneg ht (by nlinarith [hs.1, hs.2])
  refine (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg h2 n) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

theorem wallis (k : ℕ) : (2 * k + 3 : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (k + 1) =
    (2 * k + 2 : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ k := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s * (1 - s ^ 2) ^ (k + 1))
      ((2 * k + 3) * (1 - s ^ 2) ^ (k + 1) - (2 * k + 2) * (1 - s ^ 2) ^ k) s := fun s => by
    have h2 := (hasDerivAt_id s).fun_mul ((((hasDerivAt_id s).pow 2).const_sub 1).fun_pow (k + 1))
    refine HasDerivAt.congr_deriv (f := fun s : ℝ => s * (1 - s ^ 2) ^ (k + 1)) h2 ?_
    simp; ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h1 s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  simp at h3
  linarith

theorem wallis_values : (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 0 = 1) ∧ (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 1 = 2 / 3) ∧
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 2 = 8 / 15) ∧ (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 3 = 16 / 35) ∧
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 4 = 128 / 315) ∧ (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 5 = 256 / 693) ∧
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 6 = 1024 / 3003) ∧ (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 7 = 2048 / 6435) ∧
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 8 = 32768 / 109395) ∧
    (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 9 = 65536 / 230945) := by
  have h0 : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 0 = 1 := by simp
  have h1 := wallis 0; have h2 := wallis 1; have h3 := wallis 2; have h4 := wallis 3; have h5 := wallis 4
  have h6 := wallis 5; have h7 := wallis 6; have h8 := wallis 7; have h9 := wallis 8
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  norm_num only at h0
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem boys_one : 0.746 ≤ boys 1 := by
  refine le_trans ?_ (boys_ge zero_le_one 8)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := wallis_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7]
  have h := Real.exp_neg_one_gt_d9
  norm_num [Nat.factorial] at h ⊢
  linarith

theorem boys_four : 0.438 ≤ boys 4 := by
  refine le_trans ?_ (boys_ge zero_le_four 10)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := wallis_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have h : (0.0183156 : ℝ) ≤ Real.exp (-4) := by
    have h1 := Real.exp_neg_one_gt_d9
    have h2 : Real.exp (-4) = Real.exp (-1) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 4)
  norm_num [Nat.factorial] at h ⊢
  linarith

/-! ## Two Gaussians on two nuclei -/

/-- The point of `Config 1` with position `c`. -/
noncomputable def emb (c : R3) : Config 1 := WithLp.toLp 2 fun p => c p.2

theorem norm_sub_emb (c : R3) (x : Config 1) : ‖x - emb c‖ = ‖pos x 0 - c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp [emb, pos]

theorem integral_config_one (F : R3 → ℝ) : ∫ x : Config 1, F (pos x 0) = ∫ y, F y := by
  simpa using integral_pos_prod (N := 1) fun _ => F

theorem integrable_config_one {F : R3 → ℝ} (h : Integrable F) : Integrable fun x : Config 1 => F (pos x 0) := by
  have h1 := (volume_preserving_funUnique (Fin 1) R3).comp (pos_preserving (N := 1))
  exact (h1.integrable_comp h.aestronglyMeasurable).mpr h

/-- `exp(-α|x - c|²)`. -/
noncomputable def gaussC {α : ℝ} (hα : 0 < α) (c : R3) : 𝓢(Config 1, ℂ) :=
  expS (fun x => α * ‖x - emb c‖ ^ 2)
    ((Function.HasTemperateGrowth.const α).mul ((Function.hasTemperateGrowth_norm_sq _).comp
      (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const _))))
    ⟨2 * α, 2 * α * ‖emb c‖ + α, by positivity, fun x => by
      have h1 := norm_sub_norm_le x (emb c)
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      nlinarith [mul_nonneg hα.le (sq_nonneg (‖x - emb c‖ - 1))]⟩

theorem gaussC_apply {α : ℝ} (hα : 0 < α) (c : R3) (x : Config 1) :
    gaussC hα c x = ((Real.exp (-(α * ‖pos x 0 - c‖ ^ 2)) : ℝ) : ℂ) := by
  rw [gaussC, expS_apply, norm_sub_emb]; push_cast; rfl

theorem gaussC_deriv {α : ℝ} (hα : 0 < α) (c : R3) (k : Fin 3) (x : Config 1) :
    ∂_{cb 1 (0, k)} (gaussC hα c) x =
      ((-(2 * α * (pos x 0 - c) k * Real.exp (-(α * ‖pos x 0 - c‖ ^ 2))) : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ => α * ‖x + t • cb 1 (0, k) - emb c‖ ^ 2) (2 * α * (pos x 0 - c) k) 0 := by
    have e : (fun t : ℝ => α * ‖x + t • cb 1 (0, k) - emb c‖ ^ 2) =
        fun t => α * (‖x - emb c‖ ^ 2 + 2 * t * (x - emb c) (0, k) + t ^ 2) := by
      funext t; rw [← norm_line, add_sub_right_comm]
    rw [e]
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ((x - emb c) (0, k))).const_add
      (‖x - emb c‖ ^ 2)).fun_add ((hasDerivAt_id (0 : ℝ)).pow 2)
    refine (h1.const_mul α).congr_deriv ?_
    have : (x - emb c) (0, k) = (pos x 0 - c) k := by simp [emb, pos]
    rw [this]; simp; ring
  have h2 := expS_deriv (u := fun x => α * ‖x - emb c‖ ^ 2) (((Function.HasTemperateGrowth.const α).mul
    ((Function.hasTemperateGrowth_norm_sq _).comp
      (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const _)))))
    ⟨2 * α, 2 * α * ‖emb c‖ + α, by positivity, fun x => by
      have h1 := norm_sub_norm_le x (emb c)
      have h2 := mul_le_mul_of_nonneg_left h1 hα.le
      nlinarith [mul_nonneg hα.le (sq_nonneg (‖x - emb c‖ - 1))]⟩ h1
  refine h2.trans ?_
  change -((2 * α * (pos x 0 - c) k : ℝ) • gaussC hα c x) = _
  rw [gaussC_apply, Complex.real_smul]; push_cast; ring

/-- `γ_c(y) = exp(-p|y - c|²)`. -/
noncomputable def gm (p : ℝ) (c y : R3) : ℝ := Real.exp (-p * ‖y - c‖ ^ 2)

/-- `G = ∫ γ`. -/
noncomputable def gn (p : ℝ) : ℝ := π / p * √(π / p)

theorem gn_pos {p : ℝ} (hp : 0 < p) : 0 < gn p := by unfold gn; positivity

theorem gm_int {p : ℝ} (hp : 0 < p) (c : R3) : Integrable (gm p c) ∧ ∫ y, gm p c y = gn p := by
  have h : ∫ y, gm p c y = gn p :=
    (integral_sub_right_eq_self (fun y : R3 => Real.exp (-p * ‖y‖ ^ 2)) c).trans (gauss_norm hp)
  exact ⟨integrable_of_integral_pos (h ▸ gn_pos hp), h⟩

theorem gm_second {p : ℝ} (hp : 0 < p) (c : R3) : Integrable (fun y => ‖y - c‖ ^ 2 * gm p c y) ∧
    ∫ y, ‖y - c‖ ^ 2 * gm p c y = 3 / (2 * p) * gn p := by
  have hα : 0 < p / 2 := by positivity
  have h1 : ∫ y : R3, ‖y‖ ^ 2 * Real.exp (-p * ‖y‖ ^ 2) = 3 / (2 * p) * gn p := by
    obtain ⟨-, -, k1, -⟩ := trial_kin (u := fun x : Config 1 => p / 2 * ‖x‖ ^ 2)
      ((Function.HasTemperateGrowth.const (p / 2)).mul (Function.hasTemperateGrowth_norm_sq _))
      ⟨2 * (p / 2), p / 2, by positivity, fun x => by nlinarith [mul_nonneg hα.le (sq_nonneg (‖x‖ - 1))]⟩
      (cb 1) (F := fun j x => 2 * (p / 2) * x j) (D := fun _ _ => 2 * (p / 2))
      (fun j => (Function.HasTemperateGrowth.const _).mul (coordN_temperate j)) (fun j x => by
        simp only [norm_line]
        have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x j)).const_add (‖x‖ ^ 2)).fun_add
          ((hasDerivAt_id (0 : ℝ)).pow 2)
        refine (h1.const_mul (p / 2)).congr_deriv ?_
        simp; ring) (fun j x => by
        simp only [coord_line]
        exact (((hasDerivAt_id (0 : ℝ)).const_add (x j)).const_mul (2 * (p / 2))).congr_deriv (by simp))
    have k2 := gaussT_kin (N := 1) hα
    change (kin (toL2 (gaussT 1 hα))).toReal = ∫ x : Config 1, (∑ j, (2 * (p / 2) * x j) ^ 2) *
      ‖gaussT 1 hα x‖ ^ 2 at k1
    have e1 : ∀ x : Config 1, (∑ j, (2 * (p / 2) * x j) ^ 2) * ‖gaussT 1 hα x‖ ^ 2 =
        p ^ 2 * (‖pos x 0‖ ^ 2 * Real.exp (-p * ‖pos x 0‖ ^ 2)) := fun x => by
      simp only [mul_pow, ← Finset.mul_sum, sum_coord_sq, gaussT_sq]
      rw [show ‖x‖ ^ 2 = ‖pos x 0‖ ^ 2 by rw [norm_sq_pos]; simp, show 2 * (p / 2) = p by ring]; ring
    have e2 : ‖toL2 (gaussT 1 hα)‖ ^ 2 = gn p := by
      rw [toL2_norm_sq]
      simp only [gaussT_sq_prod, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      rw [integral_config_one fun y => Real.exp (-(2 * (p / 2)) * ‖y‖ ^ 2), show 2 * (p / 2) = p by ring,
        gauss_norm hp]; rfl
    simp only [e1] at k1
    rw [integral_const_mul, integral_config_one fun y => ‖y‖ ^ 2 * Real.exp (-p * ‖y‖ ^ 2), k2, e2] at k1
    push_cast at k1
    have hp' := hp.ne'
    field_simp at k1 ⊢
    linarith
  have h2 : ∫ y, ‖y - c‖ ^ 2 * gm p c y = 3 / (2 * p) * gn p := (gauss_shift c fun y => ‖y‖ ^ 2).trans h1
  exact ⟨integrable_of_integral_pos (h2 ▸ mul_pos (by positivity) (gn_pos hp)), h2⟩

/-- Overlap `exp(-α|A-B|²/2)`. -/
noncomputable def ovl (α : ℝ) (A B : R3) : ℝ := Real.exp (-(α * ‖A - B‖ ^ 2 / 2))

/-- Midpoint. -/
noncomputable def mid (A B : R3) : R3 := (2 : ℝ)⁻¹ • (A + B)

theorem cross_eq {α : ℝ} (A B y : R3) : Real.exp (-(α * ‖y - A‖ ^ 2)) * Real.exp (-(α * ‖y - B‖ ^ 2)) =
    ovl α A B * gm (2 * α) (mid A B) y := by
  rw [ovl, gm, mid, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

theorem inner_mid (A B y : R3) : ∑ k, (y - A) k * (y - B) k = ‖y - mid A B‖ ^ 2 - ‖A - B‖ ^ 2 / 4 := by
  simp only [mid, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- The trial function: a Gaussian on each nucleus. -/
noncomputable def bondS {α : ℝ} (hα : 0 < α) (A B : R3) : 𝓢(Config 1, ℂ) := gaussC hα A + gaussC hα B

theorem bondS_sq {α : ℝ} (hα : 0 < α) (A B : R3) (x : Config 1) : ‖bondS hα A B x‖ ^ 2 =
    gm (2 * α) A (pos x 0) + gm (2 * α) B (pos x 0) + 2 * ovl α A B * gm (2 * α) (mid A B) (pos x 0) := by
  have e : bondS hα A B x = gaussC hα A x + gaussC hα B x := rfl
  rw [e, gaussC_apply, gaussC_apply, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_assoc, ← cross_eq]
  have h : ∀ c : R3, gm (2 * α) c (pos x 0) = Real.exp (-(α * ‖pos x 0 - c‖ ^ 2)) ^ 2 := fun c => by
    rw [gm, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h, h]; ring

theorem bondS_norm {α : ℝ} (hα : 0 < α) (A B : R3) :
    ‖toL2 (bondS hα A B)‖ ^ 2 = 2 * (1 + ovl α A B) * gn (2 * α) := by
  have hp : 0 < 2 * α := by positivity
  rw [toL2_norm_sq]
  simp only [bondS_sq]
  rw [integral_config_one fun y => gm (2 * α) A y + gm (2 * α) B y + 2 * ovl α A B * gm (2 * α) (mid A B) y]
  have i1 : Integrable fun y => gm (2 * α) A y + gm (2 * α) B y := (gm_int hp A).1.add (gm_int hp B).1
  rw [integral_add i1 ((gm_int hp _).1.const_mul _), integral_add (gm_int hp A).1 (gm_int hp B).1,
    integral_const_mul, (gm_int hp A).2, (gm_int hp B).2, (gm_int hp _).2]
  ring

theorem bondS_kin {α : ℝ} (hα : 0 < α) (A B : R3) : (kin (toL2 (bondS hα A B))).toReal =
    (6 * α + ovl α A B * (6 * α - 2 * α ^ 2 * ‖A - B‖ ^ 2)) * gn (2 * α) := by
  have hp : 0 < 2 * α := by positivity
  rw [kin_schwartz (cb 1), ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    real_inner_self_nonneg), ← integral_finsetSum _ fun j _ => integrable_inner _ _]
  have e : ∀ x : Config 1, ∑ j, ⟪∂_{cb 1 j} (bondS hα A B) x, ∂_{cb 1 j} (bondS hα A B) x⟫_ℝ =
      4 * α ^ 2 * (‖pos x 0 - A‖ ^ 2 * gm (2 * α) A (pos x 0) + ‖pos x 0 - B‖ ^ 2 * gm (2 * α) B (pos x 0) +
        2 * ovl α A B * (‖pos x 0 - mid A B‖ ^ 2 * gm (2 * α) (mid A B) (pos x 0)) -
        ovl α A B * ‖A - B‖ ^ 2 / 2 * gm (2 * α) (mid A B) (pos x 0)) := fun x => by
    have h1 : ∀ k : Fin 3, ⟪∂_{cb 1 (0, k)} (bondS hα A B) x, ∂_{cb 1 (0, k)} (bondS hα A B) x⟫_ℝ =
        4 * α ^ 2 * ((pos x 0 - A) k ^ 2 * Real.exp (-(α * ‖pos x 0 - A‖ ^ 2)) ^ 2 +
          (pos x 0 - B) k ^ 2 * Real.exp (-(α * ‖pos x 0 - B‖ ^ 2)) ^ 2 +
          2 * ((pos x 0 - A) k * (pos x 0 - B) k) *
            (Real.exp (-(α * ‖pos x 0 - A‖ ^ 2)) * Real.exp (-(α * ‖pos x 0 - B‖ ^ 2)))) := fun k => by
      have h2 : ∂_{cb 1 (0, k)} (bondS hα A B) x =
          ∂_{cb 1 (0, k)} (gaussC hα A) x + ∂_{cb 1 (0, k)} (gaussC hα B) x := by
        rw [bondS, LineDeriv.lineDerivOp_add]; rfl
      rw [real_inner_self_eq_norm_sq, h2, gaussC_deriv, gaussC_deriv, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    have h : ∀ c : R3, gm (2 * α) c (pos x 0) = Real.exp (-(α * ‖pos x 0 - c‖ ^ 2)) ^ 2 := fun c => by
      rw [gm, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h3 : ∀ c : R3, ∑ k, (pos x 0 - c) k ^ 2 = ‖pos x 0 - c‖ ^ 2 := fun c => by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    simp only [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, h3, inner_mid, h A, h B, cross_eq]
    ring
  simp only [e]
  rw [integral_config_one fun y => 4 * α ^ 2 * (‖y - A‖ ^ 2 * gm (2 * α) A y + ‖y - B‖ ^ 2 * gm (2 * α) B y +
        2 * ovl α A B * (‖y - mid A B‖ ^ 2 * gm (2 * α) (mid A B) y) -
        ovl α A B * ‖A - B‖ ^ 2 / 2 * gm (2 * α) (mid A B) y)]
  have a := gm_second hp A
  have b := gm_second hp B
  have m := gm_second hp (mid A B)
  have n := gm_int hp (mid A B)
  have i1 : Integrable fun y => ‖y - A‖ ^ 2 * gm (2 * α) A y + ‖y - B‖ ^ 2 * gm (2 * α) B y := a.1.add b.1
  have i2 : Integrable fun y => ‖y - A‖ ^ 2 * gm (2 * α) A y + ‖y - B‖ ^ 2 * gm (2 * α) B y +
        2 * ovl α A B * (‖y - mid A B‖ ^ 2 * gm (2 * α) (mid A B) y) := i1.add (m.1.const_mul _)
  rw [integral_const_mul, integral_sub i2 (n.1.const_mul _), integral_add i1 (m.1.const_mul _),
    integral_add a.1 b.1, integral_const_mul, integral_const_mul, a.2, b.2, m.2, n.2]
  field_simp; ring

theorem gm_attr {p : ℝ} (hp : 0 < p) (c C : R3) :
    Integrable (fun x : Config 1 => 1 / ‖pos x 0 - C‖ * gm p c (pos x 0)) ∧
    ∫ x : Config 1, 1 / ‖pos x 0 - C‖ * gm p c (pos x 0) = 2 * π / p * boys (p * ‖C - c‖ ^ 2) := by
  have h := gauss_attraction hp c C
  have e : (fun y : R3 => 1 / ‖y - C‖ * Real.exp (-p * ‖y - c‖ ^ 2)) = fun y => 1 / ‖y - C‖ * gm p c y := rfl
  rw [e] at h
  generalize hF : (fun y : R3 => 1 / ‖y - C‖ * gm p c y) = F at h
  have h1 : ∀ x : Config 1, 1 / ‖pos x 0 - C‖ * gm p c (pos x 0) = F (pos x 0) := fun x => by rw [← hF]
  simp only [h1]
  exact ⟨integrable_config_one h.1, (integral_config_one F).trans h.2⟩

/-- Attraction to a nucleus at `C`. -/
theorem bondS_attr {α : ℝ} (hα : 0 < α) (A B C : R3) :
    Integrable (fun x : Config 1 => 1 / ‖pos x 0 - C‖ * ‖bondS hα A B x‖ ^ 2) ∧
    ∫ x : Config 1, 1 / ‖pos x 0 - C‖ * ‖bondS hα A B x‖ ^ 2 =
      π / α * (boys (2 * α * ‖C - A‖ ^ 2) + boys (2 * α * ‖C - B‖ ^ 2) +
        2 * ovl α A B * boys (2 * α * ‖C - mid A B‖ ^ 2)) := by
  have hp : 0 < 2 * α := by positivity
  have t := fun c => gm_attr hp c C
  have e : ∀ x : Config 1, 1 / ‖pos x 0 - C‖ * ‖bondS hα A B x‖ ^ 2 =
      1 / ‖pos x 0 - C‖ * gm (2 * α) A (pos x 0) + 1 / ‖pos x 0 - C‖ * gm (2 * α) B (pos x 0) +
      2 * ovl α A B * (1 / ‖pos x 0 - C‖ * gm (2 * α) (mid A B) (pos x 0)) := fun x => by
    rw [bondS_sq]; ring
  have i1 : Integrable fun x : Config 1 => 1 / ‖pos x 0 - C‖ * gm (2 * α) A (pos x 0) +
      1 / ‖pos x 0 - C‖ * gm (2 * α) B (pos x 0) := (t A).1.add (t B).1
  simp only [e]
  refine ⟨i1.add ((t _).1.const_mul _), ?_⟩
  rw [integral_add i1 ((t _).1.const_mul _), integral_add (t A).1 (t B).1, integral_const_mul, (t A).2, (t B).2,
    (t _).2]
  field_simp

/-! ## The hydrogen molecular ion -/

/-- One electron and two protons. -/
noncomputable def h2plus (A B : R3) : ℝ := groundEnergy (molecularHamiltonian 1 (fun _ : Fin 2 => 1) ![A, B] 0)

theorem h2plus_ge (A B : R3) : -1 ≤ h2plus A B := by
  refine le_groundEnergy fun u => ?_
  have h := molecular_ge (N := 1) (fun _ : Fin 2 => zero_le_one) ![A, B] le_rfl u
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h ⊢; exact h

/-- Energy of the two-centre Gaussian. -/
theorem h2plus_le {α e : ℝ} (hα : 0 < α) (A B : R3)
    (h : (6 * α + ovl α A B * (6 * α - 2 * α ^ 2 * ‖A - B‖ ^ 2)) * gn (2 * α) -
      2 * (π / α * (1 + boys (2 * α * ‖A - B‖ ^ 2) + 2 * ovl α A B * boys (α * ‖A - B‖ ^ 2 / 2))) ≤
      e * (2 * (1 + ovl α A B) * gn (2 * α))) : h2plus A B ≤ e := by
  refine groundEnergy_le_schwartz _ _ _ (f := bondS hα A B) (fun h0 => ?_) ?_
  · have h1 := bondS_norm hα A B
    rw [h0, norm_zero] at h1
    have h2 := gn_pos (p := 2 * α) (by positivity)
    have h3 : 0 < ovl α A B := Real.exp_pos _
    have : 0 < 2 * (1 + ovl α A B) * gn (2 * α) := by positivity
    rw [← h1] at this; norm_num at this
  · have a := bondS_attr hα A B A
    have b := bondS_attr hα A B B
    have hA : ‖A - mid A B‖ = ‖A - B‖ / 2 := by
      rw [mid, show A - (2 : ℝ)⁻¹ • (A + B) = (2 : ℝ)⁻¹ • (A - B) by module, norm_smul]; norm_num; ring
    have hB : ‖B - mid A B‖ = ‖A - B‖ / 2 := by
      rw [mid, show B - (2 : ℝ)⁻¹ • (A + B) = -((2 : ℝ)⁻¹ • (A - B)) by module, norm_neg, norm_smul]
      norm_num; ring
    have hv : vint (fullPot 0 (nuclear (fun _ : Fin 2 => 1) ![A, B])) (toL2 (bondS hα A B)) =
        -((∫ x : Config 1, 1 / ‖pos x 0 - A‖ * ‖bondS hα A B x‖ ^ 2) +
          ∫ x : Config 1, 1 / ‖pos x 0 - B‖ * ‖bondS hα A B x‖ ^ 2) := by
      rw [vint_toL2, ← integral_add a.1 b.1, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [fullPot_eq, attraction, repulsion, zero_mul, zero_sub, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hv, a.2, b.2, bondS_kin, bondS_norm, hA, hB, norm_sub_rev B A, sub_self, sub_self, norm_zero]
    refine le_trans (le_of_eq ?_) h
    rw [show 2 * α * (0 : ℝ) ^ 2 = 0 by ring, boys_zero,
      show 2 * α * (‖A - B‖ / 2) ^ 2 = α * ‖A - B‖ ^ 2 / 2 by ring]
    ring

/-- **Certified interval for H₂⁺** with the protons at distance `4` (that is 2 Bohr radii, 1.06 Å). -/
theorem h2plus_interval {A B : R3} (h : ‖A - B‖ = 4) : -1 ≤ h2plus A B ∧ h2plus A B ≤ -0.51 := by
  refine ⟨h2plus_ge A B, h2plus_le (α := 1 / 8) (by norm_num) A B ?_⟩
  have hs : ovl (1 / 8) A B = Real.exp (-1) := by rw [ovl, h]; norm_num
  have hg : gn (2 * (1 / 8)) = 8 * π * √π := by
    rw [gn, show π / (2 * (1 / 8)) = 2 ^ 2 * π by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]; ring
  rw [hs, hg, h, show (2 : ℝ) * (1 / 8) * 4 ^ 2 = 4 by norm_num, show (1 / 8 : ℝ) * 4 ^ 2 / 2 = 1 by norm_num]
  have h1 := boys_one
  have h4 := boys_four
  have s1 := Real.exp_neg_one_gt_d9
  have s2 := Real.exp_neg_one_lt_d9
  have hp : √π ≤ 1.77247 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d4]⟩
  have hp0 := Real.sqrt_nonneg π
  set s := Real.exp (-1)
  have h5 : 0.367879 * 0.746 ≤ s * boys 1 := mul_le_mul (by linarith) h1 (by norm_num) (by linarith)
  have h6 : (1.77 + 1.27 * s) * √π ≤ (1.77 + 1.27 * 0.36788) * 1.77247 :=
    mul_le_mul (by linarith) hp hp0 (by norm_num)
  have h7 : (1.77 + 1.27 * s) * √π ≤ 2 * (1 + boys 4 + 2 * (s * boys 1)) := by norm_num at *; linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 8 * π)
  norm_num at h8 ⊢
  linarith

/-- **The chemical bond of H₂⁺**: at this distance the electronic energy plus the repulsion `1/|A-B|` of
the protons is below the energy of a hydrogen atom and a proton far apart. -/
theorem h2plus_bond {A B : R3} (h : ‖A - B‖ = 4) :
    h2plus A B + 1 / ‖A - B‖ < groundEnergy (molecularHamiltonian 1 (fun _ : Fin 1 => 1) (fun _ => A) 0) := by
  rw [hydrogen_ground one_pos, h]
  have := (h2plus_interval h).2
  norm_num at this ⊢; linarith

end PhysChem.Quantum
