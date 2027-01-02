import PhysChem.HohenbergKohn

/-!
# The sharp Coulomb inequality, and a lower bound for every molecule

In the units of `molecularHamiltonian` (`H = -Δ - Σ Z/r + g Σ 1/r₁₂`), for nuclear charges `Z_k ≥ 0`:

`Σ_i Σ_k ∫ Z_k / |x_i - R_k| |f|² ≤ ⟪f, -Δ f⟫ + N (Σ_k Z_k)² / 4 · ‖f‖²`.

With one electron and one nucleus this is sharp (`Hydrogen`). Hence every molecule with repulsion
`g ≥ 0` has energy at least `-N (Σ_k Z_k)² / 4`, wherever the nuclei are.

Proof: `0 ≤ ∫ |∇f + F f|²` with `F_i = Σ_k (Z_k / 2) (x_i - R_k) / |x_i - R_k|`, regularised at the
nuclei, and integration by parts.
-/

namespace PhysChem.Quantum

open MeasureTheory FourierTransform Filter Topology Set
open scoped SchwartzMap LineDeriv InnerProductSpace Laplacian Real ENNReal NNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Completing the square with a vector field -/

/-- `∫ |∂f + F f|² = ∫ |∂f|² - ∫ (∂F - F²) |f|²`. -/
theorem field_identity {F D : E → ℝ} {e : E} (hF : F.HasTemperateGrowth)
    (hD : ∀ x, HasDerivAt (fun t : ℝ => F (x + t • e)) (D x) 0) (f : 𝓢(E, ℂ)) :
    Integrable (fun x => D x * ‖f x‖ ^ 2) ∧ Integrable (fun x => F x ^ 2 * ‖f x‖ ^ 2) ∧
    ∫ x, ‖∂_{e} f x + F x • f x‖ ^ 2 =
      (∫ x, ⟪∂_{e} f x, ∂_{e} f x⟫_ℝ) - (∫ x, D x * ‖f x‖ ^ 2) + ∫ x, F x ^ 2 * ‖f x‖ ^ 2 := by
  let g : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ F f
  have hg : ∀ x, g x = F x • f x := fun x => SchwartzMap.smulLeftCLM_apply_apply hF f x
  have hq : ∀ x, ⟪∂_{e} g x, f x⟫_ℝ - ⟪g x, ∂_{e} f x⟫_ℝ = D x * ‖f x‖ ^ 2 := by
    intro x
    have h3 : ∂_{e} g x = F x • ∂_{e} f x + D x • f x := by
      have h1 : HasDerivAt (fun t : ℝ => f (x + t • e)) (∂_{e} f x) 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact (SchwartzMap.hasFDerivAt f x).hasLineDerivAt e
      have h2 : HasDerivAt (fun t : ℝ => g (x + t • e)) (∂_{e} g x) 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact (SchwartzMap.hasFDerivAt g x).hasLineDerivAt e
      have h4 := (hD x).fun_smul h1
      simp only [hg] at h2
      have h5 := h2.unique h4
      simpa using h5
    rw [h3, hg, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (f x) (∂_{e} f x)]
    ring
  have hgg : ∀ x, ⟪g x, g x⟫_ℝ = F x ^ 2 * ‖f x‖ ^ 2 := fun x => by
    rw [hg, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have i1 : Integrable fun x => D x * ‖f x‖ ^ 2 :=
    ((integrable_inner (∂_{e} g) f).sub (integrable_inner g (∂_{e} f))).congr (Eventually.of_forall hq)
  have i2 : Integrable fun x => F x ^ 2 * ‖f x‖ ^ 2 :=
    (integrable_inner g g).congr (Eventually.of_forall hgg)
  refine ⟨i1, i2, ?_⟩
  have h1 : ∫ x, D x * ‖f x‖ ^ 2 = -2 * ∫ x, ⟪g x, ∂_{e} f x⟫_ℝ := by
    simp only [← hq]
    rw [integral_sub (integrable_inner _ _) (integrable_inner _ _)]
    linarith [integral_inner_deriv g f e]
  have h2 : ∀ x, ‖∂_{e} f x + F x • f x‖ ^ 2 =
      ⟪∂_{e} f x, ∂_{e} f x⟫_ℝ + 2 * ⟪g x, ∂_{e} f x⟫_ℝ + F x ^ 2 * ‖f x‖ ^ 2 := fun x => by
    rw [← hg, norm_add_sq_real, real_inner_self_eq_norm_sq, ← hgg, real_inner_self_eq_norm_sq,
      real_inner_comm]
  simp only [h2]
  have i3 : Integrable fun x => 2 * ⟪g x, ∂_{e} f x⟫_ℝ := (integrable_inner _ _).const_mul _
  have i4 : Integrable fun x => ⟪∂_{e} f x, ∂_{e} f x⟫_ℝ + 2 * ⟪g x, ∂_{e} f x⟫_ℝ :=
    (integrable_inner _ _).add i3
  rw [integral_add i4 i2, integral_add (integrable_inner _ _) i3,
    integral_const_mul, h1]
  ring

/-- `kin` on Schwartz functions, in an orthonormal basis. -/
theorem kin_schwartz {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : 𝓢(E, ℂ)) :
    kin (toL2 f) = ENNReal.ofReal (∑ j, ∫ x, ⟪∂_{b j} f x, ∂_{b j} f x⟫_ℝ) := by
  have hm : toL2 f ∈ (freeHamiltonian E).domain := ⟨-toL2 (Δ f), by
    rw [distr_neg, distr_toL2, distr_toL2, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]⟩
  refine (kin_domain ⟨toL2 f, hm⟩).trans ?_
  rw [kinetic_schwartz f ⟨toL2 f, hm⟩ rfl]
  congr 1
  have e : ∀ x, ⟪f x, Δ f x⟫_ℝ = ∑ i, ⟪f x, ∂_{b i} (∂_{b i} f) x⟫_ℝ := by
    intro x
    rw [SchwartzMap.laplacian_eq_sum b, _root_.sum_apply, inner_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_inner _ _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_inner_deriv, neg_neg]

/-- A form inequality for Schwartz functions extends to all of `L²`. -/
theorem form_ineq_of_schwartz {w : E → ℝ≥0∞} (hw : Measurable w) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ φ : 𝓢(E, ℂ), wint w (toL2 φ) ≤ kin (toL2 φ) + c * ‖toL2 φ‖ₑ ^ 2) (f : L2 E) :
    wint w f ≤ kin f + c * ‖f‖ₑ ^ 2 := by
  have hJ : ∀ z : L2 E, wint w (J z) ≤ kin (J z) + c * ‖J z‖ₑ ^ 2 := by
    have hk : Continuous fun z : L2 E => kin (J z) + c * ‖J z‖ₑ ^ 2 := by
      have e : ∀ z : L2 E, kin (J z) = ENNReal.ofReal (⟪J z, (c₀ : ℂ) • (z - J z)⟫_ℂ).re := fun z => by
        rw [← free_J]; exact kin_domain ⟨J z, J_mem z⟩
      have h1 := J_continuous (E := E)
      have h2 : Continuous fun z : L2 E => (c₀ : ℂ) • (z - J z) := (continuous_id'.sub h1).const_smul (c₀ : ℂ)
      simp only [e]
      exact (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp (h1.inner h2))).add
        (ENNReal.continuous_const_mul hc |>.comp ((ENNReal.continuous_pow 2).comp h1.eNorm))
    intro z
    obtain ⟨z', hz', hlim⟩ := mem_closure_iff_seq_limit.mp
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top z)
    refine le_of_forall_gt fun b hb => ?_
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    refine lt_of_le_of_lt ((wint_closed hw b').mem_of_tendsto ((J_continuous.tendsto z).comp hlim) ?_) hb2
    filter_upwards [((hk.tendsto z).comp hlim).eventually_lt_const hb1] with n hn
    obtain ⟨φ, hφ⟩ := hz' n
    obtain ⟨ψ, hψ⟩ := J_schwartz φ
    have e : J (z' n) = toL2 ψ := by rw [← hψ, ← hφ]; rfl
    simp only [Function.comp_apply, e] at hn ⊢
    exact (h ψ).trans hn.le
  refine (wint_closed hw _).mem_of_tendsto (low_tendsto f) (Eventually.of_forall fun n => ?_)
  obtain ⟨z, hz⟩ := exists_J ⟨low n f, low_mem n f⟩
  have e : low n f = J z := congrArg Subtype.val hz
  have h1 := hJ z
  rw [← e] at h1
  refine h1.trans (add_le_add (kin_low_le n f) (mul_le_mul_right ?_ _))
  rw [← ofReal_norm_sq', ← ofReal_norm_sq']
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_low_le n f) 2)

end General

variable {N M q : ℕ}

/-! ## The regularised direction field of one electron and one nucleus -/

/-- The basis of configuration space. -/
noncomputable def cb (N : ℕ) : OrthonormalBasis (Fin N × Fin 3) ℝ (Config N) :=
  EuclideanSpace.basisFun _ ℝ

/-- `(|x_i - R|² + ε)^(-1/2)`. -/
noncomputable def qi (ε : ℝ) (i : Fin N) (R : R3) (x : Config N) : ℝ := (√(‖pos x i - R‖ ^ 2 + ε))⁻¹

theorem qi_pos {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) : 0 < qi ε i R x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem qi_sq {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    (‖pos x i - R‖ ^ 2 + ε) * qi ε i R x ^ 2 = 1 := by
  rw [qi, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

theorem norm_mul_qi_le {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    ‖pos x i - R‖ * qi ε i R x ≤ 1 := by
  have h := qi_sq hε i R x
  have hp := qi_pos hε i R x
  refine le_of_sq_le_sq ?_ zero_le_one
  nlinarith [mul_pos hε (pow_pos hp 2)]

/-- `pos x i` as a linear map. -/
noncomputable def posL (i : Fin N) : Config N →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => pos x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem posL_apply (i : Fin N) (x : Config N) : posL i x = pos x i := rfl

theorem diff_temperate (i : Fin N) (R : R3) : (fun x : Config N => pos x i - R).HasTemperateGrowth :=
  (posL i).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const R)

theorem qi_temperate {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) : (qi ε i R).HasTemperateGrowth := by
  have h1 : (fun x : Config N => (1 + ‖(√ε)⁻¹ • (pos x i - R)‖ ^ 2) ^ (-(1 / 2) : ℝ)).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow R3 (-(1 / 2))).comp
      ((Function.HasTemperateGrowth.const (√ε)⁻¹).smul (diff_temperate i R))
  have h2 : qi ε i R = fun x => (√ε)⁻¹ * (1 + ‖(√ε)⁻¹ • (pos x i - R)‖ ^ 2) ^ (-(1 / 2) : ℝ) := by
    funext x
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hε.le, qi,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hε.le]
    congr 3
    field_simp; ring
  rw [h2]
  exact (Function.HasTemperateGrowth.const _).mul h1

/-- `(x_i - R)_c / (|x_i - R|² + ε)^(1/2)`. -/
noncomputable def dir (ε : ℝ) (i : Fin N) (R : R3) (c : Fin 3) (x : Config N) : ℝ :=
  (pos x i - R) c * qi ε i R x

theorem dir_temperate {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (c : Fin 3) :
    (dir ε i R c).HasTemperateGrowth :=
  ((EuclideanSpace.proj c : R3 →L[ℝ] ℝ).hasTemperateGrowth.comp (diff_temperate i R)).mul
    (qi_temperate hε i R)

theorem pos_line (x : Config N) (t : ℝ) (i : Fin N) (c : Fin 3) :
    pos (x + t • cb N (i, c)) i = pos x i + t • EuclideanSpace.single c 1 := by
  ext k
  by_cases h : k = c
  · subst h; simp [pos, cb]
  · simp [pos, cb, h, Ne.symm h]

theorem pos_line_ne (x : Config N) (t : ℝ) {i j : Fin N} (h : j ≠ i) (c : Fin 3) :
    pos (x + t • cb N (i, c)) j = pos x j := by
  ext k; simp [pos, cb, h]

/-- Derivative of the regularised inverse distance. -/
theorem qi_deriv {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (c : Fin 3) (x : Config N) :
    HasDerivAt (fun t : ℝ => qi ε i R (x + t • cb N (i, c)))
      (-((pos x i - R) c * qi ε i R x ^ 3)) 0 := by
  have h0 : 0 < ‖pos x i - R‖ ^ 2 + ε := by positivity
  have h1 : HasDerivAt (fun t : ℝ => ‖pos x i - R‖ ^ 2 + ε + 2 * t * (pos x i - R) c + t ^ 2)
      (2 * (pos x i - R) c) 0 := by
    have a1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ((pos x i - R) c)).const_add
      (‖pos x i - R‖ ^ 2 + ε)
    have := a1.fun_add ((hasDerivAt_id (0 : ℝ)).pow 2)
    refine HasDerivAt.congr_deriv (f := fun t : ℝ =>
      ‖pos x i - R‖ ^ 2 + ε + 2 * t * (pos x i - R) c + t ^ 2) this ?_
    simp
  have e : (fun t : ℝ => qi ε i R (x + t • cb N (i, c))) =
      fun t => (√(‖pos x i - R‖ ^ 2 + ε + 2 * t * (pos x i - R) c + t ^ 2))⁻¹ := by
    funext t
    rw [qi, pos_line, show pos x i + t • EuclideanSpace.single c (1 : ℝ) - R =
      (pos x i - R) + t • EuclideanSpace.single c (1 : ℝ) by abel, norm_add_sq_real,
      real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul, PiLp.norm_single]
    congr 2
    simp [sq_abs]; ring
  rw [e]
  have h2 := (h1.sqrt (by simpa using h0.ne')).fun_inv (by simpa using (Real.sqrt_pos.mpr h0).ne')
  refine h2.congr_deriv ?_
  have hs := Real.sqrt_pos.mpr h0
  simp only [qi, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp

theorem dir_deriv {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (c : Fin 3) (x : Config N) :
    HasDerivAt (fun t : ℝ => dir ε i R c (x + t • cb N (i, c)))
      (qi ε i R x - (pos x i - R) c ^ 2 * qi ε i R x ^ 3) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (pos (x + t • cb N (i, c)) i - R) c) 1 0 := by
    have e : (fun t : ℝ => (pos (x + t • cb N (i, c)) i - R) c) = fun t => (pos x i - R) c + t := by
      funext t; rw [pos_line]; simp; ring
    rw [e]; exact (hasDerivAt_id (0 : ℝ)).const_add _
  have h2 := h1.fun_mul (qi_deriv hε i R c x)
  refine HasDerivAt.congr_deriv (f := fun t : ℝ => dir ε i R c (x + t • cb N (i, c))) h2 ?_
  simp; ring

/-- `div ((x - R)/s) = 2/s + ε/s³`. -/
theorem sum_dir_deriv {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    ∑ c, (qi ε i R x - (pos x i - R) c ^ 2 * qi ε i R x ^ 3) =
      2 * qi ε i R x + ε * qi ε i R x ^ 3 := by
  have h1 : ∑ c, (pos x i - R) c ^ 2 = ‖pos x i - R‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
  have := qi_sq hε i R x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linear_combination (-qi ε i R x) * this

/-! ## The inequality -/

/-- Attraction `Σ_i Σ_k Z_k / |x_i - R_k|`. -/
noncomputable def attraction (Z : Fin M → ℝ) (R : Fin M → R3) (x : Config N) : ℝ :=
  ∑ i, ∑ k, Z k / ‖pos x i - R k‖

theorem attraction_meas (Z : Fin M → ℝ) (R : Fin M → R3) : Measurable (attraction (N := N) Z R) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    ((pos_meas i).sub measurable_const).norm.const_div (Z k)

/-- The field `Σ_k (Z_k/2) (x_i - R_k)/s_k`. -/
noncomputable def nucField (ε : ℝ) (Z : Fin M → ℝ) (R : Fin M → R3) (j : Fin N × Fin 3) (x : Config N) : ℝ :=
  ∑ k, Z k / 2 * dir ε j.1 (R k) j.2 x

theorem nucField_sq_le {ε : ℝ} (hε : 0 < ε) {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3)
    (i : Fin N) (x : Config N) : ∑ c, nucField ε Z R (i, c) x ^ 2 ≤ (∑ k, Z k) ^ 2 / 4 := by
  let w : R3 := ∑ k, (Z k / 2 * qi ε i (R k) x) • (pos x i - R k)
  have h1 : ∀ c, nucField ε Z R (i, c) x = w c := fun c => by
    simp only [nucField, w, dir, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ‖w‖ ≤ (∑ k, Z k) / 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3 := norm_mul_qi_le hε i (R k) x
    have h4 := (qi_pos hε i (R k) x).le
    have h5 := hZ k
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have h3 : ∑ c, w c ^ 2 = ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [h1, h3]
  have := pow_le_pow_left₀ (norm_nonneg w) h2 2
  linarith [show ((∑ k, Z k) / 2) ^ 2 = (∑ k, Z k) ^ 2 / 4 by ring]

theorem coulomb_schwartz_reg {ε : ℝ} (hε : 0 < ε) {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3)
    (f : 𝓢(Config N, ℂ)) :
    Integrable (fun x => (∑ i, ∑ k, Z k * (2 * qi ε i (R k) x + ε * qi ε i (R k) x ^ 3) / 2) * ‖f x‖ ^ 2) ∧
    ∫ x, (∑ i, ∑ k, Z k * (2 * qi ε i (R k) x + ε * qi ε i (R k) x ^ 3) / 2) * ‖f x‖ ^ 2 ≤
      (∑ j, ∫ x, ⟪∂_{cb N j} f x, ∂_{cb N j} f x⟫_ℝ) + N * (∑ k, Z k) ^ 2 / 4 * ∫ x, ‖f x‖ ^ 2 := by
  let D : Fin N × Fin 3 → Config N → ℝ := fun j x =>
    ∑ k, Z k / 2 * (qi ε j.1 (R k) x - (pos x j.1 - R k) j.2 ^ 2 * qi ε j.1 (R k) x ^ 3)
  have hF : ∀ j, (nucField (N := N) ε Z R j).HasTemperateGrowth := fun j =>
    Function.HasTemperateGrowth.sum fun k _ =>
      (Function.HasTemperateGrowth.const _).mul (dir_temperate hε j.1 (R k) j.2)
  have hD : ∀ j x, HasDerivAt (fun t : ℝ => nucField ε Z R j (x + t • cb N j)) (D j x) 0 := fun j x =>
    HasDerivAt.fun_sum fun k _ => (dir_deriv hε j.1 (R k) j.2 x).const_mul (Z k / 2)
  choose i1 i2 hid using fun j => field_identity (hF j) (hD j) f
  have hff : Integrable fun x => ‖f x‖ ^ 2 :=
    (integrable_inner f f).congr (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
  have hDs : ∀ x, ∑ j, D j x = ∑ i, ∑ k, Z k * (2 * qi ε i (R k) x + ε * qi ε i (R k) x ^ 3) / 2 := by
    intro x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_dir_deriv hε]; ring
  have i3 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i1 j
  have i4 : Integrable fun x => (∑ j, nucField ε Z R j x ^ 2) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i2 j
  simp only [← hDs]
  refine ⟨i3, ?_⟩
  have h1 : ∫ x, (∑ j, D j x) * ‖f x‖ ^ 2 = ∑ j, ∫ x, D j x * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i1 j
  have h2 : ∫ x, (∑ j, nucField ε Z R j x ^ 2) * ‖f x‖ ^ 2 =
      ∑ j, ∫ x, nucField ε Z R j x ^ 2 * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i2 j
  have h3 : ∫ x, (∑ j, nucField ε Z R j x ^ 2) * ‖f x‖ ^ 2 ≤
      N * (∑ k, Z k) ^ 2 / 4 * ∫ x, ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono i4 (hff.const_mul _) fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _ => nucField_sq_le hε hZ R i x).trans_eq ?_
    simp; ring
  have h4 : 0 ≤ ∑ j, ∫ x, ‖∂_{cb N j} f x + nucField ε Z R j x • f x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
  rw [h1]; linarith

/-- `r/(r² + ε) ≤ 1/√(r² + ε)`, and the left side tends to `1/r` also at `r = 0` (where Lean has
`1/0 = 0`). -/
theorem approx_le {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    ‖pos x i - R‖ / (‖pos x i - R‖ ^ 2 + ε) ≤ qi ε i R x := by
  have h1 := norm_mul_qi_le hε i R x
  have h2 := qi_pos hε i R x
  have h3 : ‖pos x i - R‖ / (‖pos x i - R‖ ^ 2 + ε) = (‖pos x i - R‖ * qi ε i R x) * qi ε i R x := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-‖pos x i - R‖) * qi_sq hε i R x
  rw [h3]; nlinarith

/-- **The Coulomb inequality.** -/
theorem coulomb_ineq {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3) (f : L2 (Config N)) :
    wint (fun x => ENNReal.ofReal (attraction Z R x)) f ≤
      kin f + ENNReal.ofReal (N * (∑ k, Z k) ^ 2 / 4) * ‖f‖ₑ ^ 2 := by
  refine form_ineq_of_schwartz (attraction_meas Z R).ennreal_ofReal ENNReal.ofReal_ne_top (fun φ => ?_) f
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A : ℕ → Config N → ℝ := fun n x =>
    ∑ i, ∑ k, Z k * (‖pos x i - R k‖ / (‖pos x i - R k‖ ^ 2 + ε n))
  have hAm : ∀ n, Measurable (A n) := fun n =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (((pos_meas i).sub measurable_const).norm.div
        ((((pos_meas i).sub measurable_const).norm.pow_const 2).add_const _)).const_mul _
  have hpt : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (attraction Z R x)) := fun x =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => by
      rw [div_eq_mul_inv]
      refine Tendsto.const_mul _ ?_
      by_cases h : ‖pos x i - R k‖ = 0
      · simp [h]
      · have h1 : Tendsto (fun n => ‖pos x i - R k‖ ^ 2 + ε n) atTop (𝓝 (‖pos x i - R k‖ ^ 2)) := by
          simpa using tendsto_const_nhds.add hlim
        have h2 := (tendsto_const_nhds (x := ‖pos x i - R k‖)).div h1 (pow_ne_zero 2 h)
        have e : ‖pos x i - R k‖ / ‖pos x i - R k‖ ^ 2 = ‖pos x i - R k‖⁻¹ := by field_simp
        rw [e] at h2; exact h2
  have hff : ∫ x, ‖φ x‖ ^ 2 = ‖toL2 φ‖ ^ 2 := by
    rw [norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [toL2_coe φ] with x hx
    rw [hx]
  have hbound : ∀ n, wint (fun x => ENNReal.ofReal (A n x)) (toL2 φ) ≤
      kin (toL2 φ) + ENNReal.ofReal (N * (∑ k, Z k) ^ 2 / 4) * ‖toL2 φ‖ₑ ^ 2 := by
    intro n
    obtain ⟨hi, hle⟩ := coulomb_schwartz_reg (hε n) hZ R φ
    have hB : ∀ x, A n x ≤ ∑ i, ∑ k, Z k * (2 * qi (ε n) i (R k) x + ε n * qi (ε n) i (R k) x ^ 3) / 2 :=
      fun x => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        have h1 := approx_le (hε n) i (R k) x
        have h2 : 0 ≤ ε n * qi (ε n) i (R k) x ^ 3 :=
          mul_nonneg (hε n).le (pow_nonneg (qi_pos (hε n) i (R k) x).le 3)
        have := mul_le_mul_of_nonneg_left h1 (hZ k)
        have := mul_nonneg (hZ k) h2
        linarith
    have hB0 : ∀ x : Config N, 0 ≤ ∑ i, ∑ k, Z k * (2 * qi (ε n) i (R k) x + ε n * qi (ε n) i (R k) x ^ 3) / 2 :=
      fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
        have h1 := (qi_pos (hε n) i (R k) x).le
        have h2 := hZ k
        have h3 := (hε n).le
        positivity
    rw [kin_schwartz (cb N), ← ofReal_norm_sq', ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        real_inner_self_nonneg) (by positivity), ← hff]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (hB0 x) (sq_nonneg _))]
    refine lintegral_mono_ae ?_
    filter_upwards [toL2_coe φ] with x hx
    rw [hx, ENNReal.ofReal_mul (hB0 x), ofReal_norm_sq]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB x)) _
  calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (A n x) * ‖toL2 φ x‖ₑ ^ 2) atTop := by
        refine lintegral_mono fun x => ?_
        exact (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hpt x))
          (Or.inr (by simp))).liminf_eq.ge
    _ ≤ liminf (fun n => wint (fun x => ENNReal.ofReal (A n x)) (toL2 φ)) atTop :=
        lintegral_liminf_le' fun n => (hAm n).ennreal_ofReal.aemeasurable.mul (meas_sq _)
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-! ## Lower bounds for energies -/

theorem attraction_nonneg {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3) (x : Config N) :
    0 ≤ attraction Z R x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => div_nonneg (hZ k) (norm_nonneg _)

theorem attraction_eq (Z : Fin M → ℝ) (R : Fin M → R3) :
    attraction (N := N) Z R = fun x => -∑ i, nuclear Z R (pos x i) := by
  funext x; simp [attraction, nuclear]

theorem attraction_formBdd (Z : Fin M → ℝ) (R : Fin M → R3) : FormBdd (attraction (N := N) Z R) := by
  rw [attraction_eq]; exact (FormBdd.sum _ (nuclear_isPotential Z R).2).neg

/-- A non-negative potential energy as a weighted integral. -/
theorem wint_eq_vint {V : Config N → ℝ} (hV : FormBdd V) (h0 : ∀ x, 0 ≤ V x) {f : L2 (Config N)}
    (hf : kin f ≠ ⊤) : wint (fun x => ENNReal.ofReal (V x)) f = ENNReal.ofReal (vint V f) := by
  rw [vint, ofReal_integral_eq_lintegral_ofReal (hV.integrable hf)
    (Eventually.of_forall fun x => mul_nonneg (h0 x) (by positivity)), wint]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (h0 x), ofReal_norm_sq]

theorem coulomb_real {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3) {f : L2 (Config N)}
    (hf : kin f ≠ ⊤) :
    vint (attraction Z R) f ≤ (kin f).toReal + N * (∑ k, Z k) ^ 2 / 4 * ‖f‖ ^ 2 := by
  have h := coulomb_ineq hZ R f
  rw [wint_eq_vint (attraction_formBdd Z R) (attraction_nonneg hZ R) hf, ← ofReal_norm_sq',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)] at h
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  exact this

theorem vint_nonneg {V : Config N → ℝ} (h0 : ∀ x, 0 ≤ V x) (f : L2 (Config N)) : 0 ≤ vint V f :=
  integral_nonneg fun x => mul_nonneg (h0 x) (by positivity)

theorem fullPot_eq (Z : Fin M → ℝ) (R : Fin M → R3) (g : ℝ) :
    fullPot (N := N) g (nuclear Z R) = fun x => repulsion g x - attraction Z R x := by
  rw [attraction_eq]; funext x; simp [fullPot]

/-- One component. -/
theorem energy_ge {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3) {g : ℝ} (hg : 0 ≤ g)
    {f : L2 (Config N)} (hf : kin f ≠ ⊤) : -(N * (∑ k, Z k) ^ 2 / 4) * ‖f‖ ^ 2 ≤
      (kin f).toReal + vint (fullPot g (nuclear Z R)) f := by
  rw [fullPot_eq, vint_sub (repulsion_formBdd g) (attraction_formBdd Z R) hf]
  have h1 := coulomb_real hZ R hf
  have h2 := vint_nonneg (repulsion_nonneg hg) f
  linarith

/-- **Lower bound for the molecular Hamiltonian** on its whole domain. -/
theorem molecular_ge {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3) {g : ℝ} (hg : 0 ≤ g)
    (u : (molecularHamiltonian N Z R g).domain) :
    -(N * (∑ k, Z k) ^ 2 / 4) * ‖(u : L2 (Config N))‖ ^ 2 ≤
      (⟪(u : L2 (Config N)), molecularHamiltonian N Z R g u⟫_ℂ).re := by
  rw [operator_energy]
  have hk : kin (u : L2 (Config N)) ≠ ⊤ := by
    rw [kin_domain (u : (freeHamiltonian (Config N)).domain)]; exact ENNReal.ofReal_ne_top
  exact energy_ge hZ R hg hk

theorem IsFermi.sum_norm_sq {ψ : Wave N q} (h : IsFermi ψ) : ∑ s, ‖ψ s‖ ^ 2 = 1 := by
  have := h.norm
  simp only [← ofReal_norm_sq'] at this
  rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_eq_one] at this

/-- **Lower bound for the ground state energy** of `N` electrons. -/
theorem fermiEnergy_ge {Z : Fin M → ℝ} (hZ : ∀ k, 0 ≤ Z k) (R : Fin M → R3) {g : ℝ} (hg : 0 ≤ g) :
    -(N * (∑ k, Z k) ^ 2 / 4) ≤ fermiEnergy N q g (nuclear Z R) := by
  have h0 : -(N * (∑ k, Z k) ^ 2 / 4) ≤ (0 : ℝ) := by
    have : 0 ≤ N * (∑ k, Z k) ^ 2 / 4 := by positivity
    linarith
  refine Real.le_iInf (fun ψ => ?_) h0
  have hk := (internal_ne_top hg).mp ψ.2.2
  rw [totalEnergy_eq hg (nuclear_isPotential Z R) hk, qform,
    ← mul_one (-(N * (∑ k, Z k) ^ 2 / 4) : ℝ), ← ψ.2.1.sum_norm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => energy_ge hZ R hg (hk s)

end PhysChem.Quantum
