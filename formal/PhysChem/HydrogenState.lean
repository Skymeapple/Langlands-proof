import PhysChem.Dissociation

/-!
# The hydrogen ground state

`exp(-(Z/2) Σ_i |x_i - R|)` lies in the domain of the Hamiltonian of `N` electrons without mutual repulsion
around a nucleus of charge `Z`, and is an eigenvector with the lowest energy `-N Z²/4` (`hydrogenic_eigen`).
For one electron this is the hydrogen atom, so its ground-state energy is attained, and the hypotheses of the
Hohenberg-Kohn theorem are satisfied by an actual ground state (`hydrogen_isGround`).

Uniqueness of the ground state is not proved.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Real LineDeriv
open scoped SchwartzMap InnerProductSpace ENNReal Laplacian

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem isKin_iff_J {f k : L2 E} : IsKin f k ↔ f = J (f + (c₀ : ℂ)⁻¹ • k) := by
  have hc : (c₀ : ℂ) ≠ 0 := by exact_mod_cast c₀_pos.ne'
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_J (⟨f, k, h⟩ : (freeHamiltonian E).domain)
    have h1 : f = J w := congrArg Subtype.val hw
    have h2 : k = (c₀ : ℂ) • (w - J w) := distr_injective (by rw [distr_free_J, ← h1]; exact h)
    rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul, ← h1, add_sub_cancel]; exact h1
  · intro h
    have h1 := distr_free_J (f + (c₀ : ℂ)⁻¹ • k)
    rw [← h, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc, one_smul] at h1
    exact h1

/-- The free Hamiltonian is closed. -/
theorem isKin_of_tendsto {f k : ℕ → L2 E} {f' k' : L2 E} (h : ∀ n, IsKin (f n) (k n))
    (hf : Tendsto f atTop (𝓝 f')) (hk : Tendsto k atTop (𝓝 k')) : IsKin f' k' := by
  rw [isKin_iff_J]
  have h1 : Tendsto (fun n => J (f n + (c₀ : ℂ)⁻¹ • k n)) atTop (𝓝 (J (f' + (c₀ : ℂ)⁻¹ • k'))) :=
    (J_continuous.tendsto _).comp (hf.add (hk.const_smul _))
  simp only [← isKin_iff_J.mp (h _)] at h1
  exact tendsto_nhds_unique hf h1

theorem isKin_schwartz (f : 𝓢(E, ℂ)) : IsKin (toL2 f) (-toL2 (Δ f)) := by
  rw [IsKin, distr_toL2, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq, distr_neg, distr_toL2]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ exp(-u) = (|∇u|² - Δu) exp(-u)`. -/
theorem expS_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u : E → ℝ} (hu : u.HasTemperateGrowth)
    (hg : ∃ a b : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ - b ≤ u x) {F D : ι → E → ℝ}
    (h1 : ∀ j x, HasDerivAt (fun t : ℝ => u (x + t • b j)) (F j x) 0)
    (h2 : ∀ j x, HasDerivAt (fun t : ℝ => F j (x + t • b j)) (D j x) 0) (x : E) :
    (Δ (expS u hu hg)) x = (((∑ j, F j x ^ 2) - ∑ j, D j x : ℝ) : ℂ) * expS u hu hg x := by
  set f := expS u hu hg
  have h3 : ∀ j y, ∂_{b j} f y = -(F j y • f y) := fun j y => expS_deriv hu hg (h1 j y)
  have h4 : ∀ j, ∂_{b j} (∂_{b j} f) x = ((F j x ^ 2 - D j x : ℝ) : ℂ) * f x := fun j => by
    have k1 : HasDerivAt (fun t : ℝ => f (x + t • b j)) (∂_{b j} f x) 0 := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact (SchwartzMap.hasFDerivAt f x).hasLineDerivAt (b j)
    have k2 : HasDerivAt (fun t : ℝ => ∂_{b j} f (x + t • b j)) (∂_{b j} (∂_{b j} f) x) 0 := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact (SchwartzMap.hasFDerivAt (∂_{b j} f) x).hasLineDerivAt (b j)
    have k3 := ((h2 j x).fun_smul k1).fun_neg
    simp only [h3] at k2 k3
    rw [k2.unique k3]
    simp; ring
  rw [SchwartzMap.laplacian_eq_sum b, sum_apply]
  simp only [h4]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_sub_distrib]

end General

variable {N : ℕ}

/-- `exp(-a Σ_i |x_i - R|)`. -/
noncomputable def atomF (a : ℝ) (R : R3) (x : Config N) : ℂ := ((Real.exp (-(a * ∑ i, ‖pos x i - R‖)) : ℝ) : ℂ)

theorem atomF_meas (a : ℝ) (R : R3) : Measurable (atomF (N := N) a R) :=
  Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _ fun i _ =>
    ((pos_meas i).sub measurable_const).norm).const_mul a).neg)

theorem rad_bounds {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    ‖pos x i - R‖ ≤ rad ε i R x ∧ rad ε i R x ≤ ‖pos x i - R‖ + √ε := by
  rw [rad_eq hε]
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  nlinarith [Real.sq_sqrt hε.le, mul_nonneg (norm_nonneg (pos x i - R)) (Real.sqrt_nonneg ε)]

theorem slaterS_norm {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (R : R3) (x : Config N) :
    slaterS N ha hε R x = ((Real.exp (-radSum a ε R x) : ℝ) : ℂ) := by
  rw [slaterS, expS_apply]; push_cast; rfl

theorem slaterS_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (R : R3) (x : Config N) :
    ‖slaterS N ha hε R x‖ ≤ ‖atomF a R x‖ := by
  rw [slaterS_norm, atomF, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ha.le))
  exact Finset.sum_le_sum fun i _ => (rad_bounds hε i R x).1

theorem atomF_le {a : ℝ} (ha : 0 < a) (R : R3) (x : Config N) :
    ‖atomF a R x‖ ≤ Real.exp (a * N) * ‖slaterS N ha one_pos R x‖ := by
  rw [slaterS_norm, atomF, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ∑ i, rad 1 i R x ≤ ∑ i, (‖pos x i - R‖ + 1) := Finset.sum_le_sum fun i _ => by
    simpa using (rad_bounds one_pos i R x).2
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have := mul_le_mul_of_nonneg_left h1 ha.le
  rw [radSum]; linarith

theorem atomF_memLp {a : ℝ} (ha : 0 < a) (R : R3) : MemLp (atomF (N := N) a R) 2 volume :=
  ((slaterS N ha one_pos R).memLp 2 two_ne_zero volume).of_le_mul (atomF_meas a R).aestronglyMeasurable
    (Eventually.of_forall (atomF_le ha R))

/-- The state `exp(-a Σ |x_i - R|)`. -/
noncomputable def atomS (N : ℕ) {a : ℝ} (ha : 0 < a) (R : R3) : L2 (Config N) := (atomF_memLp ha R).toLp _

theorem atomS_coe {a : ℝ} (ha : 0 < a) (R : R3) : atomS N ha R =ᵐ[volume] atomF a R :=
  (atomF_memLp ha R).coeFn_toLp

theorem atomF_ne (a : ℝ) (R : R3) (x : Config N) : atomF a R x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem slaterS_tendsto {a : ℝ} (ha : 0 < a) (R : R3) (x : Config N) :
    Tendsto (fun n : ℕ => slaterS N ha (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) R x) atTop
      (𝓝 (atomF a R x)) := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [slaterS_norm, atomF]
  refine (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
  refine (Tendsto.const_mul a (tendsto_finsetSum _ fun i _ => ?_)).neg
  have h2 : Tendsto (fun n : ℕ => √(‖pos x i - R‖ ^ 2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 √(‖pos x i - R‖ ^ 2 + 0)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hlim)
  rw [add_zero, Real.sqrt_sq (norm_nonneg _)] at h2
  exact h2.congr fun n => (rad_eq (by positivity) i R x).symm

/-- `-Δ` of the regularised function. -/
noncomputable def slaterW (a ε : ℝ) (R : R3) (x : Config N) : ℝ :=
  a * ∑ i, (2 * qi ε i R x + ε * qi ε i R x ^ 3) - a ^ 2 * ∑ i, (1 - ε * qi ε i R x ^ 2)

theorem slaterS_laplacian {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (R : R3) (x : Config N) :
    -(Δ (slaterS N ha hε R)) x = ((slaterW a ε R x : ℝ) : ℂ) * slaterS N ha hε R x := by
  have h := expS_laplacian (cb N) (radSum_temperate a hε R) (radSum_growth ha hε R)
    (radSum_deriv a hε R) (fun j x => (dir_deriv hε j.1 R j.2 x).const_mul a) x
  rw [slaterS, h, ← neg_mul, ← Complex.ofReal_neg]
  congr 2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, sum_dir_sq hε, sum_dir_deriv hε]
  rw [slaterW]; ring

theorem slaterW_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (R : R3) {x : Config N} (hx : ∀ i, pos x i ≠ R) :
    |slaterW a ε R x| ≤ 3 * a * (∑ i, 1 / ‖pos x i - R‖) + a ^ 2 * N := by
  have h1 : ∀ i, 0 ≤ 2 * qi ε i R x + ε * qi ε i R x ^ 3 ∧
      2 * qi ε i R x + ε * qi ε i R x ^ 3 ≤ 3 * (1 / ‖pos x i - R‖) := fun i => by
    have hq := qi_pos hε i R x
    have h2 := qi_sq hε i R x
    have h3 : 0 < ‖pos x i - R‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
    have h4 : qi ε i R x ≤ 1 / ‖pos x i - R‖ := by
      rw [le_div_iff₀ h3, mul_comm]; exact norm_mul_qi_le hε i R x
    have h5 : ε * qi ε i R x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sq_nonneg ‖pos x i - R‖) (sq_nonneg (qi ε i R x))]
    have h6 : ε * qi ε i R x ^ 3 ≤ qi ε i R x := by nlinarith
    exact ⟨by positivity, by linarith⟩
  have h7 : ∀ i, 0 ≤ 1 - ε * qi ε i R x ^ 2 ∧ 1 - ε * qi ε i R x ^ 2 ≤ 1 := fun i => by
    have h2 := qi_sq hε i R x
    have : 0 ≤ ε * qi ε i R x ^ 2 := by positivity
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg ‖pos x i - R‖) (sq_nonneg (qi ε i R x))], by linarith⟩
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h1 i).2
  have s2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (h1 i).1
  have s3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h7 i).2
  have s4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (h7 i).1
  rw [← Finset.mul_sum] at s1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at s3
  have t1 := mul_le_mul_of_nonneg_left s1 ha.le
  have t2 := mul_nonneg ha.le s2
  have t3 := mul_le_mul_of_nonneg_left s3 (sq_nonneg a)
  have t4 := mul_nonneg (sq_nonneg a) s4
  have t5 : 0 ≤ a ^ 2 * (N : ℝ) := by positivity
  rw [slaterW, abs_le]; constructor <;> linarith

theorem slaterW_tendsto (a : ℝ) (R : R3) {x : Config N} (hx : ∀ i, pos x i ≠ R) :
    Tendsto (fun n : ℕ => slaterW a (1 / ((n : ℝ) + 1)) R x) atTop
      (𝓝 (2 * a * (∑ i, 1 / ‖pos x i - R‖) - a ^ 2 * N)) := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ i, Tendsto (fun n : ℕ => qi (1 / ((n : ℝ) + 1)) i R x) atTop (𝓝 (1 / ‖pos x i - R‖)) := fun i =>
    qi_tendsto hlim (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i)))
  have h2 := ((tendsto_finsetSum Finset.univ fun i _ =>
    ((h1 i).const_mul 2).add (hlim.mul ((h1 i).pow 3))).const_mul a).sub
    ((tendsto_finsetSum Finset.univ fun i _ => (hlim.mul ((h1 i).pow 2)).const_sub 1).const_mul (a ^ 2))
  refine h2.trans_eq ?_
  congr 1
  simp [← Finset.mul_sum]; ring

/-- `-Δ exp(-a Σ|x_i - R|) = (2a Σ 1/|x_i - R| - N a²) exp(-a Σ|x_i - R|)`, in the sense of distributions, with
both sides in `L²`. -/
theorem atomS_isKin {a : ℝ} (ha : 0 < a) (R : R3) : ∃ k : L2 (Config N), IsKin (atomS N ha R) k ∧
    k =ᵐ[volume] fun x => ((2 * a * (∑ i, 1 / ‖pos x i - R‖) - a ^ 2 * N : ℝ) : ℂ) * atomF a R x := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  set s₁ := slaterS N ha one_pos R
  let V : Config N → ℝ := fun x => 3 * a * (∑ i, 1 / ‖pos x i - R‖) + a ^ 2 * N
  have hV0 : ∀ x, 0 ≤ V x := fun x => by positivity
  have hV : FormBdd V := by
    have h1 := ((attraction_formBdd (N := N) (fun _ : Fin 1 => 3 * a) fun _ => R)).add (.const (a ^ 2 * N))
    convert h1 using 1
    funext x; simp [V, attraction, Finset.mul_sum, div_eq_mul_inv]
  have hae : ∀ᵐ x : Config N, ∀ i, pos x i ≠ R := ae_all_iff.mpr fun i => pos_ne_ae i R
  obtain ⟨C, hC⟩ := hV.exists_mul
  obtain ⟨g, hg, -⟩ := hC (toL2 s₁) (kin_ne_top s₁)
  have hg' : g =ᵐ[volume] fun x => (V x : ℂ) * s₁ x := by
    filter_upwards [hg, toL2_coe s₁] with x h1 h2
    rw [h1, h2]
  let K : Config N → ℂ := fun x => ((2 * a * (∑ i, 1 / ‖pos x i - R‖) - a ^ 2 * N : ℝ) : ℂ) * atomF a R x
  have hKm : Measurable K := (Complex.measurable_ofReal.comp (((Finset.measurable_sum _ fun i _ =>
    ((pos_meas i).sub measurable_const).norm.const_div 1).const_mul _).sub_const _)).mul (atomF_meas a R)
  have hKb : ∀ x, ‖K x‖ ≤ Real.exp (a * N) * ‖(V x : ℂ) * s₁ x‖ := fun x => by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hV0 x), Real.norm_eq_abs]
    have h0 : 0 ≤ a * ∑ i, 1 / ‖pos x i - R‖ := by positivity
    have h1 : |2 * a * (∑ i, 1 / ‖pos x i - R‖) - a ^ 2 * N| ≤ V x := by
      have h2 : 0 ≤ a ^ 2 * (N : ℝ) := by positivity
      simp only [V]; rw [abs_le]; constructor <;> linarith
    calc _ ≤ V x * (Real.exp (a * N) * ‖s₁ x‖) := mul_le_mul h1 (atomF_le ha R x) (norm_nonneg _) (hV0 x)
      _ = _ := by ring
  have hVL : MemLp (fun x => (V x : ℂ) * s₁ x) 2 volume := (memLp_congr_ae hg').mp (Lp.memLp g)
  have hKL : MemLp K 2 volume := hVL.of_le_mul hKm.aestronglyMeasurable (Eventually.of_forall hKb)
  have hsq : ∀ {f : Config N → ℂ}, MemLp f 2 volume → ∀ c : ℝ, Integrable fun x => (c * ‖f x‖) ^ 2 := fun hf c => by
    simp only [mul_pow]; exact (hf.integrable_norm_pow two_ne_zero).const_mul _
  refine ⟨hKL.toLp _, ?_, hKL.coeFn_toLp⟩
  refine isKin_of_tendsto (fun n => isKin_schwartz (slaterS N ha (hε n) R)) ?_ ?_
  · refine tendsto_L2 (fun n => toL2_coe _) (hsq (atomF_memLp ha R) 2) ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [atomS_coe ha R] with x hx
      rw [hx]
      linarith [norm_sub_le (slaterS N ha (hε n) R x) (atomF a R x), slaterS_le ha (hε n) R x]
    · filter_upwards [atomS_coe ha R] with x hx
      rw [hx]; exact slaterS_tendsto ha R x
  · have hL : ∀ n, (-toL2 (Δ (slaterS N ha (hε n) R)) : L2 (Config N)) =ᵐ[volume]
        fun x => ((slaterW a (ε n) R x : ℝ) : ℂ) * slaterS N ha (hε n) R x := fun n => by
      filter_upwards [Lp.coeFn_neg (toL2 (Δ (slaterS N ha (hε n) R))), toL2_coe (Δ (slaterS N ha (hε n) R))]
        with x h1 h2
      rw [h1, Pi.neg_apply, h2]; exact slaterS_laplacian ha (hε n) R x
    refine tendsto_L2 hL (hsq hVL (2 * Real.exp (a * N))) ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [hKL.coeFn_toLp, hae] with x hx hx0
      rw [hx]
      have h1 : ‖((slaterW a (ε n) R x : ℝ) : ℂ) * slaterS N ha (hε n) R x‖ ≤
          Real.exp (a * N) * ‖(V x : ℂ) * s₁ x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hV0 x), Real.norm_eq_abs]
        calc _ ≤ V x * (Real.exp (a * N) * ‖s₁ x‖) := mul_le_mul (slaterW_le ha (hε n) R hx0)
              ((slaterS_le ha (hε n) R x).trans (atomF_le ha R x)) (norm_nonneg _) (hV0 x)
          _ = _ := by ring
      linarith [norm_sub_le (((slaterW a (ε n) R x : ℝ) : ℂ) * slaterS N ha (hε n) R x) (K x), hKb x]
    · filter_upwards [hKL.coeFn_toLp, hae] with x hx hx0
      rw [hx]
      exact ((Complex.continuous_ofReal.tendsto _).comp (slaterW_tendsto a R hx0)).mul (slaterS_tendsto ha R x)

/-- **The ground state of `N` electrons without repulsion.** `exp(-(Z/2) Σ|x_i - R|)` is an eigenvector of the
Hamiltonian at the bottom of its spectrum. -/
theorem hydrogenic_eigen (N : ℕ) {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    ∃ u : (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => R) 0).domain,
      (u : L2 (Config N)) = atomS N (half_pos hZ) R ∧ (u : L2 (Config N)) ≠ 0 ∧
      molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => R) 0 u =
        ((groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => R) 0) : ℝ) : ℂ) • (u : L2 (Config N)) := by
  obtain ⟨k, hk, hk'⟩ := atomS_isKin (N := N) (half_pos hZ) R
  let u : (freeHamiltonian (Config N)).domain := ⟨atomS N (half_pos hZ) R, k, hk⟩
  have hu : freeHamiltonian (Config N) u = k := distr_injective ((distr_freeHamiltonian u).trans (Eq.symm hk))
  refine ⟨u, rfl, fun h => ?_, ?_⟩
  · have h1 := atomS_coe (N := N) (half_pos hZ) R
    have h0 : atomS N (half_pos hZ) R = 0 := h
    rw [h0] at h1
    obtain ⟨x, hx, hx'⟩ := (h1.and (Lp.coeFn_zero ℂ 2 (volume : Measure (Config N)))).exists
    exact atomF_ne (Z / 2) R x (by rw [← hx, hx']; rfl)
  · rw [hydrogenic_ground N hZ R]
    change freeHamiltonian (Config N) u + mulOp _ _ u = _
    rw [hu]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add k (mulOp _ (fun u => ((coulomb_isCoulombSum (fun _ : Fin 1 => Z) (fun _ => R) 0).memLp_and_bound u).1) u),
      mulOp_coe (hW := fun u => ((coulomb_isCoulombSum (fun _ : Fin 1 => Z) (fun _ => R) 0).memLp_and_bound u).1) u,
      hk', atomS_coe (N := N) (half_pos hZ) R,
      Lp.coeFn_smul ((-(N * Z ^ 2 / 4) : ℝ) : ℂ) (u : L2 (Config N))] with x h1 h2 h3 h4 h5
    have h4' : (u : L2 (Config N)) x = atomF (Z / 2) R x := h4
    rw [h1, Pi.add_apply, h2, h3, h5, Pi.smul_apply, h4', smul_eq_mul, ← add_mul, ← Complex.ofReal_add]
    congr 2
    have e : coulomb (fun _ : Fin 1 => Z) (fun _ => R) 0 x = -(Z * ∑ i, 1 / ‖pos x i - R‖) := by
      simp [coulomb, Finset.mul_sum, div_eq_mul_inv]
    rw [e]; ring

theorem hydrogen_isGround_energy {q : ℕ} (s₀ : Fin 1 → Fin q) {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    (∃ ψ : Wave 1 q, IsGround 0 (nuclear (fun _ : Fin 1 => Z) fun _ => R) ψ ∧ ∀ᵐ x, ∃ s, ψ s x ≠ 0) ∧
      fermiEnergy 1 q 0 (nuclear (fun _ : Fin 1 => Z) fun _ => R) = -(Z ^ 2 / 4) := by
  classical
  obtain ⟨u, hu, hu0, hE⟩ := hydrogenic_eigen 1 hZ R
  set f : L2 (Config 1) := (u : L2 (Config 1)) with hf
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hu0
  let c : ℂ := ((‖f‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = ‖f‖⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let ψ : Wave 1 q := fun s => if s = s₀ then c • f else 0
  have hk : kin f ≠ ⊤ := by
    rw [hf, kin_domain (u : (freeHamiltonian (Config 1)).domain)]; exact ENNReal.ofReal_ne_top
  have hψ : IsFermi ψ := by
    refine ⟨fun σ s => ?_, ?_⟩
    · obtain rfl : σ = 1 := Subsingleton.elim _ _
      have e : ∀ g : L2 (Config 1), swapL 1 g = g := fun g => Lp.ext (by
        filter_upwards [swapL_coe 1 g] with x hx
        rw [hx]; rfl)
      rw [e]; simp; rfl
    · rw [Finset.sum_eq_single s₀ (fun s _ hs => by simp [ψ, hs]) (by simp)]
      simp only [ψ, ite_true]
      rw [← ofReal_norm_sq', norm_smul, hc, inv_mul_cancel₀ hn.ne']; simp
  have hkψ : ∀ s, kin (ψ s) ≠ ⊤ := fun s => by
    by_cases hs : s = s₀
    · simp only [ψ, hs, ite_true]; rw [kin_smul]; finiteness
    · have e : ψ s = (0 : ℂ) • f := by simp [ψ, hs]
      rw [e, kin_smul]; finiteness
  have hv : IsPotential 1 (nuclear (fun _ : Fin 1 => Z) fun _ => R) := nuclear_isPotential _ _
  have hi : internal 0 ψ ≠ ⊤ := (internal_ne_top le_rfl).mpr hkψ
  have hen : totalEnergy 0 (nuclear (fun _ : Fin 1 => Z) fun _ => R) ψ = -(Z ^ 2 / 4) := by
    rw [totalEnergy_eq le_rfl hv hkψ, qform, Finset.sum_eq_single s₀ (fun s _ hs => ?_) (by simp)]
    · simp only [ψ, ite_true]
      rw [kin_smul_toReal, vint_smul, ← mul_add, hc]
      have h1 := operator_energy (fun _ : Fin 1 => Z) (fun _ => R) 0 u
      rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, hydrogen_ground hZ R] at h1
      have h2 : (((-(Z ^ 2 / 4) : ℝ) : ℂ) * ((‖(u : L2 (Config 1))‖ : ℝ) : ℂ) ^ 2).re = -(Z ^ 2 / 4) * ‖f‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h3 := h1.symm.trans h2
      rw [h3]; field_simp
    · have e : ψ s = (0 : ℂ) • f := by simp [ψ, hs]
      rw [e, kin_smul_toReal, vint_smul]; simp
  have hlow : -(Z ^ 2 / 4) ≤ fermiEnergy 1 q 0 (nuclear (fun _ : Fin 1 => Z) fun _ => R) := by
    have := fermiEnergy_ge (N := 1) (q := q) (Z := fun _ : Fin 1 => Z) (fun _ => hZ.le) (fun _ => R) le_rfl
    simpa using this
  have hup := fermiEnergy_le hv hψ hi
  refine ⟨⟨ψ, ⟨hψ, hi, le_antisymm (hen.trans_le hlow) hup⟩, ?_⟩, le_antisymm (hup.trans_eq hen) hlow⟩
  · filter_upwards [atomS_coe (N := 1) (half_pos hZ) R, Lp.coeFn_smul c f] with x h1 h2
    refine ⟨s₀, ?_⟩
    simp only [ψ, ite_true]
    rw [h2, Pi.smul_apply, hu, h1]
    exact smul_ne_zero hc0 (atomF_ne _ _ _)

/-- **A ground state in the sense of density functional theory** (M5) for one electron with spin: the
hypotheses of the Hohenberg-Kohn theorem, including that the state vanishes nowhere, hold for hydrogen. -/
theorem hydrogen_isGround {q : ℕ} (s₀ : Fin 1 → Fin q) {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    ∃ ψ : Wave 1 q, IsGround 0 (nuclear (fun _ : Fin 1 => Z) fun _ => R) ψ ∧ ∀ᵐ x, ∃ s, ψ s x ≠ 0 :=
  (hydrogen_isGround_energy s₀ hZ R).1

end PhysChem.Quantum
