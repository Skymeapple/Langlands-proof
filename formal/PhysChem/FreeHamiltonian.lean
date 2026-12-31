import PhysChem.KatoRellich

/-!
# The free Hamiltonian `-Δ` is self-adjoint and non-negative

`freeHamiltonian E` is `-Δ` on `L²(E)`, for any finite-dimensional Euclidean space `E`. Its domain is
the largest possible one: all `f ∈ L²` whose distributional Laplacian is again in `L²`.

`J = (1 - Δ/(2π)²)⁻¹` is the bounded Fourier multiplier `(1 + ‖ξ‖²)⁻¹`; the domain is its range.
-/

namespace PhysChem.Quantum

open MeasureTheory TemperedDistribution FourierTransform Filter Topology
open scoped SchwartzMap InnerProductSpace Laplacian Real ENNReal BoundedContinuousFunction

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Square-integrable wave functions on `E`. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure E)

variable {E}

/-- An `L²` function as a tempered distribution. -/
noncomputable def distr (f : L2 E) : 𝓢'(E, ℂ) := Lp.toTemperedDistributionCLM ℂ volume 2 f

theorem distr_injective : Function.Injective (distr (E := E)) :=
  LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (E := E) (F := ℂ) (p := 2))

theorem distr_add (f g : L2 E) : distr (f + g) = distr f + distr g := map_add _ _ _
theorem distr_sub (f g : L2 E) : distr (f - g) = distr f - distr g := map_sub _ _ _
theorem distr_neg (f : L2 E) : distr (-f) = -distr f := map_neg _ _
theorem distr_smul (c : ℂ) (f : L2 E) : distr (c • f) = c • distr f := map_smul _ _ _

theorem laplacian_add' (f g : 𝓢'(E, ℂ)) : Δ (f + g) = Δ f + Δ g := by
  simp only [← laplacianCLM_apply, map_add]

theorem laplacian_smul' (c : ℂ) (f : 𝓢'(E, ℂ)) : Δ (c • f) = c • Δ f := by
  simp only [← laplacianCLM_apply, map_smul]

variable (E) in
/-- All `f ∈ L²` with `Δ f ∈ L²`. -/
def laplacianDomain : Submodule ℂ (L2 E) where
  carrier := {f | ∃ g : L2 E, distr g = -Δ (distr f)}
  zero_mem' := ⟨0, by
    have h : distr (0 : L2 E) = 0 := map_zero _
    rw [h, ← laplacianCLM_apply, map_zero, neg_zero]⟩
  add_mem' := by
    rintro f f' ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g + g', by rw [distr_add, distr_add, laplacian_add', hg, hg', neg_add]⟩
  smul_mem' := by
    rintro c f ⟨g, hg⟩
    exact ⟨c • g, by rw [distr_smul, distr_smul, laplacian_smul', hg, smul_neg]⟩

variable (E) in
/-- `-Δ` on `L²(E)`. -/
noncomputable def freeHamiltonian : L2 E →ₗ.[ℂ] L2 E where
  domain := laplacianDomain E
  toFun :=
    { toFun := fun f => f.2.choose
      map_add' := fun f g => distr_injective <| by
        rw [distr_add, f.2.choose_spec, g.2.choose_spec, (f + g).2.choose_spec, Submodule.coe_add,
          distr_add, laplacian_add', neg_add]
      map_smul' := fun c f => distr_injective <| by
        rw [RingHom.id_apply, distr_smul, f.2.choose_spec, (c • f).2.choose_spec,
          Submodule.coe_smul, distr_smul, laplacian_smul', smul_neg] }

theorem distr_freeHamiltonian (f : (freeHamiltonian E).domain) :
    distr (freeHamiltonian E f) = -Δ (distr (f : L2 E)) := f.2.choose_spec

/-! ## The resolvent at `-(2π)²` -/

/-- `(1 + ‖ξ‖²)⁻¹`. -/
noncomputable def mult (ξ : E) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-2 / 2 : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mult_eq (ξ : E) : mult ξ = (1 + ‖ξ‖ ^ 2)⁻¹ := by
  rw [mult, show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mult_mem (ξ : E) : 0 < mult ξ ∧ mult ξ ≤ 1 := by
  rw [mult_eq]
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖ξ‖])⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mult_temperate : (fun ξ : E => ((mult ξ : ℝ) : ℂ)).HasTemperateGrowth := by
  unfold mult; fun_prop

theorem mult_memLp : MemLp (fun ξ : E => ((mult ξ : ℝ) : ℂ)) ∞ (volume : Measure E) := by
  refine memLp_top_of_bound mult_temperate.1.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (mult_mem ξ).1.le]
  exact (mult_mem ξ).2

/-- Multiplication by `(1 + ‖ξ‖²)⁻¹` on `L²`. -/
noncomputable def mulJ (f : L2 E) : L2 E := (mult_memLp (E := E)).toLp _ • f

theorem mulJ_coe (f : L2 E) : mulJ f =ᵐ[volume] fun ξ => (mult ξ : ℂ) * f ξ := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((mult_memLp (E := E)).toLp _) f,
    (mult_memLp (E := E)).coeFn_toLp] with ξ h1 h2
  rw [mulJ, h1, Pi.smul_apply', h2, smul_eq_mul]

/-- `(1 - Δ/(2π)²)⁻¹` on `L²`. -/
noncomputable def J (f : L2 E) : L2 E := 𝓕⁻ (mulJ (𝓕 f))

theorem distr_J (f : L2 E) : distr (J f) = besselPotential E ℂ (-2) (distr f) := by
  have h1 := Lp.toTemperedDistribution_smul_eq (r := 2) (q := 2) (p := ∞) (μ := volume)
    (mult_temperate (E := E)) mult_memLp (𝓕 f)
  have h2 := Lp.fourierInv_toTemperedDistribution_eq (mulJ (𝓕 f))
  have h3 := Lp.fourier_toTemperedDistribution_eq f
  change Lp.toTemperedDistribution (𝓕⁻ (mulJ (𝓕 f))) = _
  rw [← h2, mulJ, h1, ← h3]
  rfl

theorem inner_J_left (f g : L2 E) : ⟪J f, g⟫_ℂ = ⟪f, J g⟫_ℂ := by
  have h1 : ⟪J f, g⟫_ℂ = ⟪mulJ (𝓕 f), 𝓕 g⟫_ℂ := by
    rw [← Lp.inner_fourier_eq, J, fourier_fourierInv_eq]
  have h2 : ⟪f, J g⟫_ℂ = ⟪𝓕 f, mulJ (𝓕 g)⟫_ℂ := by
    rw [← Lp.inner_fourier_eq, J, fourier_fourierInv_eq]
  rw [h1, h2, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulJ_coe (𝓕 f), mulJ_coe (𝓕 g)] with ξ h3 h4
  rw [h3, h4]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem inner_J_sub_nonneg (f : L2 E) : 0 ≤ (⟪J f, f - J f⟫_ℂ).re := by
  have h1 : ⟪J f, f - J f⟫_ℂ = ⟪mulJ (𝓕 f), 𝓕 f - mulJ (𝓕 f)⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right]
    congr 1
    · rw [← Lp.inner_fourier_eq, J, fourier_fourierInv_eq]
    · rw [← Lp.inner_fourier_eq, J, fourier_fourierInv_eq]
  rw [h1, L2.inner_def]
  have h2 : ∫ ξ, ⟪(mulJ (𝓕 f) : L2 E) ξ, (𝓕 f - mulJ (𝓕 f) : L2 E) ξ⟫_ℂ =
      ∫ ξ, ((mult ξ * (1 - mult ξ) * ‖(𝓕 f : L2 E) ξ‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [mulJ_coe (𝓕 f), Lp.coeFn_sub (𝓕 f) (mulJ (𝓕 f))] with ξ h3 h4
    rw [h4, Pi.sub_apply, h3]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have h5 := Complex.mul_conj' ((𝓕 f : L2 E) ξ)
    push_cast
    linear_combination (mult ξ : ℂ) * (1 - mult ξ) * h5
  rw [h2, integral_complex_ofReal, Complex.ofReal_re]
  refine integral_nonneg fun ξ => ?_
  obtain ⟨h3, h4⟩ := mult_mem ξ
  have : 0 ≤ 1 - mult ξ := by linarith
  positivity

/-- `(2π)²`, the constant from the normalisation of the Fourier transform. -/
noncomputable def c₀ : ℝ := (2 * π) ^ 2

theorem c₀_pos : 0 < c₀ := by unfold c₀; positivity

theorem bessel_two (u : 𝓢'(E, ℂ)) : (c₀ : ℂ) • besselPotential E ℂ 2 u = (c₀ : ℂ) • u - Δ u := by
  have h1 : besselPotential E ℂ 2 u =
      u + fourierMultiplierCLM ℂ (fun x : E => Complex.ofReal (‖x‖ ^ 2)) u := by
    have e : (fun x : E => (((1 + ‖x‖ ^ 2) ^ (2 / 2 : ℝ) : ℝ) : ℂ)) =
        fun x => ∑ i : Fin 2, (![fun _ => 1, fun x : E => Complex.ofReal (‖x‖ ^ 2)] : Fin 2 → E → ℂ) i x := by
      funext x; simp [Fin.sum_univ_two]
    rw [besselPotential, e, fourierMultiplierCLM_sum]
    · simp [Fin.sum_univ_two]
    · intro i _
      fin_cases i
      · exact Function.HasTemperateGrowth.const 1
      · change (fun x : E => Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth
        fun_prop
  rw [h1, laplacian_eq_fourierMultiplierCLM, smul_add, neg_smul, sub_neg_eq_add]
  congr 1

/-- `J` maps into the domain, and `-Δ J w = (2π)² (w - J w)`. -/
theorem distr_free_J (w : L2 E) : distr ((c₀ : ℂ) • (w - J w)) = -Δ (distr (J w)) := by
  have h := bessel_two (distr (J w))
  rw [distr_J, besselPotential_besselPotential_apply, neg_add_cancel, besselPotential_zero,
    ← distr_J] at h
  rw [distr_smul, distr_sub, smul_sub]
  simp only [ContinuousLinearMap.id_apply] at h
  rw [h]; abel

theorem J_mem (w : L2 E) : J w ∈ (freeHamiltonian E).domain := ⟨_, distr_free_J w⟩

theorem free_J (w : L2 E) : freeHamiltonian E ⟨J w, J_mem w⟩ = (c₀ : ℂ) • (w - J w) :=
  distr_injective ((distr_freeHamiltonian _).trans (distr_free_J w).symm)

/-- Every element of the domain is `J w` with `w = f + (-Δ f)/(2π)²`. -/
theorem exists_J (f : (freeHamiltonian E).domain) : ∃ w, f = ⟨J w, J_mem w⟩ := by
  have hc : (c₀ : ℂ) ≠ 0 := by exact_mod_cast c₀_pos.ne'
  refine ⟨(f : L2 E) + (c₀ : ℂ)⁻¹ • freeHamiltonian E f, Subtype.ext (distr_injective ?_)⟩
  have h1 : distr ((f : L2 E) + (c₀ : ℂ)⁻¹ • freeHamiltonian E f) =
      besselPotential E ℂ 2 (distr (f : L2 E)) := by
    have h := bessel_two (distr (f : L2 E))
    rw [distr_add, distr_smul, distr_freeHamiltonian]
    have h2 := congrArg (fun u => (c₀ : ℂ)⁻¹ • u) h
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    rw [h2, smul_neg, sub_eq_add_neg]
  change _ = distr (J _)
  rw [distr_J, h1, besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero]
  rfl

theorem freeHamiltonian_isSymm : IsSymm (freeHamiltonian E) := by
  intro x y
  obtain ⟨w, rfl⟩ := exists_J x
  obtain ⟨z, rfl⟩ := exists_J y
  rw [free_J, free_J]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left,
    inner_sub_right, inner_J_left]

theorem freeHamiltonian_nonneg (f : (freeHamiltonian E).domain) :
    0 ≤ (⟪(f : L2 E), freeHamiltonian E f⟫_ℂ).re := by
  obtain ⟨w, rfl⟩ := exists_J f
  rw [free_J, inner_smul_right, Complex.re_ofReal_mul]
  exact mul_nonneg c₀_pos.le (inner_J_sub_nonneg w)

theorem freeHamiltonian_dense : Dense ((freeHamiltonian E).domain : Set (L2 E)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  have h1 : J z = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_J_left]
    exact (Submodule.mem_orthogonal' _ _).mp hz _ (J_mem _)
  have h2 := free_J z
  have h3 : freeHamiltonian E ⟨J z, J_mem z⟩ = 0 := by
    have : (⟨J z, J_mem z⟩ : (freeHamiltonian E).domain) = 0 := Subtype.ext h1
    rw [this]; exact LinearPMap.map_zero _
  rw [h3, h1, sub_zero] at h2
  exact (smul_eq_zero.mp h2.symm).resolve_left (by exact_mod_cast c₀_pos.ne')

/-- **`-Δ` is self-adjoint** on `{f ∈ L² | Δ f ∈ L²}`. -/
theorem freeHamiltonian_isSelfAdjoint : IsSelfAdjoint (freeHamiltonian E) := by
  refine isSelfAdjoint_of_surjective freeHamiltonian_dense freeHamiltonian_isSymm c₀ fun w => ?_
  have hc : (c₀ : ℂ) ≠ 0 := by exact_mod_cast c₀_pos.ne'
  refine ⟨⟨J ((c₀ : ℂ)⁻¹ • w), J_mem _⟩, ?_⟩
  rw [free_J, ← smul_add, sub_add_cancel, smul_smul, mul_inv_cancel₀ hc, one_smul]

end PhysChem.Quantum
