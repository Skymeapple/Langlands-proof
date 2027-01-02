import PhysChem.FreeHamiltonian
import PhysChem.Hardy

/-!
# Molecular Coulomb Hamiltonians are self-adjoint and bounded below (Kato 1951)

`N` electrons in `ℝ³` with positions `x_i`, and `M` nuclei fixed at `R_k` with charges `Z_k`:

`H = -Δ - Σ_i Σ_k Z_k / |x_i - R_k| + g Σ_{i<j} 1 / |x_i - x_j|` on `L²(ℝ^{3N})`.

Units: `ħ²/2m = 1`. In atomic units `H` is twice the usual Hamiltonian if `Z` is twice the nuclear
charge and `g = 2` (length `1` is the Bohr radius). With `Z` the nuclear charge and `g = 1`, as in all later
files, length `1` is half a Bohr radius and energy `1` is two Hartree. The constant repulsion between the nuclei is left out, and so are spin and the
antisymmetry of the wave function.

* `hardy_domain`: Hardy's inequality on the whole domain of `-Δ`.
* `molecular_isSelfAdjoint`, `molecular_bounded_below`: the theorem, with an explicit lower bound.
-/

namespace PhysChem.Quantum

open MeasureTheory TemperedDistribution FourierTransform Filter Topology Finset
open scoped SchwartzMap InnerProductSpace Laplacian ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## From Schwartz functions to the domain of `-Δ` -/

theorem J_sub (f g : L2 E) : J f - J g = J (f - g) :=
  distr_injective (by rw [distr_sub, distr_J, distr_J, distr_J, distr_sub, map_sub])

theorem norm_J_le (f : L2 E) : ‖J f‖ ≤ ‖f‖ := by
  have h1 := inner_J_sub_nonneg f
  rw [inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.sub_re] at h1
  have h2 : ((‖J f‖ : ℂ) ^ 2).re = ‖J f‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : (⟪J f, f⟫_ℂ).re ≤ ‖J f‖ * ‖f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h4 : ‖J f‖ ^ 2 ≤ ‖J f‖ * ‖f‖ := by
    have : 0 ≤ (⟪J f, f⟫_ℂ).re - ((‖J f‖ : ℂ) ^ 2).re := h1
    linarith
  rcases (norm_nonneg (J f)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

theorem J_continuous : Continuous (J (E := E)) :=
  LipschitzWith.continuous (K := 1) <| LipschitzWith.of_dist_le_mul fun f g => by
    rw [dist_eq_norm, dist_eq_norm, J_sub, NNReal.coe_one, one_mul]; exact norm_J_le _

/-- A Schwartz function as an element of `L²`. -/
noncomputable def toL2 (f : 𝓢(E, ℂ)) : L2 E := f.toLp 2 volume

theorem toL2_coe (f : 𝓢(E, ℂ)) : toL2 f =ᵐ[volume] f := f.coeFn_toLp two_ne_zero volume

theorem distr_toL2 (f : 𝓢(E, ℂ)) :
    distr (toL2 f) = SchwartzMap.toTemperedDistributionCLM E ℂ volume f :=
  Lp.toTemperedDistribution_toLp_eq f

/-- `J` maps Schwartz functions to Schwartz functions. -/
theorem J_schwartz (f : 𝓢(E, ℂ)) : ∃ h : 𝓢(E, ℂ), J (toL2 f) = toL2 h := by
  refine ⟨SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : E => ((mult ξ : ℝ) : ℂ)) f,
    distr_injective ?_⟩
  rw [distr_J, distr_toL2, distr_toL2, besselPotential]
  exact fourierMultiplierCLM_toTemperedDistributionCLM_eq mult_temperate f

theorem free_schwartz (h : 𝓢(E, ℂ)) (u : (freeHamiltonian E).domain) (hu : (u : L2 E) = toL2 h) :
    freeHamiltonian E u = -toL2 (Δ h) := by
  refine distr_injective ?_
  rw [distr_freeHamiltonian, hu, distr_toL2, laplacian_toTemperedDistributionCLM_eq, distr_neg,
    distr_toL2]

theorem re_inner_schwartz (h h' : 𝓢(E, ℂ)) :
    (⟪toL2 h, toL2 h'⟫_ℂ).re = ∫ x, ⟪h x, h' x⟫_ℝ := by
  have h0 : (fun x => ⟪toL2 h x, toL2 h' x⟫_ℂ) =ᵐ[volume] fun x => ⟪h x, h' x⟫_ℂ := by
    filter_upwards [toL2_coe h, toL2_coe h'] with x h3 h4
    rw [h3, h4]
  have h2 : Integrable fun x => ⟪h x, h' x⟫_ℂ :=
    (L2.integrable_inner (𝕜 := ℂ) (toL2 h) (toL2 h')).congr h0
  rw [L2.inner_def, integral_congr_ae h0]
  exact (integral_re h2).symm

theorem kinetic_schwartz (h : 𝓢(E, ℂ)) (u : (freeHamiltonian E).domain)
    (hu : (u : L2 E) = toL2 h) :
    (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re = -∫ x, ⟪h x, Δ h x⟫_ℝ := by
  rw [free_schwartz h u hu, hu, inner_neg_right, Complex.neg_re, re_inner_schwartz]

variable {v : Fin 3 → E} {a : Fin 3 → ℝ}

/-- **Hardy's inequality on the domain of `-Δ`.** -/
theorem hardy_domain (hv : Orthonormal ℝ v) (u : (freeHamiltonian E).domain) :
    ∫⁻ x, ENNReal.ofReal (‖(u : L2 E) x‖ ^ 2 / rho v a x) ≤
      ENNReal.ofReal (4 * (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re) := by
  obtain ⟨w, rfl⟩ := exists_J u
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top
  obtain ⟨w', hw', hlim⟩ := mem_closure_iff_seq_limit.mp (hdense w)
  choose φ hφ using hw'
  have hJ : Tendsto (fun n => J (w' n)) atTop (𝓝 (J w)) := (J_continuous.tendsto w).comp hlim
  -- the kinetic energies converge
  let k : L2 E → ℝ := fun w => (⟪J w, (c₀ : ℂ) • (w - J w)⟫_ℂ).re
  have hk : Continuous k := by
    have := J_continuous (E := E)
    have h2 : Continuous fun w : L2 E => (c₀ : ℂ) • (w - J w) :=
      (continuous_id'.sub this).const_smul (c₀ : ℂ)
    exact Complex.continuous_re.comp (this.inner h2)
  have hkn : Tendsto (fun n => ENNReal.ofReal (4 * k (w' n))) atTop (𝓝 (ENNReal.ofReal (4 * k w))) :=
    ENNReal.tendsto_ofReal (((hk.tendsto w).comp hlim).const_mul 4)
  have hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (‖(J (w' n) : L2 E) x‖ ^ 2 / rho v a x) ≤
      ENNReal.ofReal (4 * k (w' n)) := by
    intro n
    have hφ' : w' n = toL2 (φ n) := (hφ n).symm
    obtain ⟨h, hh⟩ := J_schwartz (φ n)
    rw [← hφ'] at hh
    have h1 := hardy (a := a) hv h
    have h2 : k (w' n) = -∫ x, ⟪h x, Δ h x⟫_ℝ := by
      rw [← kinetic_schwartz h ⟨J (w' n), J_mem _⟩ hh, free_J]
    rw [h2]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h1
    rw [hh]
    filter_upwards [toL2_coe h] with x hx
    rw [hx]
  -- pass to an almost everywhere convergent subsequence
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hJ).exists_seq_tendsto_ae
  have hmeas : Measurable (rho v a) := by
    have : Continuous (rho v a) := by unfold rho coord; fun_prop
    exact this.measurable
  rw [free_J]
  change _ ≤ ENNReal.ofReal (4 * k w)
  calc _ ≤ ∫⁻ x, liminf (fun n =>
          ENNReal.ofReal (‖(J (w' (ns n)) : L2 E) x‖ ^ 2 / rho v a x)) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        exact ((ENNReal.tendsto_ofReal ((hx.norm.pow 2).div_const _)).liminf_eq).ge
    _ ≤ liminf (fun n =>
          ∫⁻ x, ENNReal.ofReal (‖(J (w' (ns n)) : L2 E) x‖ ^ 2 / rho v a x)) atTop :=
        lintegral_liminf_le' fun n => (((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const
          2).div hmeas.aemeasurable).ennreal_ofReal
    _ ≤ liminf (fun n => ENNReal.ofReal (4 * k (w' (ns n)))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => hbound _)
    _ = _ := (hkn.comp hns.tendsto_atTop).liminf_eq

/-! ## Multiplication by a real potential -/

/-- `u ↦ W u` on the domain of `-Δ`, for a real `W` that maps this domain into `L²`. -/
noncomputable def mulOp (W : E → ℝ)
    (hW : ∀ u : (freeHamiltonian E).domain, MemLp (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume) :
    (freeHamiltonian E).domain →ₗ[ℂ] L2 E where
  toFun u := (hW u).toLp _
  map_add' u u' := by
    refine Lp.ext ?_
    filter_upwards [(hW (u + u')).coeFn_toLp, (hW u).coeFn_toLp, (hW u').coeFn_toLp,
      Lp.coeFn_add ((hW u).toLp _) ((hW u').toLp _), Lp.coeFn_add (u : L2 E) (u' : L2 E)]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, Submodule.coe_add, h5, Pi.add_apply]; ring
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [(hW (c • u)).coeFn_toLp, (hW u).coeFn_toLp,
      Lp.coeFn_smul c ((hW u).toLp _), Lp.coeFn_smul c (u : L2 E)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, Submodule.coe_smul, h4, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]; ring

variable {W : E → ℝ}
  {hW : ∀ u : (freeHamiltonian E).domain, MemLp (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume}

theorem mulOp_coe (u : (freeHamiltonian E).domain) :
    mulOp W hW u =ᵐ[volume] fun x => (W x : ℂ) * (u : L2 E) x := (hW u).coeFn_toLp

theorem mulOp_symm (u u' : (freeHamiltonian E).domain) :
    ⟪mulOp W hW u, (u' : L2 E)⟫_ℂ = ⟪(u : L2 E), mulOp W hW u'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coe (hW := hW) u, mulOp_coe (hW := hW) u'] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The Schrödinger operator `-Δ + W` on the domain of `-Δ`. -/
noncomputable def schrodinger (W : E → ℝ)
    (hW : ∀ u : (freeHamiltonian E).domain, MemLp (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume) :
    L2 E →ₗ.[ℂ] L2 E := addOn (freeHamiltonian E) (mulOp W hW)

/-! ## Finite sums of Coulomb terms -/

theorem eLpNorm_term (hv : Orthonormal ℝ v) (u : (freeHamiltonian E).domain) :
    eLpNorm (fun x => (((√(rho v a x))⁻¹ : ℝ) : ℂ) * (u : L2 E) x) 2 volume ≤
      ENNReal.ofReal (2 * √(⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re) := by
  have hk := freeHamiltonian_nonneg u
  set k := (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re
  have hmeas : AEStronglyMeasurable (fun x => (((√(rho v a x))⁻¹ : ℝ) : ℂ) * (u : L2 E) x) volume := by
    have h1 : Measurable fun x => (√(rho v a x))⁻¹ := by
      have : Continuous (rho v a) := by unfold rho coord; fun_prop
      exact (this.sqrt.measurable).inv
    exact (Complex.measurable_ofReal.comp h1).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have h1 : eLpNorm (fun x => (((√(rho v a x))⁻¹ : ℝ) : ℂ) * (u : L2 E) x) 2 volume ^ (2 : ℝ) =
      ∫⁻ x, ENNReal.ofReal (‖(u : L2 E) x‖ ^ 2 / rho v a x) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) two_pos.le, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_two, mul_pow, inv_pow,
      Real.sq_sqrt (rho_nonneg x), div_eq_inv_mul]
  have h2 : ENNReal.ofReal (4 * k) = ENNReal.ofReal (2 * √k) ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) two_pos.le, Real.rpow_two, mul_pow,
      Real.sq_sqrt hk]
    norm_num
  have h3 := hardy_domain (a := a) hv u
  rw [← h1, h2] at h3
  exact (ENNReal.rpow_le_rpow_iff two_pos).mp h3

variable {I : Type*} [Fintype I]

/-- `W` is a finite sum of terms `κ_i / |y_i|` with `y_i` three relative coordinates. -/
structure IsCoulombSum (W : E → ℝ) (κ : I → ℝ) (v : I → Fin 3 → E) (a : I → Fin 3 → ℝ) : Prop where
  orth : ∀ i, Orthonormal ℝ (v i)
  eq : ∀ x, W x = ∑ i, κ i * (√(rho (v i) (a i) x))⁻¹

variable {κ : I → ℝ} {v : I → Fin 3 → E} {a : I → Fin 3 → ℝ}

theorem IsCoulombSum.memLp_and_bound (h : IsCoulombSum W κ v a) (u : (freeHamiltonian E).domain) :
    MemLp (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume ∧
      eLpNorm (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume ≤
        ENNReal.ofReal ((∑ i, |κ i|) * (2 * √(⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re)) := by
  set k := (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re
  let F : I → E → ℂ := fun i x => (((√(rho (v i) (a i) x))⁻¹ : ℝ) : ℂ) * (u : L2 E) x
  have hF : ∀ i, eLpNorm (F i) 2 volume ≤ ENNReal.ofReal (2 * √k) := fun i =>
    eLpNorm_term (h.orth i) u
  have he : (fun x => (W x : ℂ) * (u : L2 E) x) = ∑ i, (κ i : ℂ) • F i := by
    funext x
    rw [h.eq, Finset.sum_apply]
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by simp only [F, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hb : eLpNorm (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume ≤
      ENNReal.ofReal ((∑ i, |κ i|) * (2 * √k)) := by
    rw [he, sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine (eLpNorm_sum_le one_le_two).trans
      (sum_le_sum fun i _ => ?_)
    rw [eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg _)]
    refine mul_le_mul' (le_of_eq ?_) (hF i)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hb.trans_lt ENNReal.ofReal_lt_top), hb⟩

theorem IsCoulombSum.norm_mulOp_sq_le (h : IsCoulombSum W κ v a) (u : (freeHamiltonian E).domain) :
    ‖mulOp W (fun u => (h.memLp_and_bound u).1) u‖ ^ 2 ≤
      4 * (∑ i, |κ i|) ^ 2 * (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re := by
  have hk := freeHamiltonian_nonneg u
  set k := (⟪(u : L2 E), freeHamiltonian E u⟫_ℂ).re
  have hK : 0 ≤ ∑ i, |κ i| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖mulOp W (fun u => (h.memLp_and_bound u).1) u‖ ≤ (∑ i, |κ i|) * (2 * √k) := by
    change ‖MemLp.toLp _ (h.memLp_and_bound u).1‖ ≤ _
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.memLp_and_bound u).2
  calc _ ≤ ((∑ i, |κ i|) * (2 * √k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 4 * (∑ i, |κ i|) ^ 2 * k := by rw [mul_pow, mul_pow, Real.sq_sqrt hk]; ring

/-- **Kato's theorem** for a finite sum of Coulomb terms. -/
theorem IsCoulombSum.main (h : IsCoulombSum W κ v a) :
    IsSelfAdjoint (schrodinger W fun u => (h.memLp_and_bound u).1) ∧
      ∀ u : (freeHamiltonian E).domain, -(∑ i, |κ i|) ^ 2 * ‖(u : L2 E)‖ ^ 2 ≤
        (⟪(u : L2 E), schrodinger W (fun u => (h.memLp_and_bound u).1) u⟫_ℂ).re := by
  set K := ∑ i, |κ i|
  have key := isSelfAdjoint_and_bound (freeHamiltonian_isSelfAdjoint (E := E))
    freeHamiltonian_nonneg (mulOp W fun u => (h.memLp_and_bound u).1) mulOp_symm
    (C := 4 * K ^ 2) (by positivity) h.norm_mulOp_sq_le
  refine ⟨key.1, fun u => ?_⟩
  have := key.2 u
  calc _ = -(4 * K ^ 2 / 4) * ‖(u : L2 E)‖ ^ 2 := by ring
    _ ≤ _ := this

/-! ## Atoms and molecules -/

section Molecule

variable {N M : ℕ}

/-- Configurations of `N` electrons in `ℝ³`. -/
abbrev Config (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)

/-- Position of electron `i`. -/
def pos (x : Config N) (i : Fin N) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun c => x (i, c)

/-- Pairs of electrons, each counted once. -/
abbrev Pairs (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- The Coulomb potential of `N` electrons and nuclei with charges `Z` at `R`. -/
noncomputable def coulomb (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ)
    (x : Config N) : ℝ :=
  -∑ i, ∑ k, Z k / ‖pos x i - R k‖ + g * ∑ p : Pairs N, 1 / ‖pos x p.1.1 - pos x p.1.2‖

theorem coulomb_isCoulombSum (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ) :
    IsCoulombSum (I := (Fin N × Fin M) ⊕ Pairs N) (coulomb (N := N) Z R g)
      (Sum.elim (fun q => -Z q.2) fun _ => g / √2)
      (Sum.elim (fun q c => EuclideanSpace.single (q.1, c) 1)
        fun p c => (√2)⁻¹ • (EuclideanSpace.single (p.1.1, c) 1 - EuclideanSpace.single (p.1.2, c) 1))
      (Sum.elim (fun q c => R q.2 c) fun _ _ => 0) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have h3 : (√2⁻¹ : ℝ) ^ 2 = 2⁻¹ := Real.sq_sqrt (by norm_num)
  constructor
  · rintro (q | ⟨p, hp⟩)
    · rw [orthonormal_iff_ite]
      intro c c'
      simp [EuclideanSpace.inner_single_left, Pi.single_apply, Prod.ext_iff, eq_comm]
    · have hne := hp.ne
      rw [orthonormal_iff_ite]
      intro c c'
      simp only [Sum.elim_inr, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        inner_sub_right, EuclideanSpace.inner_single_left, map_one, one_mul]
      by_cases h : c = c'
      · subst h
        simp [Pi.single_apply, Prod.ext_iff, hne, hne.symm]
        field_simp
        linarith
      · simp [Pi.single_apply, Prod.ext_iff, h, Ne.symm h]
  · intro x
    have e1 : ∀ q : Fin N × Fin M, √(rho (fun c => EuclideanSpace.single (q.1, c) (1 : ℝ))
        (fun c => R q.2 c) x) = ‖pos x q.1 - R q.2‖ := by
      intro q
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      simp [coord, pos, EuclideanSpace.inner_single_left]
    have e2 : ∀ p : Pairs N, √(rho (fun c => (√2)⁻¹ • (EuclideanSpace.single (p.1.1, c) (1 : ℝ) -
        EuclideanSpace.single (p.1.2, c) 1)) (fun _ => 0) x) =
        (√2)⁻¹ * ‖pos x p.1.1 - pos x p.1.2‖ := by
      intro p
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), mul_sum]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      simp only [coord, pos, real_inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left,
        map_one, one_mul, sub_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, h2, h3]
    rw [Fintype.sum_sum_type, coulomb, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, e2]
    congr 1
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [e1 (i, k)]; ring
    · rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_inv, inv_inv]
      field_simp

/-- The Coulomb Hamiltonian of an atom or molecule, on `{f ∈ L² | Δ f ∈ L²}`. -/
noncomputable def molecularHamiltonian (N : ℕ) (Z : Fin M → ℝ)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ) : L2 (Config N) →ₗ.[ℂ] L2 (Config N) :=
  schrodinger (coulomb Z R g) fun u => ((coulomb_isCoulombSum Z R g).memLp_and_bound u).1

/-- What the Hamiltonian does: `H u = -Δ u + V u`, with `Δ` the distributional Laplacian. -/
theorem molecularHamiltonian_apply (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ)
    (u : (molecularHamiltonian N Z R g).domain) : ∃ A B : L2 (Config N),
      molecularHamiltonian N Z R g u = A + B ∧ distr A = -Δ (distr (u : L2 (Config N))) ∧
      B =ᵐ[volume] fun x => (coulomb Z R g x : ℂ) * (u : L2 (Config N)) x :=
  ⟨_, _, rfl, distr_freeHamiltonian u, mulOp_coe u⟩

/-- **Kato's theorem.** The Coulomb Hamiltonian of any atom or molecule is self-adjoint. -/
theorem molecular_isSelfAdjoint (N : ℕ) (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (g : ℝ) : IsSelfAdjoint (molecularHamiltonian N Z R g) := (coulomb_isCoulombSum Z R g).main.1

/-- **Stability of the first kind.** The energy is at least `-(N Σ|Z_k| + N²|g|)²`, wherever the
nuclei are. -/
theorem molecular_bounded_below (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (g : ℝ) (u : (molecularHamiltonian N Z R g).domain) :
    -(N * ∑ k, |Z k| + N ^ 2 * |g|) ^ 2 * ‖(u : L2 (Config N))‖ ^ 2 ≤
      (⟪(u : L2 (Config N)), molecularHamiltonian N Z R g u⟫_ℂ).re := by
  refine le_trans ?_ ((coulomb_isCoulombSum (N := N) Z R g).main.2 u)
  refine mul_le_mul_of_nonneg_right (neg_le_neg (pow_le_pow_left₀
    (sum_nonneg fun _ _ => abs_nonneg _) ?_ 2)) (sq_nonneg _)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, abs_neg, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : |g / √2| ≤ |g| := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr one_le_two)
  have h2 : (Fintype.card (Pairs N) : ℝ) ≤ N ^ 2 := by
    have := Fintype.card_subtype_le fun p : Fin N × Fin N => p.1 < p.2
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at this
    exact_mod_cast this
  gcongr

end Molecule

end PhysChem.Quantum
