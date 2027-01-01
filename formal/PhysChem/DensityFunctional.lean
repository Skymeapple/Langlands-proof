import PhysChem.Compactness

/-!
# The exact density functional of Levy and Lieb

`N` identical fermions in `ℝ³` with `q` spin states (`q = 2` for electrons). A wave function is a
family `ψ s ∈ L²(ℝ^{3N})`, one for each spin configuration `s : Fin N → Fin q`.

* `IsFermi ψ`: antisymmetric under exchange of particles (position and spin), and normalised.
* `dens ψ`: the particle density, a measure on `ℝ³` of total mass `N`.
* `internal g ψ`: kinetic energy `⟪ψ, -Δ ψ⟫` plus repulsion `g Σ_{i<j} 1/|x_i - x_j|`, in `[0, ∞]`.
* `levyLieb N q g ρ`: the infimum of `internal` over all fermionic states with density `ρ`. It does not
  depend on the external potential, and is `∞` if there is no such state.
* `levyLieb_attained`: the infimum is attained.
* `groundEnergy_eq_iInf_density`: for every admissible external potential `v` the ground state energy
  is `inf_ρ (levyLieb ρ + ∫ v dρ)`.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Real ENNReal NNReal

abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {N q : ℕ}

/-! ## States -/

variable (N q) in
/-- Wave functions of `N` particles with `q` spin states. -/
abbrev Wave := (Fin N → Fin q) → L2 (Config N)

/-- Exchange of particles: `(swapIso σ x)(i, c) = x(σ⁻¹ i, c)`. -/
noncomputable def swapIso (σ : Equiv.Perm (Fin N)) : Config N ≃ₗᵢ[ℝ] Config N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.prodCongr (Equiv.refl (Fin 3)))

theorem swapIso_apply (σ : Equiv.Perm (Fin N)) (x : Config N) (i : Fin N) (c : Fin 3) :
    swapIso σ x (i, c) = x (σ.symm i, c) := rfl

theorem pos_swapIso (σ : Equiv.Perm (Fin N)) (x : Config N) (i : Fin N) :
    pos (swapIso σ x) i = pos x (σ.symm i) := rfl

/-- `f ↦ f ∘ swapIso σ` on `L²`. -/
noncomputable def swapL (σ : Equiv.Perm (Fin N)) : L2 (Config N) →ₗᵢ[ℂ] L2 (Config N) :=
  Lp.compMeasurePreservingₗᵢ ℂ (swapIso σ) (swapIso σ).measurePreserving

theorem swapL_coe (σ : Equiv.Perm (Fin N)) (f : L2 (Config N)) :
    swapL σ f =ᵐ[volume] fun x => f (swapIso σ x) :=
  Lp.coeFn_compMeasurePreserving f (swapIso σ).measurePreserving

/-- `ψ(x ∘ σ⁻¹, s ∘ σ⁻¹) = sign σ · ψ(x, s)`. -/
def Antisym (ψ : Wave N q) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin q),
    swapL σ (ψ (s ∘ σ.symm)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ s

/-- Normalised antisymmetric wave functions. -/
structure IsFermi (ψ : Wave N q) : Prop where
  antisym : Antisym ψ
  norm : ∑ s, ‖ψ s‖ₑ ^ 2 = 1

theorem antisym_closed : IsClosed {ψ : Wave N q | Antisym ψ} := by
  simp only [Antisym, setOf_forall]
  refine isClosed_iInter fun σ => isClosed_iInter fun s => isClosed_eq ?_ ?_
  · exact (swapL σ).continuous.comp
      (show Continuous fun ψ : Wave N q => ψ (s ∘ σ.symm) from continuous_apply _)
  · exact (show Continuous fun ψ : Wave N q => ψ s from continuous_apply s).const_smul
      ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem isFermi_closed : IsClosed {ψ : Wave N q | IsFermi ψ} := by
  have e : {ψ : Wave N q | IsFermi ψ} =
      {ψ | Antisym ψ} ∩ {ψ | ∑ s, ‖ψ s‖ₑ ^ 2 = 1} := by
    ext ψ; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  refine antisym_closed.inter (isClosed_eq ?_ continuous_const)
  exact continuous_finsetSum _ fun s _ =>
    (ENNReal.continuous_pow 2).comp (continuous_apply s).eNorm

/-! ## Density -/

theorem pos_continuous (i : Fin N) : Continuous fun x : Config N => pos x i := by
  unfold pos; fun_prop

theorem pos_meas (i : Fin N) : Measurable fun x : Config N => pos x i :=
  (pos_continuous i).measurable

/-- `ρ(B) = Σ_i P(x_i ∈ B)`. -/
noncomputable def dens (ψ : Wave N q) : Measure R3 :=
  ∑ s, ∑ i, ((volume : Measure (Config N)).withDensity fun x => ‖ψ s x‖ₑ ^ 2).map fun x => pos x i

theorem lintegral_dens (ψ : Wave N q) {φ : R3 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂(dens ψ) = ∑ s, ∑ i, wint (fun x => φ (pos x i)) (ψ s) := by
  rw [dens, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_map hφ (pos_meas i)]
  refine (lintegral_withDensity_eq_lintegral_mul₀ (meas_sq (ψ s))
    (hφ.comp (pos_meas i)).aemeasurable).trans ?_
  exact lintegral_congr fun x => mul_comm _ _

theorem dens_apply (ψ : Wave N q) {B : Set R3} (hB : MeasurableSet B) :
    dens ψ B = ∑ s, ∑ i, wint (((fun x : Config N => pos x i) ⁻¹' B).indicator fun _ => 1) (ψ s) := by
  rw [← lintegral_indicator_one hB, lintegral_dens ψ (measurable_one.indicator hB)]
  rfl

theorem dens_univ {ψ : Wave N q} (h : IsFermi ψ) : dens ψ univ = N := by
  rw [dens_apply ψ .univ]
  simp only [preimage_univ, indicator_univ, wint_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, h.norm, mul_one]

theorem dens_closed (ρ : Measure R3) : IsClosed {ψ : Wave N q | dens ψ = ρ} := by
  have e : {ψ : Wave N q | dens ψ = ρ} = ⋂ (B : Set R3) (_ : MeasurableSet B), {ψ | dens ψ B = ρ B} := by
    ext ψ
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h B _ => by rw [h], fun h => Measure.ext h⟩
  rw [e]
  refine isClosed_iInter fun B => isClosed_iInter fun hB => isClosed_eq ?_ continuous_const
  simp only [dens_apply _ hB]
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun i _ =>
    (mass_continuous ((pos_meas i) hB)).comp (continuous_apply s)

/-- Far away in configuration space, at least one particle is far away. -/
theorem far_subset (r : ℝ) (hr : 0 ≤ r) (x : Config N) (hx : x ∉ Metric.closedBall (0 : Config N) (N * r)) :
    ∃ i, pos x i ∈ (Metric.closedBall (0 : R3) r)ᶜ := by
  by_contra! h
  refine hx ?_
  have h1 : ∀ i, ‖pos x i‖ ^ 2 ≤ r ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using h i) 2
  have h2 : ‖x‖ ^ 2 = ∑ i, ‖pos x i‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, pos]
    rw [Fintype.sum_prod_type]
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h2]
  calc _ ≤ ∑ _i : Fin N, r ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = (N : ℝ) * r ^ 2 := by simp
    _ ≤ (N * r) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
      exact_mod_cast Nat.le_self_pow two_ne_zero N

theorem tail_le (ψ : Wave N q) (s : Fin N → Fin q) {r : ℝ} (hr : 0 ≤ r) :
    wint ((Metric.closedBall (0 : Config N) (N * r))ᶜ.indicator fun _ => 1) (ψ s) ≤
      dens ψ (Metric.closedBall (0 : R3) r)ᶜ := by
  have hB := (ball_meas (E := R3) r).compl
  rw [dens_apply ψ hB]
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ i, wint _ (ψ s))
    (fun _ _ => zero_le) (Finset.mem_univ s))
  rw [← wint_sum _ fun i => measurable_const.indicator ((pos_meas i) hB)]
  refine wint_mono (fun x => ?_) _
  by_cases hx : x ∈ Metric.closedBall (0 : Config N) (N * r)
  · simp [hx]
  · obtain ⟨i, hi⟩ := far_subset r hr x hx
    rw [indicator_of_mem hx]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [indicator_of_mem (show x ∈ (fun x : Config N => pos x i) ⁻¹'
      (Metric.closedBall (0 : R3) r)ᶜ from hi)]

/-! ## The internal energy and the density functional -/

/-- Repulsion `g Σ_{i<j} 1/|x_i - x_j|`. -/
noncomputable def repulsion (g : ℝ) (x : Config N) : ℝ :=
  g * ∑ p : Pairs N, 1 / ‖pos x p.1.1 - pos x p.1.2‖

theorem repulsion_meas (g : ℝ) : Measurable (repulsion (N := N) g) := by
  refine (Finset.measurable_sum _ fun p _ => ?_).const_mul g
  exact ((pos_meas _).sub (pos_meas _)).norm.const_div 1

/-- Kinetic energy plus repulsion. -/
noncomputable def internal (g : ℝ) (ψ : Wave N q) : ℝ≥0∞ :=
  ∑ s, (kin (ψ s) + wint (fun x => ENNReal.ofReal (repulsion g x)) (ψ s))

theorem internal_lsc (g : ℝ) : LowerSemicontinuous (internal (N := N) (q := q) g) :=
  lowerSemicontinuous_sum fun s _ =>
    have hc : Continuous fun ψ : Wave N q => ψ s := continuous_apply s
    LowerSemicontinuous.add (fun ψ => (kin_lsc (ψ s)).comp (g := fun ψ : Wave N q => ψ s)
      hc.continuousAt) fun ψ => (wint_lsc (repulsion_meas g).ennreal_ofReal (ψ s)).comp
        (g := fun ψ : Wave N q => ψ s) hc.continuousAt

variable (N q) in
/-- **The Levy–Lieb functional.** -/
noncomputable def levyLieb (g : ℝ) (ρ : Measure R3) : ℝ≥0∞ :=
  ⨅ ψ : {ψ : Wave N q // IsFermi ψ ∧ dens ψ = ρ}, internal g ψ.1

theorem levyLieb_le (g : ℝ) {ψ : Wave N q} (h : IsFermi ψ) :
    levyLieb N q g (dens ψ) ≤ internal g ψ :=
  iInf_le (fun φ : {φ : Wave N q // IsFermi φ ∧ dens φ = dens ψ} => internal g φ.1) ⟨ψ, h, rfl⟩

theorem kin_le_internal (g : ℝ) (ψ : Wave N q) (s : Fin N → Fin q) : kin (ψ s) ≤ internal g ψ :=
  le_self_add.trans (Finset.single_le_sum (f := fun s => kin (ψ s) +
    wint (fun x => ENNReal.ofReal (repulsion g x)) (ψ s)) (fun _ _ => zero_le) (Finset.mem_univ s))

/-- **The infimum is attained**, for every density with a finite value. -/
theorem levyLieb_attained {g : ℝ} {ρ : Measure R3} (h : levyLieb N q g ρ ≠ ⊤) :
    ∃ ψ : Wave N q, IsFermi ψ ∧ dens ψ = ρ ∧ internal g ψ = levyLieb N q g ρ := by
  obtain ⟨⟨ψ₀, hf, hρ⟩, h0⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr h)
  have : IsFiniteMeasure ρ := ⟨by rw [← hρ, dens_univ hf]; exact ENNReal.natCast_lt_top N⟩
  set C := internal g ψ₀ + 1 with hC
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨h0.ne, ENNReal.one_ne_top⟩
  let S : Set (Wave N q) := {ψ | IsFermi ψ} ∩ ({ψ | dens ψ = ρ} ∩ {ψ | internal g ψ ≤ C})
  have hτ : Tendsto (fun k : ℕ => ρ (Metric.closedBall (0 : R3) k)ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := ρ)
      (s := fun k : ℕ => (Metric.closedBall (0 : R3) k)ᶜ)
      (fun k => (ball_meas _).compl.nullMeasurableSet)
      (fun a b hab => compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast hab)))
      ⟨0, measure_ne_top _ _⟩
    have h2 : ⋂ k : ℕ, (Metric.closedBall (0 : R3) k)ᶜ = ∅ := by
      rw [← compl_iUnion, Metric.iUnion_closedBall_nat, compl_univ]
    rwa [h2, measure_empty] at h1
  have hK := isCompact_univ_pi fun _ : Fin N → Fin q =>
    isCompact_kin (E := Config N) hCt (fun k => N * (k : ℝ)) hτ
  have hS : IsCompact S := by
    refine hK.of_isClosed_subset (isFermi_closed.inter ((dens_closed ρ).inter
      (lowerSemicontinuous_iff_isClosed_preimage.mp (internal_lsc g) C))) ?_
    rintro ψ ⟨h1, h2, h3⟩ s -
    refine ⟨?_, (kin_le_internal g ψ s).trans h3, fun k => ?_⟩
    · refine (Finset.single_le_sum (f := fun s => ‖ψ s‖ₑ ^ 2) (fun _ _ => zero_le)
        (Finset.mem_univ s)).trans ?_
      rw [h1.norm]; exact le_add_self
    · rw [← (h2 : dens ψ = ρ)]; exact tail_le ψ s (Nat.cast_nonneg k)
  have h00 : ψ₀ ∈ S := ⟨hf, hρ, (le_self_add : internal g ψ₀ ≤ C)⟩
  obtain ⟨ψ, ⟨h1, h2, h3⟩, hmin⟩ :=
    (internal_lsc g).lowerSemicontinuousOn S |>.exists_isMinOn ⟨ψ₀, h00⟩ hS
  refine ⟨ψ, h1, h2, le_antisymm (le_iInf fun ⟨φ, hφ, hφρ⟩ => ?_)
    (iInf_le (fun φ : {φ : Wave N q // IsFermi φ ∧ dens φ = ρ} => internal g φ.1) ⟨ψ, h1, h2⟩)⟩
  rcases le_total (internal g φ) C with hle | hle
  · exact hmin ⟨hφ, hφρ, hle⟩
  · exact (show internal g ψ ≤ C from h3).trans hle

/-! ## External potentials and the ground state energy -/

/-- `|V f|² ≤ C (⟪f, -Δ f⟫ + |f|²)`. -/
def FormBdd (V : Config N → ℝ) : Prop :=
  Measurable V ∧ ∃ C : ℝ≥0, ∀ f, wint (fun x => ‖V x‖ₑ ^ 2) f ≤ C * (kin f + ‖f‖ₑ ^ 2)

variable (N) in
/-- Admissible external potentials. Bounded potentials and Coulomb potentials of nuclei qualify, see
`isPotential_of_bounded` and `nuclear_isPotential`. -/
def IsPotential (v : R3 → ℝ) : Prop :=
  Measurable v ∧ ∀ i : Fin N, FormBdd fun x => v (pos x i)

theorem self_le_sq_add (a : ℝ≥0∞) {δ : ℝ≥0} (hδ : 0 < δ) :
    a ≤ δ * a ^ 2 + (δ⁻¹ : ℝ≥0) := by
  induction a with
  | top => simp [ENNReal.mul_top, hδ.ne']
  | coe a =>
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    have h : (0 : ℝ) < δ := hδ
    have h1 : (δ : ℝ) * (δ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    have h2 : (0 : ℝ) < (δ : ℝ)⁻¹ := by positivity
    have h3 : (δ : ℝ) * (a - (δ : ℝ)⁻¹) ^ 2 = δ * a ^ 2 - 2 * a + (δ : ℝ)⁻¹ := by
      linear_combination ((δ : ℝ)⁻¹ - 2 * a) * h1
    nlinarith [mul_nonneg h.le (sq_nonneg ((a : ℝ) - (δ : ℝ)⁻¹)), a.2]

/-- External energy is controlled by the internal energy. -/
theorem IsPotential.bound {v : R3 → ℝ} (hv : IsPotential N v) (g : ℝ) : ∃ K : ℝ≥0,
    ∀ ψ : Wave N q, IsFermi ψ → ∫⁻ y, ‖v y‖ₑ ∂(dens ψ) ≤ internal g ψ + K := by
  choose C hC using fun i => (hv.2 i).2
  set D : ℝ≥0 := ∑ i, C i with hD
  set δ : ℝ≥0 := (D + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδD : δ * D ≤ 1 := by
    rw [hδ, inv_mul_le_iff₀ (by positivity), mul_one]; exact le_self_add
  refine ⟨1 + N * δ⁻¹, fun ψ hψ => ?_⟩
  rw [lintegral_dens ψ hv.1.eNorm]
  have h1 : ∀ s i, wint (fun x => ‖v (pos x i)‖ₑ) (ψ s) ≤
      (δ * C i : ℝ≥0) * (kin (ψ s) + ‖ψ s‖ₑ ^ 2) + (δ⁻¹ : ℝ≥0) * ‖ψ s‖ₑ ^ 2 := by
    intro s i
    have hm : Measurable fun x : Config N => ‖v (pos x i)‖ₑ ^ 2 := (hv.2 i).1.eNorm.pow_const 2
    refine (wint_mono (fun x => self_le_sq_add _ hδ0) _).trans ?_
    rw [wint_add_weight (hm.const_mul _), wint_const_mul hm]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [ENNReal.coe_mul, mul_assoc]; exact mul_le_mul_right (hC i _) _
    · rw [← wint_one, ← wint_const_mul measurable_const]; simp
  have h2 : ∀ s, ∑ i, wint (fun x => ‖v (pos x i)‖ₑ) (ψ s) ≤
      kin (ψ s) + ‖ψ s‖ₑ ^ 2 + (N * δ⁻¹ : ℝ≥0) * ‖ψ s‖ₑ ^ 2 := fun s => by
    refine (Finset.sum_le_sum fun i _ => h1 s i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum]
    refine add_le_add ?_ (le_of_eq ?_)
    · refine (mul_le_mul_left (ENNReal.coe_le_one_iff.mpr hδD) _).trans_eq (one_mul _)
    · simp [mul_assoc]
  calc _ ≤ ∑ s, (kin (ψ s) + ‖ψ s‖ₑ ^ 2 + (N * δ⁻¹ : ℝ≥0) * ‖ψ s‖ₑ ^ 2) :=
        Finset.sum_le_sum fun s _ => h2 s
    _ = ∑ s, kin (ψ s) + (1 + N * δ⁻¹ : ℝ≥0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hψ.norm, mul_one,
          add_assoc]
        norm_cast
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun s _ => le_self_add) le_rfl

/-- Total energy `⟪ψ, (-Δ + repulsion + Σ v(x_i)) ψ⟫`, for states with finite internal energy. -/
noncomputable def totalEnergy (g : ℝ) (v : R3 → ℝ) (ψ : Wave N q) : ℝ :=
  (internal g ψ).toReal + ∫ y, v y ∂(dens ψ)

variable (N q) in
/-- Ground state energy: infimum over all fermionic states with finite internal energy. -/
noncomputable def fermiEnergy (g : ℝ) (v : R3 → ℝ) : ℝ :=
  ⨅ ψ : {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤}, totalEnergy g v ψ.1

theorem IsPotential.integrable {v : R3 → ℝ} (hv : IsPotential N v) {g : ℝ} {ψ : Wave N q}
    (h : IsFermi ψ) (hi : internal g ψ ≠ ⊤) : Integrable v (dens ψ) := by
  obtain ⟨K, hK⟩ := hv.bound (q := q) g
  exact ⟨hv.1.aestronglyMeasurable, (hK ψ h).trans_lt
    (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hi, ENNReal.coe_lt_top⟩)⟩

variable (q) in
theorem IsPotential.bddBelow {v : R3 → ℝ} (hv : IsPotential N v) (g : ℝ) : ∃ K : ℝ,
    ∀ ψ : Wave N q, IsFermi ψ → internal g ψ ≠ ⊤ → K ≤ totalEnergy g v ψ := by
  obtain ⟨K, hK⟩ := hv.bound (q := q) g
  refine ⟨-K, fun ψ h hi => ?_⟩
  have h1 : ‖∫ y, v y ∂(dens ψ)‖ ≤ (internal g ψ).toReal + K := by
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi, ENNReal.coe_ne_top⟩) (hK ψ h)
    rw [ENNReal.toReal_add hi ENNReal.coe_ne_top, ENNReal.coe_toReal] at h2
    simpa only [ofReal_norm] using h2
  have h3 := neg_abs_le (∫ y, v y ∂(dens ψ))
  rw [Real.norm_eq_abs] at h1
  rw [totalEnergy]; linarith

theorem fermiEnergy_le {v : R3 → ℝ} (hv : IsPotential N v) {g : ℝ} {ψ : Wave N q}
    (h : IsFermi ψ) (hi : internal g ψ ≠ ⊤) : fermiEnergy N q g v ≤ totalEnergy g v ψ := by
  obtain ⟨K, hK⟩ := hv.bddBelow q g
  exact ciInf_le (f := fun ψ : {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤} => totalEnergy g v ψ.1)
    ⟨K, by rintro _ ⟨ψ, rfl⟩; exact hK _ ψ.2.1 ψ.2.2⟩ ⟨ψ, h, hi⟩

/-- **Levy–Lieb variational principle.** The ground state energy is an infimum over densities, of a
functional that does not depend on `v`, plus `∫ v dρ`. -/
theorem groundEnergy_eq_iInf_density {v : R3 → ℝ} (hv : IsPotential N v) (g : ℝ) :
    fermiEnergy N q g v =
      ⨅ ρ : {ρ : Measure R3 // levyLieb N q g ρ ≠ ⊤}, ((levyLieb N q g ρ.1).toReal + ∫ y, v y ∂ρ.1) := by
  have key : ∀ ρ, levyLieb N q g ρ ≠ ⊤ → ∃ ψ : Wave N q, IsFermi ψ ∧ internal g ψ ≠ ⊤ ∧
      dens ψ = ρ ∧ totalEnergy g v ψ = (levyLieb N q g ρ).toReal + ∫ y, v y ∂ρ := fun ρ h => by
    obtain ⟨ψ, h1, h2, h3⟩ := levyLieb_attained h
    exact ⟨ψ, h1, h3 ▸ h, h2, by rw [totalEnergy, h2, h3]⟩
  have fin : ∀ ψ : Wave N q, IsFermi ψ → internal g ψ ≠ ⊤ → levyLieb N q g (dens ψ) ≠ ⊤ :=
    fun ψ h hi => ne_top_of_le_ne_top hi (levyLieb_le g h)
  rcases isEmpty_or_nonempty {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤} with he | hne
  · have : IsEmpty {ρ : Measure R3 // levyLieb N q g ρ ≠ ⊤} :=
      ⟨fun ρ => by obtain ⟨ψ, h1, h2, -⟩ := key ρ.1 ρ.2; exact he.false ⟨ψ, h1, h2⟩⟩
    rw [fermiEnergy, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]
  have : Nonempty {ρ : Measure R3 // levyLieb N q g ρ ≠ ⊤} :=
    hne.map fun ψ => ⟨dens ψ.1, fin _ ψ.2.1 ψ.2.2⟩
  obtain ⟨K, hK⟩ := hv.bddBelow q g
  refine le_antisymm (le_ciInf fun ρ => ?_) (le_ciInf fun ψ => ?_)
  · obtain ⟨ψ, h1, h2, -, h3⟩ := key ρ.1 ρ.2
    rw [← h3]; exact fermiEnergy_le hv h1 h2
  · refine (ciInf_le (f := fun ρ : {ρ : Measure R3 // levyLieb N q g ρ ≠ ⊤} =>
      (levyLieb N q g ρ.1).toReal + ∫ y, v y ∂ρ.1) ⟨K, ?_⟩ ⟨dens ψ.1, fin _ ψ.2.1 ψ.2.2⟩).trans ?_
    · rintro _ ⟨ρ, rfl⟩
      obtain ⟨ψ, h1, h2, -, h3⟩ := key ρ.1 ρ.2
      exact (hK ψ h1 h2).trans_eq h3
    · exact add_le_add (ENNReal.toReal_mono ψ.2.2 (levyLieb_le g ψ.2.1)) le_rfl

end PhysChem.Quantum
