import PhysChem.Coulomb

/-!
# Rayleigh–Ritz: finite-basis energies

The ground state energy of `T` is the infimum of `⟪u, T u⟫ / ‖u‖²` over its domain. The Ritz energy
of a finite-dimensional space `V` of trial functions is the infimum over `V`.

* `groundEnergy_le_ritzEnergy`: every Ritz energy is an upper bound.
* `exists_ritz_vector`, `ritzEnergy_le_of_secular`: the Ritz energy is attained, and is the lowest
  solution `e` of the secular equation `⟪v, T u⟫ = e ⟪v, u⟫` for all `v ∈ V`.
* `tendsto_ritzEnergy`: growing spaces that are dense in the graph norm give convergence.
* `molecular_ritz_tendsto`: for atoms and molecules, a sequence `φ` in the domain suffices as soon as
  the functions `(l - Δ) φ_k` span a dense subspace of `L²`, for one `l > 0`.
* `exists_complete_schwartz`: such sequences exist, and can consist of Schwartz functions.

No convergence rate is claimed, and the infimum need not be attained in the limit.
-/

namespace PhysChem.Quantum

open Filter Topology MeasureTheory Module
open scoped InnerProductSpace SchwartzMap

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H}

/-- Energy expectation `⟪u, T u⟫ / ‖u‖²`. -/
noncomputable def energy (T : H →ₗ.[ℂ] H) (u : T.domain) : ℝ :=
  (⟪(u : H), T u⟫_ℂ).re / ‖(u : H)‖ ^ 2

noncomputable def groundEnergy (T : H →ₗ.[ℂ] H) : ℝ := ⨅ u : {u : T.domain // u ≠ 0}, energy T u

/-- The lowest energy in a space `V` of trial functions. -/
noncomputable def ritzEnergy (T : H →ₗ.[ℂ] H) (V : Submodule ℂ T.domain) : ℝ :=
  ⨅ u : {u : V // u ≠ 0}, energy T u

/-- `⟪u, T u⟫ ≥ c ‖u‖²` for some `c`. -/
def BoundedBelow (T : H →ₗ.[ℂ] H) : Prop :=
  ∃ c : ℝ, ∀ u : T.domain, c * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), T u⟫_ℂ).re

theorem BoundedBelow.le_energy (hT : BoundedBelow T) :
    ∃ c : ℝ, ∀ u : T.domain, u ≠ 0 → c ≤ energy T u := by
  obtain ⟨c, hc⟩ := hT
  refine ⟨c, fun u hu => ?_⟩
  have : 0 < ‖(u : H)‖ := norm_pos_iff.mpr fun h => hu (Subtype.ext h)
  exact (le_div_iff₀ (by positivity)).mpr (hc u)

theorem groundEnergy_le_energy (hT : BoundedBelow T) {u : T.domain} (hu : u ≠ 0) :
    groundEnergy T ≤ energy T u := by
  obtain ⟨c, hc⟩ := hT.le_energy
  exact ciInf_le ⟨c, by rintro _ ⟨u, rfl⟩; exact hc _ u.2⟩ (⟨u, hu⟩ : {u : T.domain // u ≠ 0})

theorem ritzEnergy_le_energy (hT : BoundedBelow T) {V : Submodule ℂ T.domain} {u : T.domain}
    (hV : u ∈ V) (hu : u ≠ 0) : ritzEnergy T V ≤ energy T u := by
  obtain ⟨c, hc⟩ := hT.le_energy
  exact ciInf_le (f := fun u : {u : V // u ≠ 0} => energy T u)
    ⟨c, by rintro _ ⟨u, rfl⟩; exact hc _ fun h => u.2 (Subtype.ext h)⟩
    ⟨⟨u, hV⟩, fun h => hu (congrArg Subtype.val h)⟩

/-- **Upper bound.** -/
theorem groundEnergy_le_ritzEnergy (hT : BoundedBelow T) (V : Submodule ℂ T.domain) [Nontrivial V] :
    groundEnergy T ≤ ritzEnergy T V := by
  have : Nonempty {u : V // u ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  exact le_ciInf fun u => groundEnergy_le_energy hT fun h => u.2 (Subtype.ext h)

/-- Enlarging the basis lowers the energy. -/
theorem ritzEnergy_anti (hT : BoundedBelow T) {V W : Submodule ℂ T.domain} [Nontrivial V]
    (h : V ≤ W) : ritzEnergy T W ≤ ritzEnergy T V := by
  have : Nonempty {u : V // u ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  exact le_ciInf fun u => ritzEnergy_le_energy hT (h u.1.2) fun h => u.2 (Subtype.ext h)

/-- The lowest eigenvalue of a Hermitian form `⟪τ x, ι y⟫` on a finite-dimensional space. -/
theorem exists_secular [CompleteSpace H] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [Nontrivial F] (τ ι : F →ₗ[ℂ] H)
    (h : ∀ x y, ⟪τ x, ι y⟫_ℂ = ⟪ι x, τ y⟫_ℂ) : ∃ u : F, u ≠ 0 ∧ ∀ v,
      ⟪ι v, τ u⟫_ℂ =
        ((⨅ x : {x : F // x ≠ 0}, (⟪ι x, τ x⟫_ℂ).re / ‖(x : F)‖ ^ 2 : ℝ) : ℂ) * ⟪v, u⟫_ℂ := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨ι', hι⟩ : ∃ ι' : F →L[ℂ] H, ∀ x, ι' x = ι x :=
    ⟨LinearMap.toContinuousLinearMap ι, fun _ => rfl⟩
  obtain ⟨S, hS, hS'⟩ : ∃ S : F →ₗ[ℂ] F, (∀ x y : F, ⟪S x, y⟫_ℂ = ⟪τ x, ι y⟫_ℂ) ∧
      ∀ x y : F, ⟪x, S y⟫_ℂ = ⟪ι x, τ y⟫_ℂ := by
    refine ⟨(ContinuousLinearMap.adjoint ι' : H →ₗ[ℂ] F) ∘ₗ τ, fun x y => ?_, fun x y => ?_⟩
    · rw [← hι]; exact ContinuousLinearMap.adjoint_inner_left ι' y (τ x)
    · rw [← hι]; exact ContinuousLinearMap.adjoint_inner_right ι' x (τ y)
  have hsym : S.IsSymmetric := fun x y => by rw [hS, hS', h]
  obtain ⟨u, hu⟩ := hsym.hasEigenvalue_iInf_of_finiteDimensional.exists_hasEigenvector
  refine ⟨u, hu.2, fun v => ?_⟩
  rw [← hS', hu.apply_eq_smul, inner_smul_right]
  simp only [hS, h]
  rfl

/-- **Secular equation.** In a finite basis the Ritz energy is attained, by a vector that solves
`⟪v, T u⟫ = e ⟪v, u⟫` for all `v ∈ V`. -/
theorem exists_ritz_vector [CompleteSpace H] (hs : IsSymm T) (V : Submodule ℂ T.domain)
    [FiniteDimensional ℂ V] [Nontrivial V] : ∃ u ∈ V, u ≠ 0 ∧ energy T u = ritzEnergy T V ∧
      ∀ v ∈ V, ⟪(v : H), T u⟫_ℂ = (ritzEnergy T V : ℂ) * ⟪(v : H), (u : H)⟫_ℂ := by
  obtain ⟨u, hu, hsec⟩ := exists_secular (F := V) (T.toFun ∘ₗ V.subtype)
    (T.domain.subtype ∘ₗ V.subtype) fun x y => hs (x : T.domain) (y : T.domain)
  have hsec' : ∀ v ∈ V, ⟪(v : H), T (u : T.domain)⟫_ℂ =
      (ritzEnergy T V : ℂ) * ⟪(v : H), ((u : T.domain) : H)⟫_ℂ := fun v hv => hsec ⟨v, hv⟩
  have hne : (u : T.domain) ≠ 0 := fun h => hu (Subtype.ext h)
  refine ⟨u, u.2, hne, ?_, hsec'⟩
  have hpos : 0 < ‖((u : T.domain) : H)‖ := norm_pos_iff.mpr fun h => hne (Subtype.ext h)
  rw [energy, hsec' u u.2, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  have : (((‖((u : T.domain) : H)‖ : ℝ) : ℂ) ^ 2).re = ‖((u : T.domain) : H)‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact (div_eq_iff (by positivity)).mpr (congrArg (ritzEnergy T V * ·) this)

/-- Any solution of the secular equation has energy at least the Ritz energy. -/
theorem ritzEnergy_le_of_secular (hT : BoundedBelow T) {V : Submodule ℂ T.domain} {u : T.domain}
    (hV : u ∈ V) (hu : u ≠ 0) {e : ℝ}
    (h : ∀ v ∈ V, ⟪(v : H), T u⟫_ℂ = (e : ℂ) * ⟪(v : H), (u : H)⟫_ℂ) : ritzEnergy T V ≤ e := by
  refine (ritzEnergy_le_energy hT hV hu).trans_eq ?_
  have hpos : 0 < ‖(u : H)‖ := norm_pos_iff.mpr fun h => hu (Subtype.ext h)
  rw [energy, h u hV, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  have : (((‖(u : H)‖ : ℝ) : ℂ) ^ 2).re = ‖(u : H)‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact (div_eq_iff (by positivity)).mpr (congrArg (e * ·) this)

/-- **Convergence.** -/
theorem tendsto_ritzEnergy (hT : BoundedBelow T) {V : ℕ → Submodule ℂ T.domain} (hV : Monotone V)
    (hd : ∀ u : T.domain, ∀ ε > 0, ∃ n, ∃ v ∈ V n, ‖(v : H) - u‖ < ε ∧ ‖T v - T u‖ < ε) :
    Tendsto (fun n => ritzEnergy T (V n)) atTop (𝓝 (groundEnergy T)) := by
  rcases isEmpty_or_nonempty {u : T.domain // u ≠ 0} with he | hne
  · have h1 : ∀ n, ritzEnergy T (V n) = groundEnergy T := fun n => by
      have : IsEmpty {u : V n // u ≠ 0} :=
        ⟨fun u => he.false ⟨u, fun h => u.2 (Subtype.ext h)⟩⟩
      rw [ritzEnergy, groundEnergy, Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]
    simp only [h1, tendsto_const_nhds]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨⟨u, hu⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (groundEnergy T) hε)
  choose n v hv h1 h2 using fun k : ℕ => hd u (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have t1 : Tendsto (fun k => (v k : H)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (h1 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto (fun k => T (v k)) atTop (𝓝 (T u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (h2 k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu' : (u : H) ≠ 0 := fun h => hu (Subtype.ext h)
  have t3 : Tendsto (fun k => energy T (v k)) atTop (𝓝 (energy T u)) :=
    ((Complex.continuous_re.tendsto _).comp (t1.inner t2)).div (t1.norm.pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu'))
  obtain ⟨k, hk1, hk2⟩ := ((t3.eventually_lt_const hlt).and (t1.eventually_ne hu')).exists
  have hk0 : v k ≠ 0 := fun h => hk2 (by rw [h]; rfl)
  refine ⟨n k, fun m hm => ?_⟩
  have hmem : v k ∈ V m := hV hm (hv k)
  have : Nontrivial (V m) := ⟨⟨⟨v k, hmem⟩, 0, fun h => hk0 (congrArg Subtype.val h)⟩⟩
  have l1 := groundEnergy_le_ritzEnergy hT (V m)
  have l2 := (ritzEnergy_le_energy hT hmem hk0).trans_lt hk1
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- The span of the first `n` basis functions. -/
def basisSpan {D : Submodule ℂ H} (φ : ℕ → D) (n : ℕ) : Submodule ℂ D :=
  Submodule.span ℂ (φ '' Set.Iio n)

instance {D : Submodule ℂ H} (φ : ℕ → D) (n : ℕ) : FiniteDimensional ℂ (basisSpan φ n) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio n).image φ)

theorem basisSpan_mono {D : Submodule ℂ H} (φ : ℕ → D) : Monotone (basisSpan φ) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem exists_mem_basisSpan {D : Submodule ℂ H} (φ : ℕ → D) {v : D}
    (hv : v ∈ Submodule.span ℂ (Set.range φ)) : ∃ n, v ∈ basisSpan φ n := by
  have h : Submodule.span ℂ (Set.range φ) ≤ ⨆ n, basisSpan φ n :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (k + 1)
        (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)
  exact (Submodule.mem_iSup_of_directed _ (basisSpan_mono φ).directed_le).mp (h hv)

/-- A basis that is complete for `A + l` is complete for `A + B` in the graph norm. -/
theorem graph_dense {A : H →ₗ.[ℂ] H} (hpos : ∀ u : A.domain, 0 ≤ (⟪(u : H), A u⟫_ℂ).re)
    (B : A.domain →ₗ[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ u : A.domain, ‖B u‖ ^ 2 ≤ C * (⟪(u : H), A u⟫_ℂ).re) {l : ℝ} (hl : 0 < l)
    (φ : ℕ → A.domain)
    (hφ : Dense (Submodule.span ℂ (Set.range fun k => A (φ k) + (l : ℂ) • (φ k : H)) : Set H))
    (u : A.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ v ∈ basisSpan φ n, ‖(v : H) - u‖ < ε ∧ ‖addOn A B v - addOn A B u‖ < ε := by
  let L : A.domain →ₗ[ℂ] H := A.toFun + (l : ℂ) • A.domain.subtype
  have hL : ∀ u, L u = A u + (l : ℂ) • (u : H) := fun _ => rfl
  set M := 1 + l⁻¹ + C with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨y, hy, hyu⟩ := Metric.mem_closure_iff.mp (hφ (L u)) (ε / (2 * M)) (by positivity)
  have hr : (Set.range fun k => A (φ k) + (l : ℂ) • (φ k : H)) = L '' Set.range φ := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨n, hn⟩ := exists_mem_basisSpan φ hv
  refine ⟨n, v, hn, ?_⟩
  set w := v - u with hw
  set δ := ε / (2 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLw : ‖L w‖ < δ := by rw [hw, map_sub, ← dist_eq_norm, dist_comm]; exact hyu
  have hsq := norm_add_smul_sq (A := A) l w
  rw [← hL] at hsq
  have hk := hpos w
  have hlk : 0 ≤ l * (⟪(w : H), A w⟫_ℂ).re := mul_nonneg hl.le hk
  have hLsq : ‖L w‖ ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hLw (norm_nonneg _) two_ne_zero
  have h1 : ‖A w‖ < δ := lt_of_pow_lt_pow_left₀ 2 hδ0.le (by nlinarith [sq_nonneg (l * ‖(w : H)‖)])
  have h2 : l * ‖(w : H)‖ < δ :=
    lt_of_pow_lt_pow_left₀ 2 hδ0.le (by nlinarith [sq_nonneg ‖A w‖])
  have h3 : ‖(w : H)‖ < l⁻¹ * δ := by rwa [inv_mul_eq_div, lt_div_iff₀' hl]
  have h4 : (⟪(w : H), A w⟫_ℂ).re ≤ l⁻¹ * δ * δ :=
    ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul h3.le h1.le (norm_nonneg _) (by positivity))
  have h5 : ‖B w‖ ≤ (C + l⁻¹) * δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hl' : 0 < l⁻¹ := by positivity
    calc _ ≤ C * (l⁻¹ * δ * δ) := (hB w).trans (mul_le_mul_of_nonneg_left h4 hC)
      _ ≤ ((C + l⁻¹) * δ) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hC hl'.le) (sq_nonneg δ), sq_nonneg (C * δ),
          sq_nonneg (l⁻¹ * δ)]
  have h6 : M * δ = ε / 2 := by rw [hδ]; field_simp
  have h7 : (1 + (C + l⁻¹)) * δ = ε / 2 := by rw [← h6, hM]; ring
  constructor
  · change ‖(w : H)‖ < ε
    have : l⁻¹ * δ ≤ M * δ := mul_le_mul_of_nonneg_right (by rw [hM]; linarith) hδ0.le
    linarith
  · have e : addOn A B v - addOn A B u = A w + B w := by
      change (A.toFun + B) v - (A.toFun + B) u = (A.toFun + B) w
      rw [hw, map_sub]
    rw [e]
    calc _ ≤ ‖A w‖ + ‖B w‖ := norm_add_le _ _
      _ < ε := by linarith

end Abstract

/-! ## Atoms and molecules -/

section Molecule

variable {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ)

theorem molecular_boundedBelow : BoundedBelow (molecularHamiltonian N Z R g) :=
  ⟨_, molecular_bounded_below Z R g⟩

/-- **Upper bound** for atoms and molecules, for any space of trial functions. -/
theorem molecular_ritz_upper (V : Submodule ℂ (molecularHamiltonian N Z R g).domain)
    [Nontrivial V] :
    groundEnergy (molecularHamiltonian N Z R g) ≤ ritzEnergy (molecularHamiltonian N Z R g) V :=
  groundEnergy_le_ritzEnergy (molecular_boundedBelow Z R g) V

/-- **Convergence** for atoms and molecules: `φ` is complete if the functions `(l - Δ) φ_k` span a
dense subspace of `L²`. -/
theorem molecular_ritz_tendsto {l : ℝ} (hl : 0 < l) (φ : ℕ → (freeHamiltonian (Config N)).domain)
    (hφ : Dense (Submodule.span ℂ (Set.range fun k =>
      freeHamiltonian (Config N) (φ k) + (l : ℂ) • (φ k : L2 (Config N))) : Set (L2 (Config N)))) :
    Tendsto (fun n => ritzEnergy (molecularHamiltonian N Z R g) (basisSpan φ n)) atTop
      (𝓝 (groundEnergy (molecularHamiltonian N Z R g))) :=
  tendsto_ritzEnergy (molecular_boundedBelow Z R g) (basisSpan_mono φ) fun u _ hε =>
    graph_dense freeHamiltonian_nonneg _ (by positivity)
      (coulomb_isCoulombSum Z R g).norm_mulOp_sq_le hl φ hφ u hε

end Molecule

/-- Complete sequences of Schwartz functions exist. -/
theorem exists_complete_schwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ l : ℝ, 0 < l ∧ ∃ φ : ℕ → (freeHamiltonian E).domain,
      (∀ k, ∃ f : 𝓢(E, ℂ), (φ k : L2 E) = toL2 f) ∧
      Dense (Submodule.span ℂ (Set.range fun k =>
        freeHamiltonian E (φ k) + (l : ℂ) • (φ k : L2 E)) : Set (L2 E)) := by
  have hc : (c₀ : ℂ) ≠ 0 := by exact_mod_cast c₀_pos.ne'
  have hdense : Dense (Set.range (toL2 (E := E))) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (L2 E) := inferInstance
  obtain ⟨t, hts, htc, htd⟩ := hdense.exists_countable_dense_subset
  obtain ⟨w, hw⟩ := htc.exists_eq_range htd.nonempty
  refine ⟨c₀, c₀_pos, fun k => ⟨J (w k), J_mem _⟩, fun k => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hts (hw ▸ Set.mem_range_self k)
    obtain ⟨h, hh⟩ := J_schwartz f
    exact ⟨h, by rw [← hh, hf]⟩
  · refine htd.mono ?_
    rw [hw]
    rintro _ ⟨k, rfl⟩
    have h1 : w k = (c₀ : ℂ)⁻¹ • (freeHamiltonian E ⟨J (w k), J_mem _⟩ + (c₀ : ℂ) • J (w k)) := by
      rw [free_J, ← smul_add, sub_add_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end PhysChem.Quantum
