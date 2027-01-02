import PhysChem.Hydrogen

/-!
# Explicit upper bounds from a Gaussian, and helium

* `integral_pos_prod`: integrals of products of orbitals factor.
* `gauss_coulomb`, `relIso`: the nuclear attraction of a Gaussian, and the electron repulsion by rotating
  to relative coordinates.
* `atom_upper`: an explicit upper bound for the ground state energy of an atom with `N` electrons.
* `fermi_le_of_symmetric`: two electrons of opposite spin may share a symmetric orbital part.
* `two_electron_atom`, `helium_bounds`: two-sided bounds, with spin and the Pauli principle.

The bounds are rigorous, not accurate: one Gaussian per electron above, independent electrons below.
-/

namespace PhysChem.Quantum
open MeasureTheory Filter Topology Set Module
open scoped SchwartzMap LineDeriv InnerProductSpace Real ENNReal NNReal
variable {N M q : ℕ}

/-- Configuration space as a product of `N` copies of space. -/
theorem curry_preserving : MeasurePreserving (fun (x : Fin N × Fin 3 → ℝ) (i : Fin N) (c : Fin 3) => x (i, c))
    volume volume := by
  have hm : Measurable fun (x : Fin N × Fin 3 → ℝ) (i : Fin N) (c : Fin 3) => x (i, c) := by fun_prop
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => (volume : Measure ℝ).toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hts using hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i => hts i ▸ MeasurableSet.univ_pi fun c => ht i c (mem_univ c))]
  have e : (fun (x : Fin N × Fin 3 → ℝ) (i : Fin N) (c : Fin 3) => x (i, c)) ⁻¹' Set.pi univ s =
      Set.pi univ fun p : Fin N × Fin 3 => t p.1 p.2 := by
    ext x; simp [← hts, Set.mem_pi]
  rw [e, volume_pi, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hts i, Measure.pi_pi]

theorem pos_preserving : MeasurePreserving (fun (x : Config N) (i : Fin N) => pos x i) volume volume := by
  have h1 := (curry_preserving (N := N)).comp (PiLp.volume_preserving_ofLp (Fin N × Fin 3))
  exact (volume_preserving_pi fun _ : Fin N => PiLp.volume_preserving_toLp (Fin 3)).comp h1

/-- Fubini for products of orbitals. -/
theorem integral_pos_prod (φ : Fin N → R3 → ℝ) :
    ∫ x : Config N, ∏ i, φ i (pos x i) = ∏ i, ∫ y, φ i y := by
  rw [← integral_fintype_prod_volume_eq_prod φ]
  refine pos_preserving.integral_comp ?_ fun y : Fin N → R3 => ∏ i, φ i (y i)
  let e : Config N ≃L[ℝ] (Fin N → R3) := ContinuousLinearEquiv.ofBijective
    (ContinuousLinearMap.pi fun i => posL i) (by
      refine LinearMap.ker_eq_bot.mpr fun x y h => ?_
      ext p; exact congrFun (congrArg WithLp.ofLp (congrFun h p.1)) p.2) (by
      refine LinearMap.range_eq_top.mpr fun y => ⟨WithLp.toLp 2 fun p => y p.1 p.2, ?_⟩
      funext i; ext c; rfl)
  exact e.toHomeomorph.measurableEmbedding

theorem ball3 : (volume : Measure R3).real (Metric.ball 0 1) = 4 * π / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]; ring

theorem integral_radial (f : ℝ → ℝ) : ∫ y : R3, f ‖y‖ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [integral_fun_norm_addHaar, ball3]
  simp; ring

/-- `∫ exp(-b|y|²) = (π/b) √(π/b)`. -/
theorem gauss_norm {b : ℝ} (hb : 0 < b) : ∫ y : R3, Real.exp (-b * ‖y‖ ^ 2) = π / b * √(π / b) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have h : 0 < π / b := by positivity
  rw [Real.sqrt_eq_rpow, show (finrank ℝ R3 : ℝ) / 2 = 1 + 1 / 2 by simp; norm_num, Real.rpow_add h,
    Real.rpow_one]

/-- `∫ exp(-b|y|²)/|y| = 2π/b`. -/
theorem gauss_coulomb {b : ℝ} (hb : 0 < b) : ∫ y : R3, 1 / ‖y‖ * Real.exp (-b * ‖y‖ ^ 2) = 2 * π / b := by
  rw [integral_radial fun r => 1 / r * Real.exp (-b * r ^ 2)]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := b) two_pos (by norm_num) hb
  have e : ∫ r in Ioi (0 : ℝ), r ^ 2 * (1 / r * Real.exp (-b * r ^ 2)) =
      ∫ r in Ioi (0 : ℝ), r ^ (1 : ℝ) * Real.exp (-b * r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have : (r : ℝ) ≠ 0 := (mem_Ioi.mp hr).ne'
    simp only [Real.rpow_one, Real.rpow_two]; field_simp
  rw [e, h]
  norm_num [Real.rpow_neg_one]; field_simp; norm_num

/-! ## Rotation to relative coordinates -/

/-- `x_i ↦ (x_i - x_j)/√2`, `x_j ↦ (x_i + x_j)/√2`. -/
noncomputable def relMap (i j : Fin N) (x : Config N) : Config N :=
  WithLp.toLp 2 fun p => if p.1 = i then (x (i, p.2) - x (j, p.2)) / √2 else
    if p.1 = j then (x (i, p.2) + x (j, p.2)) / √2 else x p

theorem norm_relMap {i j : Fin N} (h : i ≠ j) (x : Config N) : ‖relMap i j x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_add i j h (fun k _ hk => by
    simp [relMap, hk.1, hk.2]) (by simp) (by simp)]
  simp only [relMap, if_true, if_neg h.symm, Real.norm_eq_abs, sq_abs, div_pow]
  rw [Real.sq_sqrt zero_le_two]; ring

noncomputable def relIso {i j : Fin N} (h : i ≠ j) : Config N ≃ₗᵢ[ℝ] Config N :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := relMap i j
      map_add' := fun x y => by
        ext p; simp only [relMap, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext p; simp only [relMap, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      norm_map' := norm_relMap h } rfl

theorem pos_relIso {i j : Fin N} (h : i ≠ j) (x : Config N) :
    pos (relIso h x) i = (√2)⁻¹ • (pos x i - pos x j) := by
  ext c
  change relMap i j x (i, c) = _
  simp [relMap, pos]; ring

theorem int_relIso {i j : Fin N} (h : i ≠ j) (F : Config N → ℝ) :
    ∫ x, F (relIso h x) = ∫ x, F x :=
  (relIso h).measurePreserving.integral_comp (relIso h).toHomeomorph.measurableEmbedding F

/-! ## The Gaussian trial function -/

theorem norm_sq_pos (x : Config N) : ‖x‖ ^ 2 = ∑ i, ‖pos x i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl

/-- `exp(-α |x|²)`. -/
noncomputable def gaussT (N : ℕ) {α : ℝ} (hα : 0 < α) : 𝓢(Config N, ℂ) :=
  expS (fun x => α * ‖x‖ ^ 2)
    ((Function.HasTemperateGrowth.const α).mul (Function.hasTemperateGrowth_norm_sq _))
    ⟨2 * α, α, by positivity, fun x => by nlinarith [mul_nonneg hα.le (sq_nonneg (‖x‖ - 1))]⟩

theorem gaussT_sq {α : ℝ} (hα : 0 < α) (x : Config N) :
    ‖gaussT N hα x‖ ^ 2 = Real.exp (-(2 * α) * ‖x‖ ^ 2) := by
  rw [gaussT, expS_apply, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  rw [← Complex.ofReal_neg, Complex.ofReal_re]; push_cast; ring

theorem gaussT_sq_prod {α : ℝ} (hα : 0 < α) (x : Config N) :
    ‖gaussT N hα x‖ ^ 2 = ∏ i, Real.exp (-(2 * α) * ‖pos x i‖ ^ 2) := by
  rw [gaussT_sq, norm_sq_pos, Finset.mul_sum, Real.exp_sum]

theorem gaussT_kin {α : ℝ} (hα : 0 < α) :
    (kin (toL2 (gaussT N hα))).toReal = 3 * N * α * ‖toL2 (gaussT N hα)‖ ^ 2 := by
  have hc : ∀ j, (fun x : Config N => x j).HasTemperateGrowth := fun j =>
    (EuclideanSpace.proj j : Config N →L[ℝ] ℝ).hasTemperateGrowth
  have hl : ∀ (j : Fin N × Fin 3) (x : Config N) (t : ℝ), (x + t • cb N j) j = x j + t := fun j x t => by
    simp [cb]
  obtain ⟨-, -, k1, k2⟩ := trial_kin (u := fun x : Config N => α * ‖x‖ ^ 2)
    ((Function.HasTemperateGrowth.const α).mul (Function.hasTemperateGrowth_norm_sq _))
    ⟨2 * α, α, by positivity, fun x => by nlinarith [mul_nonneg hα.le (sq_nonneg (‖x‖ - 1))]⟩
    (cb N) (F := fun j x => 2 * α * x j) (D := fun _ _ => 2 * α)
    (fun j => (Function.HasTemperateGrowth.const _).mul (hc j)) (fun j x => by
      have e : (fun t : ℝ => α * ‖x + t • cb N j‖ ^ 2) =
          fun t => α * (‖x‖ ^ 2 + 2 * t * x j + t ^ 2) := by
        funext t
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, (cb N).orthonormal.1 j]
        simp only [cb, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
        simp only [conj_trivial, one_mul, mul_one, Real.norm_eq_abs, sq_abs]; ring
      rw [e]
      have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x j)).const_add (‖x‖ ^ 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).pow 2)
      refine (h1.const_mul α).congr_deriv ?_
      simp; ring) (fun j x => by
      simp only [hl]
      exact (((hasDerivAt_id (0 : ℝ)).const_add (x j)).const_mul (2 * α)).congr_deriv (by simp))
  rw [← k1] at k2
  have h2 : ∫ x : Config N, (∑ _j : Fin N × Fin 3, 2 * α) * ‖gaussT N hα x‖ ^ 2 =
      6 * N * α * ‖toL2 (gaussT N hα)‖ ^ 2 := by
    rw [integral_const_mul, ← toL2_norm_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  change (kin (toL2 (gaussT N hα))).toReal = (∫ x : Config N, (∑ _j : Fin N × Fin 3, 2 * α) *
    ‖gaussT N hα x‖ ^ 2) - (kin (toL2 (gaussT N hα))).toReal at k2
  rw [h2] at k2
  linarith

/-- `⟨1/|x_i|⟩ = 2 √(2α/π)`. -/
noncomputable def mi (α : ℝ) : ℝ := 2 * √(2 * α / π)

theorem mi_pos {α : ℝ} (hα : 0 < α) : 0 < mi α := by unfold mi; positivity

theorem gaussT_attr {α : ℝ} (hα : 0 < α) (i : Fin N) :
    ∫ x : Config N, 1 / ‖pos x i‖ * ‖gaussT N hα x‖ ^ 2 = mi α * ‖toL2 (gaussT N hα)‖ ^ 2 := by
  have hb : 0 < 2 * α := by positivity
  have e1 : ∀ x : Config N, 1 / ‖pos x i‖ * ‖gaussT N hα x‖ ^ 2 =
      ∏ k, (if k = i then 1 / ‖pos x k‖ else 1) * Real.exp (-(2 * α) * ‖pos x k‖ ^ 2) := fun x => by
    rw [gaussT_sq_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  have e2 := integral_pos_prod (N := N) fun k y =>
    (if k = i then 1 / ‖y‖ else 1) * Real.exp (-(2 * α) * ‖y‖ ^ 2)
  have e3 : ∀ k : Fin N, ∫ y : R3, (if k = i then 1 / ‖y‖ else 1) * Real.exp (-(2 * α) * ‖y‖ ^ 2) =
      (if k = i then mi α else 1) * ∫ y : R3, Real.exp (-(2 * α) * ‖y‖ ^ 2) := fun k => by
    by_cases h : k = i
    · simp only [if_pos h]
      rw [gauss_coulomb hb, gauss_norm hb, mi]
      have h3 : √(2 * α / π) * √(π / (2 * α)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : 2 * α / π * (π / (2 * α)) = 1 := by field_simp
        rw [this, Real.sqrt_one]
      linear_combination (-(2 * π / (2 * α))) * h3
    · simp [if_neg h]
  simp only [e1]
  rw [e2, Finset.prod_congr rfl fun k _ => e3 k, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), toL2_norm_sq]
  simp only [gaussT_sq_prod]
  rw [integral_pos_prod fun _ y => Real.exp (-(2 * α) * ‖y‖ ^ 2)]

theorem integrable_of_integral_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hn; rw [integral_undef hn] at h; exact lt_irrefl _ h

/-- `⟨1/|x_i - x_j|⟩ = ⟨1/|x_i|⟩ / √2`. -/
theorem gaussT_rep {α : ℝ} (hα : 0 < α) {i j : Fin N} (h : i ≠ j) :
    ∫ x : Config N, 1 / ‖pos x i - pos x j‖ * ‖gaussT N hα x‖ ^ 2 =
      mi α / √2 * ‖toL2 (gaussT N hα)‖ ^ 2 := by
  have h1 := (int_relIso h fun x => 1 / ‖pos x i‖ * ‖gaussT N hα x‖ ^ 2).trans (gaussT_attr hα i)
  have e : ∀ x : Config N, 1 / ‖pos (relIso h x) i‖ * ‖gaussT N hα (relIso h x)‖ ^ 2 =
      √2 * (1 / ‖pos x i - pos x j‖ * ‖gaussT N hα x‖ ^ 2) := fun x => by
    rw [gaussT_sq, gaussT_sq, LinearIsometryEquiv.norm_map, pos_relIso, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div, mul_inv, inv_inv, one_div, mul_assoc]
  simp only [e] at h1
  rw [integral_const_mul] at h1
  have h2 : √2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff h2, ← h1, mul_comm]

theorem gaussT_ne {α : ℝ} (hα : 0 < α) : toL2 (gaussT N hα) ≠ 0 := expS_ne_zero _ _

/-- The energy of the Gaussian for an atom. -/
theorem gaussT_energy {α : ℝ} (hα : 0 < α) (Z g : ℝ) :
    (kin (toL2 (gaussT N hα))).toReal + vint (fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0))
        (toL2 (gaussT N hα)) =
      (3 * N * α - (N * Z - g * Fintype.card (Pairs N) / √2) * mi α) * ‖toL2 (gaussT N hα)‖ ^ 2 := by
  have hn : 0 < ‖toL2 (gaussT N hα)‖ ^ 2 := by have := norm_pos_iff.mpr (gaussT_ne (N := N) hα); positivity
  have hm := mi_pos hα
  have i1 : ∀ i : Fin N, Integrable fun x : Config N => 1 / ‖pos x i‖ * ‖gaussT N hα x‖ ^ 2 := fun i =>
    integrable_of_integral_pos (by rw [gaussT_attr]; positivity)
  have i2 : ∀ p : Pairs N, Integrable fun x : Config N =>
      1 / ‖pos x p.1.1 - pos x p.1.2‖ * ‖gaussT N hα x‖ ^ 2 := fun p =>
    integrable_of_integral_pos (by rw [gaussT_rep hα p.2.ne]; positivity)
  rw [fullPot_eq, vint_sub (repulsion_formBdd g) (attraction_formBdd _ _) (kin_ne_top _), vint_toL2,
    vint_toL2, gaussT_kin]
  have h1 : ∫ x : Config N, repulsion g x * ‖gaussT N hα x‖ ^ 2 =
      g * (Fintype.card (Pairs N) * (mi α / √2 * ‖toL2 (gaussT N hα)‖ ^ 2)) := by
    simp only [repulsion, mul_assoc, Finset.sum_mul]
    rw [integral_const_mul, integral_finsetSum _ fun p _ => i2 p,
      Finset.sum_congr rfl fun p _ => gaussT_rep hα p.2.ne]
    simp
  have h2 : ∫ x : Config N, attraction (fun _ : Fin 1 => Z) (fun _ => 0) x * ‖gaussT N hα x‖ ^ 2 =
      Z * (N * (mi α * ‖toL2 (gaussT N hα)‖ ^ 2)) := by
    have e : ∀ x : Config N, attraction (fun _ : Fin 1 => Z) (fun _ => 0) x * ‖gaussT N hα x‖ ^ 2 =
        Z * ∑ i, 1 / ‖pos x i‖ * ‖gaussT N hα x‖ ^ 2 := fun x => by
      simp only [attraction, Finset.sum_mul, Finset.mul_sum, Finset.univ_unique, Finset.sum_singleton,
        sub_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => i1 i,
      Finset.sum_congr rfl fun i _ => gaussT_attr hα i]
    simp
  rw [h1, h2]; ring

/-- The best exponent. -/
theorem gauss_optimal (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧ 3 * N * α - c * mi α = -(2 * c ^ 2 / (3 * π * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨2 * c ^ 2 / (9 * π * N ^ 2), by positivity, ?_⟩
  have h : mi (2 * c ^ 2 / (9 * π * N ^ 2)) = 4 * c / (3 * π * N) := by
    rw [mi, show 2 * (2 * c ^ 2 / (9 * π * N ^ 2)) / π = (2 * c / (3 * π * N)) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
    ring
  rw [h]; field_simp; ring

/-- **Upper bound for atoms** with `N` electrons (Pauli principle not imposed). -/
theorem atom_upper (hN : 0 < N) {Z g : ℝ} (hc : 0 < N * Z - g * Fintype.card (Pairs N) / √2) :
    groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g) ≤
      -(2 * (N * Z - g * Fintype.card (Pairs N) / √2) ^ 2 / (3 * π * N)) := by
  obtain ⟨α, hα, h⟩ := gauss_optimal hN hc
  rw [← h]
  exact groundEnergy_le_schwartz _ _ _ (gaussT_ne hα) (gaussT_energy hα Z g).le

/-! ## Two electrons with opposite spins -/

/-- The singlet `f(x₁,x₂) (↑↓ - ↓↑)`. -/
noncomputable def singlet (f : L2 (Config 2)) : Wave 2 2 := fun s =>
  if s 0 = s 1 then 0 else if s 0 = 0 then f else -f

theorem singlet_antisym {f : L2 (Config 2)} (hf : ∀ σ : Equiv.Perm (Fin 2), swapL σ f = f) :
    Antisym (singlet f) := by
  intro σ s
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases hσ with rfl | rfl
  · have : swapL (1 : Equiv.Perm (Fin 2)) (singlet f s) = singlet f s := by
      simp only [singlet]; split_ifs <;> simp [hf]
    rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul]; exact this
  · simp only [singlet, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]
    generalize s 0 = a
    generalize s 1 = b
    fin_cases a <;> fin_cases b <;> simp [hf]

/-- A symmetric function of two electrons bounds the fermionic ground state energy. -/
theorem fermi_le_of_symmetric {g : ℝ} (hg : 0 ≤ g) {v : R3 → ℝ} (hv : IsPotential 2 v) {f : L2 (Config 2)}
    (h0 : f ≠ 0) (hk : kin f ≠ ⊤) (hf : ∀ σ : Equiv.Perm (Fin 2), swapL σ f = f) {e : ℝ}
    (he : (kin f).toReal + vint (fullPot g v) f ≤ e * ‖f‖ ^ 2) : fermiEnergy 2 2 g v ≤ e := by
  have h1 : ∀ s, singlet f s = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ singlet f s = c • f := fun s => by
    simp only [singlet]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by simp, by simp⟩
    · exact Or.inr ⟨-1, by simp, by simp⟩
  have h2 : ∀ s, (kin (singlet f s)).toReal + vint (fullPot g v) (singlet f s) ≤
      e * ‖singlet f s‖ ^ 2 := fun s => by
    have h3 : ∀ c : ℂ, (kin (c • f)).toReal + vint (fullPot g v) (c • f) ≤ e * ‖c • f‖ ^ 2 := fun c => by
      rw [kin_smul_toReal, vint_smul, norm_smul, mul_pow]
      have := mul_le_mul_of_nonneg_left he (sq_nonneg ‖c‖)
      linarith
    rcases h1 s with h | ⟨c, -, h⟩
    · rw [h]; simpa using h3 0
    · rw [h]; exact h3 c
  have h4 : singlet f ![0, 1] ≠ 0 := by simpa [singlet] using h0
  obtain ⟨c, hc, hn⟩ := exists_normalized (singlet_antisym hf) ⟨_, h4⟩
  have hk' : ∀ s, kin (c • singlet f s) ≠ ⊤ := fun s => by
    rw [kin_smul]
    refine ENNReal.mul_ne_top (by simp) ?_
    rcases h1 s with h | ⟨c, -, h⟩
    · have := kin_smul (0 : ℂ) f
      rw [zero_smul] at this
      rw [h, this]; simp
    · rw [h, kin_smul]; exact ENNReal.mul_ne_top (by simp) hk
  refine (fermiEnergy_le hv hc ((internal_ne_top hg).mpr hk')).trans ?_
  rw [totalEnergy_eq hg hv hk', qform_smul, ← mul_one e, ← hn]
  have h5 : qform (fullPot g v) (singlet f) ≤ e * ∑ s, ‖singlet f s‖ ^ 2 := by
    rw [qform, Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => h2 s
  have := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖c‖)
  linarith

theorem swapL_symm {f : 𝓢(Config N, ℂ)} {σ : Equiv.Perm (Fin N)} (h : ∀ x, f (swapIso σ x) = f x) :
    swapL σ (toL2 f) = toL2 f := by
  refine Lp.ext ?_
  have h1 := (swapIso σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (toL2_coe f)
  filter_upwards [swapL_coe σ (toL2 f), h1, toL2_coe f] with x h2 h3 h4
  simp only [Function.comp_apply] at h3
  rw [h2, h3, h4, h]

theorem gaussT_swap {α : ℝ} (hα : 0 < α) (σ : Equiv.Perm (Fin N)) :
    swapL σ (toL2 (gaussT N hα)) = toL2 (gaussT N hα) :=
  swapL_symm fun x => by
    change Complex.exp _ = Complex.exp _
    simp only [LinearIsometryEquiv.norm_map]

theorem card_pairs_two : Fintype.card (Pairs 2) = 1 := by decide

/-- **Two-electron atoms** (He, Li⁺, ...), with spin and the Pauli principle. -/
theorem two_electron_atom {Z : ℝ} (hZ : 1 ≤ Z) :
    -(Z ^ 2 / 2) ≤ fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => Z) fun _ => 0) ∧
    fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => Z) fun _ => 0) ≤ -((2 * Z - 1 / √2) ^ 2 / (3 * π)) := by
  constructor
  · have h := fermiEnergy_ge (N := 2) (q := 2) (fun _ : Fin 1 => zero_le_one.trans hZ) (fun _ => 0)
      zero_le_one
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h
    push_cast at h; linarith
  · have h1 : 1 / √2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr one_le_two
    obtain ⟨α, hα, h⟩ := gauss_optimal (N := 2) two_pos (c := 2 * Z - 1 / √2) (by linarith)
    have h2 := gaussT_energy (N := 2) hα Z 1
    rw [card_pairs_two] at h2
    refine fermi_le_of_symmetric zero_le_one (nuclear_isPotential _ _) (gaussT_ne hα) (kin_ne_top _)
      (gaussT_swap hα) (h2.le.trans_eq ?_)
    congr 1
    push_cast at h ⊢
    rw [one_mul, h]; ring

/-- **Helium**: `-2 ≤ E ≤ -1.15`, that is between `-4` and `-2.30` Hartree (measured: `-2.90`). -/
theorem helium_bounds : -2 ≤ fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => 2) fun _ => 0) ∧
    fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => 2) fun _ => 0) ≤ -(23 / 20) := by
  obtain ⟨h1, h2⟩ := two_electron_atom one_le_two
  refine ⟨by linarith, h2.trans ?_⟩
  have h3 : 1 / √2 ≤ 0.7072 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1.41421 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h4 := Real.pi_lt_d4
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith

end PhysChem.Quantum
