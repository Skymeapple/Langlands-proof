import PhysChem.Gaussian

/-!
# A lower bound for helium that uses the electron repulsion

For `N` electrons around a nucleus of charge `Z`, and `0 ≤ κ`, `3κ < Z`:

`-Δ - Σ Z/|x_i| + κ (3N-1)/|x| ≥ -(N Z²/4 - Z κ + κ²)`, with `|x|² = Σ |x_i|²`.

Proof: complete the square with `F = ∇(Σ (Z/2)|x_i| - κ |x|)`. For two electrons
`1/|x₁ - x₂| ≥ 1/(√2 |x|)`, so `κ = 1/(5√2)` gives helium `E ≥ -1.738` instead of `-2`.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Set Module
open scoped SchwartzMap LineDeriv InnerProductSpace Real ENNReal NNReal

variable {N M q : ℕ}

/-! ## From a weight inequality to energies -/

theorem integral_le_toReal_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ)]

theorem energy_ge_of_weight {V W : Config N → ℝ} (hV : FormBdd V) {c : ℝ} (hc : 0 ≤ c) {f : L2 (Config N)}
    (hf : kin f ≠ ⊤) (h : wint (fun x => ENNReal.ofReal (W x)) f ≤ kin f + ENNReal.ofReal c * ‖f‖ₑ ^ 2)
    (hVW : ∀ᵐ x, -V x ≤ W x) : -c * ‖f‖ ^ 2 ≤ (kin f).toReal + vint V f := by
  have hi := hV.integrable hf
  have h1 : ∫ x, -(V x * ‖f x‖ ^ 2) ≤ (wint (fun x => ENNReal.ofReal (W x)) f).toReal := by
    refine (integral_le_toReal_lintegral hi.neg).trans (ENNReal.toReal_mono ?_ (lintegral_mono_ae ?_))
    · refine ne_top_of_le_ne_top ?_ h
      exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)⟩
    · filter_upwards [hVW] with x hx
      rw [Pi.neg_apply, ← ofReal_norm_sq, ← ENNReal.ofReal_mul' (by positivity), ← neg_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (by positivity))
  have h2 : (wint (fun x => ENNReal.ofReal (W x)) f).toReal ≤ (kin f).toReal + c * ‖f‖ ^ 2 := by
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)⟩) h).trans_eq ?_
    rw [ENNReal.toReal_add hf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc, ENNReal.toReal_pow, toReal_eNorm]
  rw [integral_neg] at h1
  change _ ≤ _ + ∫ x, V x * ‖f x‖ ^ 2
  linarith

/-- A lower bound for the quadratic form bounds the energy of fermions. -/
theorem fermiEnergy_ge_of_form {g : ℝ} (hg : 0 ≤ g) {v : R3 → ℝ} (hv : IsPotential N v) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : L2 (Config N), kin f ≠ ⊤ → -c * ‖f‖ ^ 2 ≤ (kin f).toReal + vint (fullPot g v) f) :
    -c ≤ fermiEnergy N q g v := by
  refine Real.le_iInf (fun ψ => ?_) (by linarith)
  have hk := (internal_ne_top hg).mp ψ.2.2
  rw [totalEnergy_eq hg hv hk, qform, ← mul_one (-c : ℝ), ← ψ.2.1.sum_norm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => h _ (hk s)

/-- The same for the operator of M2. -/
theorem groundEnergy_ge_of_form {g c : ℝ} {Z : Fin M → ℝ} {R : Fin M → R3}
    (h : ∀ f : L2 (Config N), kin f ≠ ⊤ → -c * ‖f‖ ^ 2 ≤ (kin f).toReal + vint (fullPot g (nuclear Z R)) f) :
    -c ≤ groundEnergy (molecularHamiltonian N Z R g) := by
  refine le_groundEnergy fun u => ?_
  rw [operator_energy]
  refine h _ ?_
  rw [kin_domain (u : (freeHamiltonian (Config N)).domain)]; exact ENNReal.ofReal_ne_top

/-! ## The distance from the origin in configuration space -/

/-- `(|x|² + ε)^(-1/2)`. -/
noncomputable def qx (ε : ℝ) (x : Config N) : ℝ := (√(‖x‖ ^ 2 + ε))⁻¹

theorem qx_pos {ε : ℝ} (hε : 0 < ε) (x : Config N) : 0 < qx ε x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem qx_sq {ε : ℝ} (hε : 0 < ε) (x : Config N) : (‖x‖ ^ 2 + ε) * qx ε x ^ 2 = 1 := by
  rw [qx, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

theorem qx_temperate {ε : ℝ} (hε : 0 < ε) : (qx (N := N) ε).HasTemperateGrowth := by
  have h1 : (fun x : Config N => (1 + ‖(√ε)⁻¹ • x‖ ^ 2) ^ (-(1 / 2) : ℝ)).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Config N) (-(1 / 2))).comp
      ((Function.HasTemperateGrowth.const (√ε)⁻¹).smul Function.HasTemperateGrowth.id')
  have h2 : qx (N := N) ε = fun x => (√ε)⁻¹ * (1 + ‖(√ε)⁻¹ • x‖ ^ 2) ^ (-(1 / 2) : ℝ) := by
    funext x
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hε.le, qx,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hε.le]
    congr 3
    field_simp; ring
  rw [h2]
  exact (Function.HasTemperateGrowth.const _).mul h1

theorem coordN_temperate (j : Fin N × Fin 3) : (fun x : Config N => x j).HasTemperateGrowth :=
  (EuclideanSpace.proj j : Config N →L[ℝ] ℝ).hasTemperateGrowth

theorem coord_line (j : Fin N × Fin 3) (x : Config N) (t : ℝ) : (x + t • cb N j) j = x j + t := by
  simp [cb]

theorem norm_line (j : Fin N × Fin 3) (x : Config N) (t : ℝ) :
    ‖x + t • cb N j‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, (cb N).orthonormal.1 j]
  simp only [cb, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul, mul_one, Real.norm_eq_abs, sq_abs]; ring

theorem dirx_deriv {ε : ℝ} (hε : 0 < ε) (j : Fin N × Fin 3) (x : Config N) :
    HasDerivAt (fun t : ℝ => (x + t • cb N j) j * qx ε (x + t • cb N j))
      (qx ε x - x j ^ 2 * qx ε x ^ 3) 0 := by
  have h0 : 0 < ‖x‖ ^ 2 + ε := by positivity
  have h1 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 + ε) (2 * x j) 0 := by
    have a1 := (((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x j)).const_add (‖x‖ ^ 2)).fun_add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).add_const ε
    refine HasDerivAt.congr_deriv (f := fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x j + t ^ 2 + ε) a1 ?_
    simp
  have h2 := (h1.sqrt (by simpa using h0.ne')).fun_inv (by simpa using (Real.sqrt_pos.mpr h0).ne')
  have h3 : HasDerivAt (fun t : ℝ => x j + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  simp only [qx, coord_line, norm_line]
  refine (h3.fun_mul h2).congr_deriv ?_
  have hs := Real.sqrt_pos.mpr h0
  have hs2 := Real.sq_sqrt h0.le
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp
  ring

/-! ## The inequality -/

theorem sum_coord_sq (x : Config N) : ∑ j, x j ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- `Σ_i |x_i|²/ρ_i ≥ √(|x|²+ε) - N √ε`, with `ρ_i = √(|x_i|² + ε)`. -/
theorem sum_radial_ge (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (x : Config N) :
    1 - N * √ε * qx ε x ≤ (∑ i, ‖pos x i‖ ^ 2 * qi ε i 0 x) * qx ε x := by
  have hq := qx_pos hε x
  have h1 : ∀ i, √(‖pos x i‖ ^ 2 + ε) - √ε ≤ ‖pos x i‖ ^ 2 * qi ε i 0 x := fun i => by
    have h2 : 0 < ‖pos x i‖ ^ 2 + ε := by positivity
    have h3 := Real.sqrt_pos.mpr h2
    have h4 : √ε ≤ √(‖pos x i‖ ^ 2 + ε) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖pos x i‖])
    rw [qi, sub_zero, ← div_eq_mul_inv, le_div_iff₀ h3]
    nlinarith [Real.sq_sqrt h2.le, Real.sq_sqrt hε.le, Real.sqrt_pos.mpr hε]
  have h5 : √(‖x‖ ^ 2 + ε) ≤ ∑ i, √(‖pos x i‖ ^ 2 + ε) := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, ?_⟩
    refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _)
    have h6 : ∀ i : Fin N, √(‖pos x i‖ ^ 2 + ε) ^ 2 = ‖pos x i‖ ^ 2 + ε := fun i =>
      Real.sq_sqrt (by positivity)
    simp only [h6, Finset.sum_add_distrib, ← norm_sq_pos]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simp; nlinarith
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_sub_distrib] at h7
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  have h8 : √(‖x‖ ^ 2 + ε) * qx ε x = 1 := by
    rw [qx, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have := mul_le_mul_of_nonneg_right (show √(‖x‖ ^ 2 + ε) - N * √ε ≤ ∑ i, ‖pos x i‖ ^ 2 * qi ε i 0 x by
    linarith) hq.le
  linarith

/-- The field and its square. -/
theorem atomField_sq {Z κ ε : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hε : 0 < ε) (x : Config N) :
    ∑ j : Fin N × Fin 3, (Z / 2 * dir ε j.1 0 j.2 x - κ * (x j * qx ε x)) ^ 2 ≤
      N * Z ^ 2 / 4 - Z * κ + κ ^ 2 + Z * κ * (N * √ε * qx ε x) := by
  have e : ∀ j : Fin N × Fin 3, (Z / 2 * dir ε j.1 0 j.2 x - κ * (x j * qx ε x)) ^ 2 =
      Z ^ 2 / 4 * dir ε j.1 0 j.2 x ^ 2 - Z * κ * qx ε x * (x j ^ 2 * qi ε j.1 0 x) +
        κ ^ 2 * qx ε x ^ 2 * x j ^ 2 := fun j => by
    have : dir ε j.1 0 j.2 x = x j * qi ε j.1 0 x := by simp [dir, pos]
    rw [this]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord_sq]
  have h1 : ∑ j : Fin N × Fin 3, dir ε j.1 0 j.2 x ^ 2 ≤ N := by
    rw [Fintype.sum_prod_type]
    simp only [sum_dir_sq hε]
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
    have := mul_nonneg hε.le (sq_nonneg (qi ε i 0 x)); linarith
  have h2 : ∑ j : Fin N × Fin 3, x j ^ 2 * qi ε j.1 0 x = ∑ i, ‖pos x i‖ ^ 2 * qi ε i 0 x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ y, x (i, y) ^ 2 * qi ε i 0 x = _
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]; simp [pos]
  have h3 := sum_radial_ge hN hε x
  have h4 := qx_sq hε x
  have h5 : ‖x‖ ^ 2 * qx ε x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sq_nonneg (qx ε x))]
  rw [h2]
  have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Z ^ 2 / 4)
  have h7 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hZ hκ)
  have h8 := mul_le_mul_of_nonneg_left h5 (sq_nonneg κ)
  linarith

/-- The regularised weight. -/
noncomputable def atomWeight (Z κ ε : ℝ) (x : Config N) : ℝ :=
  Z * ∑ i, qi ε i 0 x - κ * ((3 * N - 1) * qx ε x + ε * qx ε x ^ 3) - Z * κ * (N * √ε * qx ε x)

theorem atom_const_nonneg {Z κ : ℝ} (hN : 0 < N) : 0 ≤ N * Z ^ 2 / 4 - Z * κ + κ ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [sq_nonneg (κ - Z / 2), mul_nonneg (sub_nonneg.mpr hN1) (sq_nonneg Z)]

theorem atom_schwartz_reg {Z κ ε : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hsmall : 3 * κ + Z * κ * √ε ≤ Z) (f : 𝓢(Config N, ℂ)) :
    wint (fun x => ENNReal.ofReal (atomWeight Z κ ε x)) (toL2 f) ≤
      kin (toL2 f) + ENNReal.ofReal (N * Z ^ 2 / 4 - Z * κ + κ ^ 2) * ‖toL2 f‖ₑ ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC := atom_const_nonneg (Z := Z) (κ := κ) hN
  let F : Fin N × Fin 3 → Config N → ℝ := fun j x => Z / 2 * dir ε j.1 0 j.2 x - κ * (x j * qx ε x)
  let D : Fin N × Fin 3 → Config N → ℝ := fun j x =>
    Z / 2 * (qi ε j.1 0 x - (pos x j.1 - 0) j.2 ^ 2 * qi ε j.1 0 x ^ 3) -
      κ * (qx ε x - x j ^ 2 * qx ε x ^ 3)
  have hF : ∀ j, (F j).HasTemperateGrowth := fun j =>
    ((Function.HasTemperateGrowth.const _).mul (dir_temperate hε j.1 0 j.2)).sub
      ((Function.HasTemperateGrowth.const _).mul ((coordN_temperate j).mul (qx_temperate hε)))
  have hD : ∀ j x, HasDerivAt (fun t : ℝ => F j (x + t • cb N j)) (D j x) 0 := fun j x =>
    ((dir_deriv hε j.1 0 j.2 x).const_mul _).fun_sub ((dirx_deriv hε j x).const_mul _)
  choose i1 i2 hid using fun j => field_identity (hF j) (hD j) f
  have i3 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i1 j
  have i4 : Integrable fun x => (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i2 j
  have h1 : ∫ x, (∑ j, D j x) * ‖f x‖ ^ 2 = ∑ j, ∫ x, D j x * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i1 j
  have h2 : ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 = ∑ j, ∫ x, F j x ^ 2 * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i2 j
  have hk : (kin (toL2 f)).toReal = ∑ j, ∫ x, ⟪∂_{cb N j} f x, ∂_{cb N j} f x⟫_ℝ := by
    rw [kin_schwartz (cb N), ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      real_inner_self_nonneg)]
  have h4 : 0 ≤ ∑ j, ∫ x, ‖∂_{cb N j} f x + F j x • f x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
  rw [← hk, ← h1, ← h2] at h4
  have hDs : ∀ x, ∑ j, D j x = Z / 2 * ∑ i, (2 * qi ε i 0 x + ε * qi ε i 0 x ^ 3) -
      κ * ((3 * N - 1) * qx ε x + ε * qx ε x ^ 3) := fun x => by
    have e1 : ∑ j : Fin N × Fin 3, (qi ε j.1 0 x - (pos x j.1 - 0) j.2 ^ 2 * qi ε j.1 0 x ^ 3) =
        ∑ i, (2 * qi ε i 0 x + ε * qi ε i 0 x ^ 3) := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => sum_dir_deriv hε i 0 x
    have e2 : ∑ j : Fin N × Fin 3, (qx ε x - x j ^ 2 * qx ε x ^ 3) =
        (3 * N - 1) * qx ε x + ε * qx ε x ^ 3 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_coord_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (-qx ε x) * qx_sq hε x
    simp only [D, Finset.sum_sub_distrib (f := fun j : Fin N × Fin 3 => Z / 2 * _), ← Finset.mul_sum]
    rw [e1, e2]
  let C := N * Z ^ 2 / 4 - Z * κ + κ ^ 2
  have hff := integrable_sq f
  have hpt : ∀ x, atomWeight Z κ ε x * ‖f x‖ ^ 2 ≤
      (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 + C * ‖f x‖ ^ 2 := fun x => by
    rw [← sub_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h5 := atomField_sq hN hZ hκ hε x
    have h6 : Z * ∑ i, qi ε i 0 x ≤ Z / 2 * ∑ i, (2 * qi ε i 0 x + ε * qi ε i 0 x ^ 3) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_nonneg hZ (mul_nonneg hε.le (pow_nonneg (qi_pos hε i 0 x).le 3))
      linarith
    rw [hDs, atomWeight]
    change ∑ j, F j x ^ 2 ≤ _ at h5
    simp only [C]; linarith
  have hW0 : ∀ x : Config N, 0 ≤ atomWeight Z κ ε x := fun x => by
    have hq := qx_pos hε x
    have h5 : ∀ i, qx ε x ≤ qi ε i 0 x := fun i => by
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
      have := Finset.single_le_sum (f := fun i => ‖pos x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [sub_zero, norm_sq_pos]; linarith
    have h6 : N * qx ε x ≤ ∑ i, qi ε i 0 x := by
      refine le_trans (by simp) (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i)
    have h7 : ε * qx ε x ^ 3 ≤ qx ε x := by
      have h8 : ε * qx ε x ^ 2 ≤ 1 := by
        have := qx_sq hε x; nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg (qx ε x))]
      nlinarith [mul_le_mul_of_nonneg_right h8 hq.le]
    have h9 := mul_le_mul_of_nonneg_left h6 hZ
    have h10 := mul_le_mul_of_nonneg_left h7 hκ
    have h11 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by linarith : (0 : ℝ) ≤ N) hq.le)
    rw [atomWeight]; linarith
  have i5 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := i3.sub i4
  have i6 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 +
      C * ‖f x‖ ^ 2 := i5.add (hff.const_mul C)
  have h12 : ∫ x, ((∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 + C * ‖f x‖ ^ 2) ≤
      (kin (toL2 f)).toReal + C * ‖toL2 f‖ ^ 2 := by
    rw [integral_add i5 (hff.const_mul C), integral_sub i3 i4, integral_const_mul, ← toL2_norm_sq]
    linarith
  rw [← ofReal_norm_sq', ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_toReal (kin_ne_top f),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hC (sq_nonneg _))]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h12)
  rw [ofReal_integral_eq_lintegral_ofReal i6 (Eventually.of_forall fun x =>
    (mul_nonneg (hW0 x) (sq_nonneg _)).trans (hpt x))]
  refine lintegral_mono_ae ?_
  filter_upwards [toL2_coe f] with x hx
  rw [hx, ← ofReal_norm_sq, ← ENNReal.ofReal_mul (hW0 x)]
  exact ENNReal.ofReal_le_ofReal (hpt x)

/-- The limiting weight. -/
noncomputable def atomWeight₀ (Z κ : ℝ) (x : Config N) : ℝ :=
  Z * ∑ i, 1 / ‖pos x i‖ - κ * ((3 * N - 1) * (1 / ‖x‖))

theorem qi_tendsto {ε : ℕ → ℝ} (hlim : Tendsto ε atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (√(r ^ 2 + ε n))⁻¹) atTop (𝓝 (1 / r)) := by
  have h1 : Tendsto (fun n => r ^ 2 + ε n) atTop (𝓝 (r ^ 2)) := by
    simpa using tendsto_const_nhds.add hlim
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  rw [Real.sqrt_sq hr.le] at h2
  rw [one_div]; exact h2.inv₀ hr.ne'

theorem atomWeight_tendsto (Z κ : ℝ) {ε : ℕ → ℝ} (hlim : Tendsto ε atTop (𝓝 0)) {x : Config N} (hN : 0 < N)
    (hx : ∀ i, pos x i ≠ 0) : Tendsto (fun n => atomWeight Z κ (ε n) x) atTop (𝓝 (atomWeight₀ Z κ x)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr fun h => hx ⟨0, hN⟩ (by rw [h]; rfl)
  have h1 : Tendsto (fun n => qx (ε n) x) atTop (𝓝 (1 / ‖x‖)) := qi_tendsto hlim hx0
  have h2 : ∀ i, Tendsto (fun n => qi (ε n) i 0 x) atTop (𝓝 (1 / ‖pos x i‖)) := fun i => by
    have := qi_tendsto hlim (norm_pos_iff.mpr (hx i))
    simpa only [qi, sub_zero] using this
  have h3 := ((tendsto_finsetSum Finset.univ fun i _ => h2 i).const_mul Z).sub
    (((h1.const_mul (3 * (N : ℝ) - 1)).add (hlim.mul (h1.pow 3))).const_mul κ)
  have h4 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h4
  have h5 := h3.sub (((h4.const_mul (N : ℝ)).mul h1).const_mul (Z * κ))
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at h5
  exact h5

theorem atom_ineq {Z κ : ℝ} (hN : 0 < N) (hκ : 0 ≤ κ) (hκZ : 3 * κ < Z) (f : L2 (Config N)) :
    wint (fun x => ENNReal.ofReal (atomWeight₀ Z κ x)) f ≤
      kin f + ENNReal.ofReal (N * Z ^ 2 / 4 - Z * κ + κ ^ 2) * ‖f‖ₑ ^ 2 := by
  have hZ : 0 ≤ Z := by linarith
  have hm : ∀ i : Fin N, Measurable fun x : Config N => pos x i := pos_meas
  have hW : Measurable (atomWeight₀ (N := N) Z κ) :=
    ((Finset.measurable_sum _ fun i _ => (hm i).norm.const_div 1).const_mul Z).sub
      (((measurable_norm.const_div 1).const_mul _).const_mul κ)
  refine form_ineq_of_schwartz hW.ennreal_ofReal ENNReal.ofReal_ne_top (fun φ => ?_) f
  let d : ℝ := ((Z - 3 * κ) / (Z * κ + 1)) ^ 2
  have hp : 0 < Z * κ + 1 := by positivity
  have hd : 0 < d := pow_pos (div_pos (by linarith) hp) 2
  let ε : ℕ → ℝ := fun n => d * (1 / ((n : ℝ) + 1))
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d
    rw [mul_zero] at h; exact h
  have hsmall : ∀ n, 3 * κ + Z * κ * √(ε n) ≤ Z := fun n => by
    have h1 : √(ε n) ≤ (Z - 3 * κ) / (Z * κ + 1) := by
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg (by linarith) hp.le, ?_⟩
      refine mul_le_of_le_one_right hd.le ?_
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [le_div_iff₀ hp] at h1
    have := Real.sqrt_nonneg (ε n)
    linarith
  calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (atomWeight Z κ (ε n) x) * ‖toL2 φ x‖ₑ ^ 2) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_all_iff.mpr fun i => pos_ne_ae i 0] with x hx
        exact (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (atomWeight_tendsto Z κ hlim hN hx))
          (Or.inr (by simp))).liminf_eq.ge
    _ ≤ liminf (fun n => wint (fun x => ENNReal.ofReal (atomWeight Z κ (ε n) x)) (toL2 φ)) atTop :=
        lintegral_liminf_le' fun n => by
          have hc : Continuous (atomWeight (N := N) Z κ (ε n)) := by
            have a := fun i : Fin N => (qi_temperate (hε n) i 0).1.continuous
            have b := (qx_temperate (N := N) (hε n)).1.continuous
            unfold atomWeight; fun_prop
          exact hc.measurable.ennreal_ofReal.aemeasurable.mul (meas_sq _)
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
        atom_schwartz_reg hN hZ hκ (hε n) (hsmall n) φ)

/-- **Lower bound for atoms**, if the repulsion dominates `κ (3N-1)/|x|`. -/
theorem atom_form_ge {Z κ g : ℝ} (hN : 0 < N) (hκ : 0 ≤ κ) (hκZ : 3 * κ < Z)
    (hrep : ∀ᵐ x : Config N, κ * ((3 * N - 1) * (1 / ‖x‖)) ≤ repulsion g x) {f : L2 (Config N)}
    (hf : kin f ≠ ⊤) : -(N * Z ^ 2 / 4 - Z * κ + κ ^ 2) * ‖f‖ ^ 2 ≤
      (kin f).toReal + vint (fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)) f := by
  refine energy_ge_of_weight (fullPot_formBdd g (nuclear_isPotential _ _)) (atom_const_nonneg hN) hf
    (atom_ineq hN hκ hκZ f) ?_
  filter_upwards [hrep] with x hx
  rw [fullPot_eq, atomWeight₀]
  have : attraction (fun _ : Fin 1 => Z) (fun _ => 0) x = Z * ∑ i, 1 / ‖pos x i‖ := by
    simp [attraction, Finset.mul_sum, div_eq_mul_inv]
  change -(repulsion g x - attraction (fun _ : Fin 1 => Z) (fun _ => 0) x) ≤ _
  rw [this]; linarith

/-! ## Two electrons -/

theorem pos_ne_pos_ae {i j : Fin N} (h : i ≠ j) : ∀ᵐ x : Config N, pos x i ≠ pos x j := by
  have h1 := (relIso h).measurePreserving.quasiMeasurePreserving.ae (pos_ne_ae i 0)
  filter_upwards [h1] with x hx he
  rw [pos_relIso, he, sub_self, smul_zero] at hx
  exact hx rfl

/-- `1/|x₁ - x₂| ≥ 1/(√2 |x|)`. -/
theorem repulsion_two_ge {g : ℝ} (hg : 0 ≤ g) :
    ∀ᵐ x : Config 2, g / (5 * √2) * ((3 * (2 : ℕ) - 1) * (1 / ‖x‖)) ≤ repulsion g x := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  filter_upwards [pos_ne_pos_ae h01] with x hx
  have hr : 0 < ‖pos x 0 - pos x 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h1 : ‖pos x 0 - pos x 1‖ ≤ √2 * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 := parallelogram_law_with_norm ℝ (pos x 0) (pos x 1)
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_pos, Fin.sum_univ_two]
    nlinarith [sq_nonneg ‖pos x 0 + pos x 1‖]
  have h3 : repulsion g x = g * (1 / ‖pos x 0 - pos x 1‖) := by
    rw [repulsion]; congr 1
    have : (Finset.univ : Finset (Pairs 2)) = {⟨(0, 1), by decide⟩} := by decide
    rw [this, Finset.sum_singleton]
  have hs : 0 < √2 := by positivity
  have hx0 : 0 < ‖x‖ := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hs.le (norm_nonneg x), mul_le_mul_of_nonneg_left h hs.le]
  rw [h3, show g / (5 * √2) * ((3 * ((2 : ℕ) : ℝ) - 1) * (1 / ‖x‖)) = g * (1 / (√2 * ‖x‖)) by
    push_cast; field_simp; norm_num]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr h1) hg

/-- **Two-electron atoms**: the repulsion raises the lower bound `-Z²/2`. -/
theorem two_electron_lower {Z : ℝ} (hZ : 1 ≤ Z) :
    -(Z ^ 2 / 2 - Z / (5 * √2) + 1 / 50) ≤ fermiEnergy 2 q 1 (nuclear (fun _ : Fin 1 => Z) fun _ => 0) := by
  have hs : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hκ : (0 : ℝ) ≤ 1 / (5 * √2) := by positivity
  have hκZ : 3 * (1 / (5 * √2)) < Z := by
    refine lt_of_lt_of_le ?_ hZ
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have h := fermiEnergy_ge_of_form (q := q) zero_le_one (nuclear_isPotential (fun _ : Fin 1 => Z) fun _ => 0)
    (atom_const_nonneg (N := 2) (Z := Z) (κ := 1 / (5 * √2)) two_pos)
    fun f hf => atom_form_ge two_pos hκ hκZ (repulsion_two_ge zero_le_one) hf
  refine le_trans (le_of_eq ?_) h
  have h2 : (1 / (5 * √2)) ^ 2 = 1 / 50 := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [h2]; push_cast; ring

/-- **Helium**: `-1.738 ≤ E ≤ -1.15`, that is between `-3.476` and `-2.30` Hartree (measured: `-2.90`). -/
theorem helium_interval : -1.738 ≤ fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => 2) fun _ => 0) ∧
    fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => 2) fun _ => 0) ≤ -1.15 := by
  refine ⟨le_trans ?_ (two_electron_lower one_le_two), helium_bounds.2.trans_eq (by norm_num)⟩
  have hs : √2 ≤ 1.41422 := Real.sqrt_le_iff.mpr (by norm_num)
  have h1 : 0.28284 ≤ 2 / (5 * √2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

end PhysChem.Quantum
