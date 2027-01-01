import PhysChem.HydrogenState

/-!
# The virial theorem for atoms

* `dil`: the dilation `f ↦ f(λ ·)` on `L²`, with `T(f(λ·)) = λ² λ^(-d) T(f)` and, for a Coulomb potential centred
  at the origin, `V(f(λ·)) = λ λ^(-d) V(f)`.
* `atom_virial_fermi`: every ground state of an atom with `N` electrons (spin and Pauli principle included) has
  `2T + V = 0`, so `T = -E` and `V = 2E`.
* `atom_virial`: the same for the operator without symmetry condition.

The nucleus is fixed. For a molecule with fixed nuclei the relation has an additional term, which is not treated.
That a ground state exists is a hypothesis here; for hydrogen it is proved in `HydrogenState.lean`.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Real FourierTransform Module
open scoped SchwartzMap InnerProductSpace ENNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `|λ|^(-d)`, with `d` the dimension. -/
noncomputable def jac (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (l : ℝ) : ℝ := |(l ^ finrank ℝ E)⁻¹|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem jac_pos {l : ℝ} (hl : l ≠ 0) : 0 < jac E l := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hl))

theorem lintegral_dil {l : ℝ} (hl : l ≠ 0) (F : E → ℝ≥0∞) :
    ∫⁻ x, F (l • x) = ENNReal.ofReal (jac E l) * ∫⁻ x, F x := by
  have h := (Homeomorph.smulOfNeZero l hl : E ≃ₜ E).measurableEmbedding.lintegral_map (μ := volume) F
  have h1 := Measure.map_addHaar_smul (volume : Measure E) hl
  change ∫⁻ x, F x ∂(Measure.map (fun x : E => l • x) volume) = ∫⁻ x, F (l • x) at h
  rw [← h, h1, lintegral_smul_measure, smul_eq_mul, jac]

theorem dil_memLp {l : ℝ} (hl : l ≠ 0) (f : L2 E) : MemLp (fun x => f (l • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => f (l • x)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hl)
  exact (memLp_two_iff_integrable_sq_norm hm).mpr ((integrable_norm_sq f).comp_smul hl)

/-- `f(λ ·)`. -/
noncomputable def dil {l : ℝ} (hl : l ≠ 0) (f : L2 E) : L2 E := (dil_memLp hl f).toLp _

theorem dil_coe {l : ℝ} (hl : l ≠ 0) (f : L2 E) : dil hl f =ᵐ[volume] fun x => f (l • x) :=
  (dil_memLp hl f).coeFn_toLp

theorem ae_dil {l : ℝ} (hl : l ≠ 0) {P : E → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ x, P (l • x) :=
  (Measure.quasiMeasurePreserving_smul volume hl).ae h

theorem wint_dil {l : ℝ} (hl : l ≠ 0) (w : E → ℝ≥0∞) (f : L2 E) :
    wint (fun x => w (l • x)) (dil hl f) = ENNReal.ofReal (jac E l) * wint w f := by
  rw [wint, wint, ← lintegral_dil hl fun x => w x * ‖f x‖ₑ ^ 2]
  refine lintegral_congr_ae ?_
  filter_upwards [dil_coe hl f] with x hx
  rw [hx]

theorem norm_dil {l : ℝ} (hl : l ≠ 0) (f : L2 E) : ‖dil hl f‖ ^ 2 = jac E l * ‖f‖ ^ 2 := by
  have h := wint_dil hl (fun _ => 1) f
  rw [wint_one, wint_one, ← ofReal_norm_sq', ← ofReal_norm_sq', ← ENNReal.ofReal_mul (jac_pos hl).le,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (mul_nonneg (jac_pos hl).le (by positivity))] at h
  exact h

theorem dil_sub {l : ℝ} (hl : l ≠ 0) (f g : L2 E) : dil hl (f - g) = dil hl f - dil hl g := by
  refine Lp.ext ?_
  filter_upwards [dil_coe hl (f - g), dil_coe hl f, dil_coe hl g, Lp.coeFn_sub (dil hl f) (dil hl g),
    ae_dil hl (Lp.coeFn_sub f g)] with x h1 h2 h3 h4 h5
  rw [h1, h5, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]

theorem dil_smul {l : ℝ} (hl : l ≠ 0) (c : ℂ) (f : L2 E) : dil hl (c • f) = c • dil hl f := by
  refine Lp.ext ?_
  filter_upwards [dil_coe hl (c • f), dil_coe hl f, Lp.coeFn_smul c (dil hl f),
    ae_dil hl (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1, h4, h3, Pi.smul_apply, Pi.smul_apply, h2]

theorem dil_continuous {l : ℝ} (hl : l ≠ 0) : Continuous (dil (E := E) hl) := by
  refine LipschitzWith.continuous (K := ⟨√(jac E l), Real.sqrt_nonneg _⟩) <| LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ← dil_sub]
  have h := norm_dil hl (f - g)
  have h1 : ‖dil hl (f - g)‖ = √(jac E l) * ‖f - g‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (dil hl (f - g))), h, Real.sqrt_mul (jac_pos hl).le, Real.sqrt_sq (norm_nonneg _)]
  exact h1.le

/-- Dilation of a Schwartz function. -/
noncomputable def dilS {l : ℝ} (hl : l ≠ 0) (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl)) φ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dilS_apply {l : ℝ} (hl : l ≠ 0) (φ : 𝓢(E, ℂ)) (x : E) : dilS hl φ x = φ (l • x) := rfl

theorem dil_toL2 {l : ℝ} (hl : l ≠ 0) (φ : 𝓢(E, ℂ)) : dil hl (toL2 φ) = toL2 (dilS hl φ) := by
  refine Lp.ext ?_
  filter_upwards [dil_coe hl (toL2 φ), ae_dil hl (toL2_coe φ), toL2_coe (dilS hl φ)] with x h1 h2 h3
  rw [h1, h2, h3, dilS_apply]

theorem fourier_dilS {l : ℝ} (hl : l ≠ 0) (φ : 𝓢(E, ℂ)) :
    𝓕 (dilS hl φ) = ((jac E l : ℝ) : ℂ) • dilS (inv_ne_zero hl) (𝓕 φ) := by
  ext ξ
  rw [smul_apply, dilS_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq',
    Real.fourier_eq']
  have h := Measure.integral_comp_smul (volume : Measure E)
    (fun y => Complex.exp (((-2 * π * ⟪y, l⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ y) l
  have e : ∀ x : E, ⟪l • x, l⁻¹ • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := fun x => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  simp only [e] at h
  rw [← Complex.coe_smul] at h
  exact h

theorem fourier_dil {l : ℝ} (hl : l ≠ 0) (f : L2 E) :
    (𝓕 (dil hl f) : L2 E) = ((jac E l : ℝ) : ℂ) • dil (inv_ne_zero hl) (𝓕 f : L2 E) := by
  have hd : DenseRange (toL2 (E := E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  have c1 : Continuous fun f : L2 E => (𝓕 (dil hl f) : L2 E) := fourier_continuous.comp (dil_continuous hl)
  have c2 : Continuous fun f : L2 E => ((jac E l : ℝ) : ℂ) • dil (inv_ne_zero hl) (𝓕 f : L2 E) :=
    Continuous.const_smul (Continuous.comp (dil_continuous (inv_ne_zero hl)) fourier_continuous) ((jac E l : ℝ) : ℂ)
  refine hd.induction_on (p := fun f => (𝓕 (dil hl f) : L2 E) = ((jac E l : ℝ) : ℂ) • dil (inv_ne_zero hl) (𝓕 f : L2 E)) f
    (isClosed_eq c1 c2) fun φ => ?_
  have h1 : ∀ ψ : 𝓢(E, ℂ), (𝓕 (toL2 ψ) : L2 E) = toL2 (𝓕 ψ) := fun ψ => SchwartzMap.toLp_fourier_eq ψ
  have h2 : ∀ (c : ℂ) (ψ : 𝓢(E, ℂ)), toL2 (c • ψ) = c • toL2 ψ := fun c ψ => Lp.ext (by
    filter_upwards [toL2_coe (c • ψ), toL2_coe ψ, Lp.coeFn_smul c (toL2 ψ)] with x a1 a2 a3
    rw [a1, a3, Pi.smul_apply, a2]; rfl)
  rw [dil_toL2, h1, fourier_dilS, h2, h1, dil_toL2]

/-- `T(f(λ·)) = λ² λ^(-d) T(f)`. -/
theorem kin_dil {l : ℝ} (hl : l ≠ 0) (f : L2 E) :
    kin (dil hl f) = ENNReal.ofReal (l ^ 2 * jac E l) * kin f := by
  have hj := jac_pos (E := E) hl
  have hj' := jac_pos (E := E) (inv_ne_zero hl)
  have hjj : jac E l * jac E l⁻¹ = 1 := by
    rw [jac, jac, ← abs_mul, ← mul_inv, ← mul_pow, mul_inv_cancel₀ hl]; simp
  have hw : (kinW : E → ℝ≥0∞) = fun ξ => ENNReal.ofReal (l ^ 2) * kinW (l⁻¹ • ξ) := by
    funext ξ
    rw [kinW, kinW, ← ENNReal.ofReal_mul (sq_nonneg l), norm_smul]
    congr 1
    rw [mul_pow, mul_pow (2 * π) (‖l⁻¹‖ * ‖ξ‖), mul_pow ‖l⁻¹‖, Real.norm_eq_abs, sq_abs]
    field_simp
  have hs : ∀ (c : ℂ) (w : E → ℝ≥0∞) (g : L2 E), wint w (c • g) = ‖c‖ₑ ^ 2 * wint w g := fun c w g => by
    rw [wint, wint, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with x hx
    rw [hx, Pi.smul_apply, eNorm_smul, mul_pow]; ring
  rw [kin, fourier_dil, hs]
  conv_lhs => rw [hw]
  rw [show wint (fun ξ : E => ENNReal.ofReal (l ^ 2) * kinW (l⁻¹ • ξ)) (dil (inv_ne_zero hl) (𝓕 f : L2 E)) =
      ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal (jac E l⁻¹) * kin f) by
    rw [kin, ← wint_dil (inv_ne_zero hl) kinW, wint, wint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => mul_assoc _ _ _]
  rw [← ofReal_norm_sq, Complex.norm_real, Real.norm_of_nonneg hj.le, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  linear_combination (jac E l * l ^ 2) * hjj

end General

variable {N M q : ℕ}

/-! ## The Coulomb potential of an atom -/

theorem atomPot_dil (Z g : ℝ) {l : ℝ} (hl : 0 < l) (x : Config N) :
    fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0) x =
      l * fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0) (l • x) := by
  have h1 : ∀ i, pos (l • x) i = l • pos x i := fun _ => rfl
  simp only [fullPot_eq, attraction, repulsion, h1, sub_zero, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
  have h2 : ∀ a r : ℝ, l * (a / (l * r)) = a / r := fun a r => by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hl.ne']
  rw [mul_sub, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum, h2]

theorem vint_dil (Z g : ℝ) {l : ℝ} (hl : 0 < l) (f : L2 (Config N)) :
    vint (fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)) (dil hl.ne' f) =
      l * jac (Config N) l * vint (fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)) f := by
  set V : Config N → ℝ := fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)
  have h := Measure.integral_comp_smul (volume : Measure (Config N)) (fun x => V x * ‖f x‖ ^ 2) l
  rw [smul_eq_mul] at h
  rw [vint, vint, mul_assoc, jac, ← h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [dil_coe hl.ne' f] with x hx
  have e : V x = l * V (l • x) := atomPot_dil Z g hl x
  rw [hx, e, mul_assoc]

/-- If `λ² T + λ V ≥ T + V` for all `λ > 0`, then `2T + V = 0`. -/
theorem virial_of_min {T V : ℝ} (hT : 0 ≤ T) (h : ∀ l : ℝ, 0 < l → T + V ≤ l ^ 2 * T + l * V) : 2 * T + V = 0 := by
  set a := 2 * T + V with ha
  have hK : 0 < T + |a| + 1 := by positivity
  set s := -a / (2 * (T + |a| + 1)) with hs
  have hs1 : |s| < 1 := by
    rw [hs, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * (T + |a| + 1)), div_lt_one (by positivity)]
    linarith [abs_nonneg a]
  have h1 := h (1 + s) (by linarith [(abs_lt.mp hs1).1])
  have h2 : 0 ≤ s * a + s ^ 2 * T := by rw [ha]; linarith
  have h3 : a = -(s * (2 * (T + |a| + 1))) := by rw [hs]; field_simp
  have h4 : s * a = -(2 * (T + |a| + 1)) * s ^ 2 := by conv_lhs => rw [h3]
                                                       ring
  have h5 : s ^ 2 * (T + 2 * |a| + 2) ≤ 0 := by rw [h4] at h2; linarith
  have h6 : s ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg s, abs_nonneg a]) (sq_nonneg s)
  rw [h3, pow_eq_zero_iff two_ne_zero |>.mp h6]; ring

/-! ## The theorem -/

theorem dil_antisym {l : ℝ} (hl : l ≠ 0) {ψ : Wave N q} (h : Antisym ψ) : Antisym fun s => dil hl (ψ s) := fun σ s => by
  have e : ∀ f : L2 (Config N), swapL σ (dil hl f) = dil hl (swapL σ f) := fun f => by
    refine Lp.ext ?_
    filter_upwards [swapL_coe σ (dil hl f), dil_coe hl (swapL σ f), ae_dil hl (swapL_coe σ f),
      (swapIso σ).measurePreserving.quasiMeasurePreserving.ae (dil_coe hl f)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_smul]
  simp only
  rw [e, h σ s, dil_smul]

/-- **Virial theorem for atoms**, with spin and the Pauli principle: in a ground state the kinetic energy is `-E` and
the potential energy is `2E`. -/
theorem atom_virial_fermi {Z g : ℝ} (hg : 0 ≤ g) {ψ : Wave N q}
    (h : IsGround g (nuclear (fun _ : Fin 1 => Z) fun _ => 0) ψ) :
    ∑ s, (kin (ψ s)).toReal = -fermiEnergy N q g (nuclear (fun _ : Fin 1 => Z) fun _ => 0) ∧
    ∑ s, vint (fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)) (ψ s) =
      2 * fermiEnergy N q g (nuclear (fun _ : Fin 1 => Z) fun _ => 0) := by
  have hv : IsPotential N (nuclear (fun _ : Fin 1 => Z) fun _ => 0) := nuclear_isPotential _ _
  have hk := (internal_ne_top hg).mp h.finite
  set V : Config N → ℝ := fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)
  set e := fermiEnergy N q g (nuclear (fun _ : Fin 1 => Z) fun _ => 0) with he
  have h1 : ∑ s, (kin (ψ s)).toReal + ∑ s, vint V (ψ s) = e := by
    rw [← Finset.sum_add_distrib, he, ← h.energy, totalEnergy_eq hg hv hk]; rfl
  have h2 := virial_of_min (T := ∑ s, (kin (ψ s)).toReal) (V := ∑ s, vint V (ψ s))
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) fun l hl => by
      have hj := jac_pos (E := Config N) hl.ne'
      have hkd : ∀ s, kin (dil hl.ne' (ψ s)) ≠ ⊤ := fun s => by
        rw [kin_dil]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hk s)
      have h3 := scale_le (m := e) (W := V) (fun f => kin f ≠ ⊤)
        (fun c f hf => by rw [kin_smul]; finiteness)
        (fun φ hφ hk' => by
          rw [← totalEnergy_eq hg hv hk']; exact fermiEnergy_le hv hφ ((internal_ne_top hg).mpr hk'))
        (dil_antisym hl.ne' h.fermi.antisym) hkd
      simp only [norm_dil, ← Finset.mul_sum, h.fermi.sum_norm_sq, mul_one] at h3
      have h4 : qform V (fun s => dil hl.ne' (ψ s)) =
          jac (Config N) l * (l ^ 2 * ∑ s, (kin (ψ s)).toReal + l * ∑ s, vint V (ψ s)) := by
        have h5 : ∀ s, vint V (dil hl.ne' (ψ s)) = l * jac (Config N) l * vint V (ψ s) := fun s => vint_dil Z g hl _
        simp only [qform, kin_dil, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg l) hj.le), h5]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [h4, mul_comm e] at h3
      rw [h1]
      exact le_of_mul_le_mul_left h3 hj
  constructor <;> linarith

/-- The ground energy bounds the form on all functions of finite kinetic energy. -/
theorem groundEnergy_le_form (Z : Fin M → ℝ) (R : Fin M → R3) (g : ℝ) {f : L2 (Config N)} (hf : kin f ≠ ⊤) :
    groundEnergy (molecularHamiltonian N Z R g) * ‖f‖ ^ 2 ≤ (kin f).toReal + vint (fullPot g (nuclear Z R)) f := by
  have h1 : ∀ n : ℕ, groundEnergy (molecularHamiltonian N Z R g) * ‖low n f‖ ^ 2 ≤
      (kin f).toReal + vint (fullPot g (nuclear Z R)) (low n f) := fun n => by
    let w : (molecularHamiltonian N Z R g).domain := ⟨low n f, low_mem n f⟩
    have h3 := ENNReal.toReal_mono hf (kin_low_le n f)
    by_cases hw : low n f = 0
    · rw [hw] at h3 ⊢
      have : vint (fullPot g (nuclear Z R)) (0 : L2 (Config N)) = 0 := by
        have := vint_smul (fullPot g (nuclear Z R)) 0 (0 : L2 (Config N))
        simpa using this
      rw [this]; simp
    · have h2 := groundEnergy_le_energy (molecular_boundedBelow Z R g) (u := w) fun h0 => hw (congrArg Subtype.val h0)
      rw [energy, operator_energy, le_div_iff₀ (by have := norm_pos_iff.mpr hw; positivity)] at h2
      change _ ≤ (kin (low n f)).toReal + vint (fullPot g (nuclear Z R)) (low n f) at h2
      change groundEnergy (molecularHamiltonian N Z R g) * ‖low n f‖ ^ 2 ≤ _ at h2
      linarith
  exact le_of_tendsto_of_tendsto' (((low_tendsto f).norm.pow 2).const_mul _)
    ((vint_low_tendsto (fullPot_formBdd g (nuclear_isPotential _ _)) hf).const_add _) h1

/-- **Virial theorem for atoms**, operator form without symmetry condition. -/
theorem atom_virial {Z g : ℝ} {u : (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g).domain}
    (h : molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g u =
      ((groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g) : ℝ) : ℂ) • (u : L2 (Config N))) :
    (kin (u : L2 (Config N))).toReal =
      -groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g) * ‖(u : L2 (Config N))‖ ^ 2 ∧
    vint (fullPot g (nuclear (fun _ : Fin 1 => Z) fun _ => 0)) (u : L2 (Config N)) =
      2 * groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g) * ‖(u : L2 (Config N))‖ ^ 2 := by
  have h1 := operator_energy (fun _ : Fin 1 => Z) (fun _ => 0) g u
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  set e := groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => 0) g) with he
  set f : L2 (Config N) := (u : L2 (Config N)) with hf
  have hk : kin f ≠ ⊤ := by
    rw [hf, kin_domain (u : (freeHamiltonian (Config N)).domain)]; exact ENNReal.ofReal_ne_top
  have h2 : (((e : ℝ) : ℂ) * ((‖f‖ : ℝ) : ℂ) ^ 2).re = e * ‖f‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 := h2.symm.trans h1
  have h4 := virial_of_min (T := (kin f).toReal) ENNReal.toReal_nonneg fun l hl => by
    have hj := jac_pos (E := Config N) hl.ne'
    have h5 := groundEnergy_le_form (fun _ : Fin 1 => Z) (fun _ => 0) g (f := dil hl.ne' f) (by
      rw [kin_dil]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk)
    rw [norm_dil, kin_dil, vint_dil Z g hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg l) hj.le), ← he] at h5
    rw [← h3]
    refine le_of_mul_le_mul_left ?_ hj
    linarith
  constructor <;> linarith

end PhysChem.Quantum
