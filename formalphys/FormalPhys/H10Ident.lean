import FormalPhys.H10Square

/-!
# `H¹₀` of the square as a space of weakly differentiable `L²` functions

`H10Square.lean` defines `H¹₀(Ω)`, `Ω = (0,1)²`, as the completion `Ē` of the `C¹` functions
vanishing outside `Ω` under the Dirichlet energy `⟨u, v⟩ = ∫∫ ∇u·∇v`. That completion is an
abstract Hilbert space. This module identifies it with a space of functions:

* `integral_eq_J`, `integral_eq_J'`: for continuous `F`, the Lebesgue integral over `Ω` equals
  the iterated integral `J F` in either order (Fubini);
* `ibp_x`, `ibp_y`: integration by parts for test functions, `∫ u ∂ᵢφ = −∫ ∂ᵢu φ`;
* `V`, `Gx`, `Gy : Ē →L[ℝ] L²(Ω)`: the extensions of `u ↦ u`, `u ↦ ∂ₓu`, `u ↦ ∂ᵧu`;
* `norm_grad`: `‖Gx w‖² + ‖Gy w‖² = ‖w‖²` for every `w ∈ Ē` (the gradient is isometric);
* `poincare`: `‖V w‖ ≤ ‖w‖`;
* `weak_x`, `weak_y`: **`Gx w`, `Gy w` are weak derivatives of `V w`**:
  `∫ (V w) ∂ᵢφ = −∫ (Gᵢ w) φ` for every test function `φ`;
* `weakDeriv_unique`: a weak derivative in `L²(Ω)` is unique (fundamental lemma of the
  calculus of variations);
* `V_injective`: **`V : H¹₀(Ω) → L²(Ω)` is injective**. So `H¹₀(Ω)` is identified with a
  subspace of `L²(Ω)` consisting of functions whose weak gradient lies in `L²(Ω)`, the gradient
  being determined by the function and its `L²` norm being the `H¹₀` norm.
-/

namespace FormalPhys.H10Ident

open MeasureTheory intervalIntegral UniformSpace FormalPhys.H10Square

/-- Lebesgue measure on the open unit square. -/
noncomputable abbrev μ : Measure (ℝ × ℝ) := volume.restrict Ω

theorem measurableSet_Ω : MeasurableSet Ω := measurableSet_Ioo.prod measurableSet_Ioo

theorem Ω_subset : Ω ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

instance : IsFiniteMeasure μ := ⟨by
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Ω_subset).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩

theorem μ_eq : μ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl

theorem integrable {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Integrable F μ :=
  ((hF.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set Ω_subset

theorem interval_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Fubini on the square, `y` outer: the Lebesgue integral over `Ω` is `J`. -/
theorem integral_eq_J {F : ℝ × ℝ → ℝ} (hF : Continuous F) : ∫ p, F p ∂μ = J F := by
  have hI := integrable hF
  rw [μ_eq] at hI
  rw [μ_eq, integral_prod_symm _ hI, J, interval_eq]
  congr 1; funext y; rw [interval_eq]

/-- Fubini on the square, `x` outer. -/
theorem integral_eq_J' {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ p, F p ∂μ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hI := integrable hF
  rw [μ_eq] at hI
  rw [μ_eq, integral_prod _ hI, interval_eq]
  congr 1; funext x; rw [interval_eq]

/-! ### Integration by parts for test functions -/

theorem hasDeriv_y {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun y => u (x, y)) (dy u (x, y)) y := by
  have h1 := ((hu.differentiable le_rfl) (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prod (hasDerivAt_id y)
  exact h1.comp_hasDerivAt y h2

theorem not_mem_x (y : ℝ) : ((0 : ℝ), y) ∉ Ω ∧ ((1 : ℝ), y) ∉ Ω := by
  constructor <;> intro h <;> simp [Ω] at h

theorem not_mem_y (x : ℝ) : (x, (0 : ℝ)) ∉ Ω ∧ (x, (1 : ℝ)) ∉ Ω := by
  constructor <;> intro h <;> simp [Ω] at h

/-- `∫_Ω u ∂ₓφ = −∫_Ω ∂ₓu φ` for test functions. -/
theorem ibp_x (u φ : E) :
    ∫ p, u.f p * dx φ.f p ∂μ = -∫ p, dx u.f p * φ.f p ∂μ := by
  have hu := u.smooth; have hφ := φ.smooth
  rw [integral_eq_J (hu.continuous.mul (cont_dx hφ)),
    integral_eq_J ((cont_dx hu).mul hφ.continuous), J, J, ← intervalIntegral.integral_neg]
  congr 1; funext y
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x => u.f (x, y)) (v := fun x => φ.f (x, y))
    (u' := fun x => dx u.f (x, y)) (v' := fun x => dx φ.f (x, y))
    (fun x _ => hasDeriv_x hu x y) (fun x _ => hasDeriv_x hφ x y)
    (((cont_dx hu).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _)
    (((cont_dx hφ).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _)
  rw [this]; beta_reduce
  rw [u.vanish _ (not_mem_x y).1, u.vanish _ (not_mem_x y).2]; ring

/-- `∫_Ω u ∂ᵧφ = −∫_Ω ∂ᵧu φ` for test functions. -/
theorem ibp_y (u φ : E) :
    ∫ p, u.f p * dy φ.f p ∂μ = -∫ p, dy u.f p * φ.f p ∂μ := by
  have hu := u.smooth; have hφ := φ.smooth
  rw [integral_eq_J' (hu.continuous.mul (cont_dy hφ)),
    integral_eq_J' ((cont_dy hu).mul hφ.continuous), ← intervalIntegral.integral_neg]
  congr 1; funext x
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun y => u.f (x, y)) (v := fun y => φ.f (x, y))
    (u' := fun y => dy u.f (x, y)) (v' := fun y => dy φ.f (x, y))
    (fun y _ => hasDeriv_y hu x y) (fun y _ => hasDeriv_y hφ x y)
    (((cont_dy hu).comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _)
    (((cont_dy hφ).comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _)
  rw [this]; beta_reduce
  rw [u.vanish _ (not_mem_y x).1, u.vanish _ (not_mem_y x).2]; ring

/-! ### Continuous functions in `L²(Ω)` -/

local notation "L2" => Lp ℝ 2 μ

theorem memL2 {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Memℒp F 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := F) hF.continuousOn
  refine Memℒp.of_bound hF.aestronglyMeasurable C ?_
  refine (ae_restrict_iff' measurableSet_Ω).2 (Filter.Eventually.of_forall fun p hp => ?_)
  exact hC p (Ω_subset hp)

/-- A continuous function as an element of `L²(Ω)`. -/
noncomputable def toL2 {F : ℝ × ℝ → ℝ} (hF : Continuous F) : L2 := (memL2 hF).toLp F

theorem inner_L2 (a b : L2) : (inner a b : ℝ) = ∫ p, a p * b p ∂μ := by
  rw [L2.inner_def]; congr 1

theorem inner_toL2 {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (inner (toL2 hF) (toL2 hG) : ℝ) = ∫ p, F p * G p ∂μ := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [(memL2 hF).coeFn_toLp, (memL2 hG).coeFn_toLp] with p h1 h2
  simp only [toL2, h1, h2]

theorem inner_toL2_left (a : L2) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    (inner a (toL2 hG) : ℝ) = ∫ p, a p * G p ∂μ := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [(memL2 hG).coeFn_toLp] with p h2
  simp only [toL2, h2]

theorem toL2_add {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    toL2 (hF.add hG) = toL2 hF + toL2 hG := by
  unfold toL2; exact Memℒp.toLp_add (memL2 hF) (memL2 hG)

theorem toL2_smul (c : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    toL2 (continuous_const.mul hF : Continuous fun p => c * F p) = c • toL2 hF := by
  unfold toL2; exact Memℒp.toLp_const_smul c (memL2 hF)

theorem toL2_congr {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (h : F = G) :
    toL2 hF = toL2 hG := by subst h; rfl

theorem norm_toL2_sq {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ‖toL2 hF‖ ^ 2 = J (fun p => F p ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2, ← integral_eq_J (hF.pow 2)]
  congr 1; funext p; ring

/-! ### The three maps on test functions -/

/-- `u ↦ u ∈ L²(Ω)`. -/
noncomputable def V₀ : E →ₗ[ℝ] L2 where
  toFun u := toL2 u.smooth.continuous
  map_add' u v := by
    rw [← toL2_add]; try exact toL2_congr _ _ rfl
  map_smul' c u := by
    rw [RingHom.id_apply, ← toL2_smul]; try exact toL2_congr _ _ rfl

/-- `u ↦ ∂ₓu ∈ L²(Ω)`. -/
noncomputable def Gx₀ : E →ₗ[ℝ] L2 where
  toFun u := toL2 (cont_dx u.smooth)
  map_add' u v := by
    rw [← toL2_add]; exact toL2_congr _ _ (funext fun p => dx_add u.smooth v.smooth p)
  map_smul' c u := by
    show toL2 (cont_dx (c • u).smooth) = _
    rw [RingHom.id_apply, ← toL2_smul]; exact toL2_congr _ _ (funext fun p => dx_smul u.smooth c p)

/-- `u ↦ ∂ᵧu ∈ L²(Ω)`. -/
noncomputable def Gy₀ : E →ₗ[ℝ] L2 where
  toFun u := toL2 (cont_dy u.smooth)
  map_add' u v := by
    rw [← toL2_add]; exact toL2_congr _ _ (funext fun p => dy_add u.smooth v.smooth p)
  map_smul' c u := by
    show toL2 (cont_dy (c • u).smooth) = _
    rw [RingHom.id_apply, ← toL2_smul]; exact toL2_congr _ _ (funext fun p => dy_smul u.smooth c p)

theorem V₀_apply (u : E) : V₀ u = toL2 u.smooth.continuous := rfl
theorem Gx₀_apply (u : E) : Gx₀ u = toL2 (cont_dx u.smooth) := rfl
theorem Gy₀_apply (u : E) : Gy₀ u = toL2 (cont_dy u.smooth) := rfl

theorem norm_grad₀ (u : E) : ‖Gx₀ u‖ ^ 2 + ‖Gy₀ u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [Gx₀_apply, Gy₀_apply, norm_toL2_sq, norm_toL2_sq, norm_sq_eq,
    ← J_add ((cont_dx u.smooth).pow 2) ((cont_dy u.smooth).pow 2), energy]
  congr 1; funext p; ring

theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  abs_le_of_sq_le_sq' h hb |>.2

theorem norm_V₀ (u : E) : ‖V₀ u‖ ≤ ‖u‖ := by
  refine le_of_sq (norm_nonneg _) ?_
  rw [V₀_apply, norm_toL2_sq, norm_sq_eq]; exact poincare_E u

theorem norm_Gx₀ (u : E) : ‖Gx₀ u‖ ≤ ‖u‖ :=
  le_of_sq (norm_nonneg _) (by rw [← norm_grad₀]; nlinarith [sq_nonneg ‖Gy₀ u‖])

theorem norm_Gy₀ (u : E) : ‖Gy₀ u‖ ≤ ‖u‖ :=
  le_of_sq (norm_nonneg _) (by rw [← norm_grad₀]; nlinarith [sq_nonneg ‖Gx₀ u‖])

/-! ### Extension to `H¹₀(Ω)` -/

local notation "Ē" => Completion E

theorem dense_coe : DenseRange (Completion.toComplL : E →L[ℝ] Ē) := by
  rw [Completion.coe_toComplL]; exact Completion.denseRange_coe

theorem inducing_coe : UniformInducing (Completion.toComplL : E →L[ℝ] Ē) := by
  rw [Completion.coe_toComplL]; exact Completion.uniformInducing_coe E

noncomputable def ext (φ : E →ₗ[ℝ] L2) (h : ∀ u, ‖φ u‖ ≤ ‖u‖) : Ē →L[ℝ] L2 :=
  (φ.mkContinuous 1 fun u => by rw [one_mul]; exact h u).extend Completion.toComplL
    dense_coe inducing_coe

theorem ext_coe (φ : E →ₗ[ℝ] L2) (h : ∀ u, ‖φ u‖ ≤ ‖u‖) (u : E) : ext φ h (u : Ē) = φ u := by
  have := ContinuousLinearMap.extend_eq (φ.mkContinuous 1 fun u => by rw [one_mul]; exact h u)
    Completion.toComplL dense_coe inducing_coe u
  rw [Completion.coe_toComplL] at this
  exact this

/-- The embedding `H¹₀(Ω) → L²(Ω)`. -/
noncomputable def V : Ē →L[ℝ] L2 := ext V₀ norm_V₀
/-- The weak `x`-derivative `H¹₀(Ω) → L²(Ω)`. -/
noncomputable def Gx : Ē →L[ℝ] L2 := ext Gx₀ norm_Gx₀
/-- The weak `y`-derivative `H¹₀(Ω) → L²(Ω)`. -/
noncomputable def Gy : Ē →L[ℝ] L2 := ext Gy₀ norm_Gy₀

theorem V_coe (u : E) : V (u : Ē) = toL2 u.smooth.continuous := ext_coe _ _ u
theorem Gx_coe (u : E) : Gx (u : Ē) = toL2 (cont_dx u.smooth) := ext_coe _ _ u
theorem Gy_coe (u : E) : Gy (u : Ē) = toL2 (cont_dy u.smooth) := ext_coe _ _ u

/-- **The weak gradient is isometric:** `‖∂ₓw‖² + ‖∂ᵧw‖² = ‖w‖²_{H¹₀}`. -/
theorem norm_grad (w : Ē) : ‖Gx w‖ ^ 2 + ‖Gy w‖ ^ 2 = ‖w‖ ^ 2 := by
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_eq (((Gx.continuous.norm).pow 2).add ((Gy.continuous.norm).pow 2))
      (continuous_norm.pow 2)
  · intro u
    rw [Completion.norm_coe, Gx_coe, Gy_coe]; exact norm_grad₀ u

/-- **Poincaré on `H¹₀(Ω)`:** `‖w‖_{L²} ≤ ‖w‖_{H¹₀}`. -/
theorem poincare (w : Ē) : ‖V w‖ ≤ ‖w‖ := by
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_le V.continuous.norm continuous_norm
  · intro u; rw [Completion.norm_coe, V_coe]; exact norm_V₀ u

/-- **`Gx w` is the weak `x`-derivative of `V w`:** `∫ (V w) ∂ₓφ = −∫ (Gx w) φ`. -/
theorem weak_x (w : Ē) (φ : E) :
    ∫ p, V w p * dx φ.f p ∂μ = -∫ p, Gx w p * φ.f p ∂μ := by
  rw [← inner_toL2_left _ (cont_dx φ.smooth), ← inner_toL2_left _ φ.smooth.continuous]
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_eq (V.continuous.inner continuous_const)
      ((Gx.continuous.inner continuous_const).neg)
  · intro u
    rw [V_coe, Gx_coe, inner_toL2, inner_toL2]; exact ibp_x u φ

/-- **`Gy w` is the weak `y`-derivative of `V w`.** -/
theorem weak_y (w : Ē) (φ : E) :
    ∫ p, V w p * dy φ.f p ∂μ = -∫ p, Gy w p * φ.f p ∂μ := by
  rw [← inner_toL2_left _ (cont_dy φ.smooth), ← inner_toL2_left _ φ.smooth.continuous]
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_eq (V.continuous.inner continuous_const)
      ((Gy.continuous.inner continuous_const).neg)
  · intro u
    rw [V_coe, Gy_coe, inner_toL2, inner_toL2]; exact ibp_y u φ

/-! ### The fundamental lemma and injectivity -/

/-- A smooth function compactly supported in `Ω` is a test function. -/
def testOf (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (hs : tsupport g ⊆ Ω) : E :=
  ⟨g, hg.of_le le_top, fun p hp => image_eq_zero_of_nmem_tsupport fun h => hp (hs h)⟩

/-- **Fundamental lemma:** an `L²(Ω)` function orthogonal to every test function is zero. -/
theorem eq_zero_of_orth (a : L2) (h : ∀ φ : E, ∫ p, a p * φ.f p ∂μ = 0) : a = 0 := by
  have hint : IntegrableOn (a : ℝ × ℝ → ℝ) Ω volume :=
    (Lp.memℒp a).integrable one_le_two
  have hz := (isOpen_Ioo.prod isOpen_Ioo : IsOpen Ω).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) hint.locallyIntegrableOn fun g hg _ hs => by
      have h0 := h (testOf g hg hs)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        rw [image_eq_zero_of_nmem_tsupport fun h' => hp (hs h'), zero_smul]]
      refine Eq.trans ?_ h0
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show g p • a p = a p * g p
      rw [smul_eq_mul, mul_comm]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (ae_restrict_iff' measurableSet_Ω).2 hz

/-- **Uniqueness of weak derivatives** in `L²(Ω)`. -/
theorem weakDeriv_unique (a b : L2)
    (h : ∀ φ : E, ∫ p, a p * φ.f p ∂μ = ∫ p, b p * φ.f p ∂μ) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_orth _ fun φ => ?_
  rw [← inner_toL2_left _ φ.smooth.continuous, inner_sub_left, inner_toL2_left, inner_toL2_left,
    h φ, sub_self]

/-- **`H¹₀(Ω) → L²(Ω)` is injective:** an element of the energy completion is determined by the
`L²` function it defines. -/
theorem V_injective : Function.Injective (V : Ē → L2) := by
  intro w₁ w₂ hw
  rw [← sub_eq_zero]
  set w := w₁ - w₂
  have hV : V w = 0 := by simp [w, hw]
  have hx : Gx w = 0 := eq_zero_of_orth _ fun φ => by
    have := weak_x w φ; rw [hV] at this
    have h0 : ∫ p, ((0 : L2) : ℝ × ℝ → ℝ) p * dx φ.f p ∂μ = 0 := by
      rw [← inner_toL2_left _ (cont_dx φ.smooth), inner_zero_left]
    linarith [this.symm.trans h0]
  have hy : Gy w = 0 := eq_zero_of_orth _ fun φ => by
    have := weak_y w φ; rw [hV] at this
    have h0 : ∫ p, ((0 : L2) : ℝ × ℝ → ℝ) p * dy φ.f p ∂μ = 0 := by
      rw [← inner_toL2_left _ (cont_dy φ.smooth), inner_zero_left]
    linarith [this.symm.trans h0]
  have := norm_grad w
  rw [hx, hy, norm_zero] at this
  have h2 : ‖w‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

end FormalPhys.H10Ident
