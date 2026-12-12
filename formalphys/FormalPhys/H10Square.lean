import FormalPhys.PoincareSquare
import FormalPhys.EnergyCompletion

/-!
# `H¹₀` of the unit square and the weak Dirichlet problem `−Δu = f`

The concrete energy space in dimension two. Test functions are the `C¹` functions on `ℝ²`
vanishing outside the open unit square `Ω = (0,1)²`; the Dirichlet inner product is
`⟨u, v⟩ = ∫∫_Ω (∂ₓu ∂ₓv + ∂ᵧu ∂ᵧv)`.

* `J_add`, `J_smul`, `J_mono`, `J_eq_zero`: the iterated integral over the square is a
  positive linear functional on continuous functions that detects zero;
* `J_cauchy_schwarz`: `J(FG)² ≤ J(F²) J(G²)`;
* `definite`: **the Dirichlet energy is definite** on test functions, by the Poincaré
  inequality of `PoincareSquare.lean`; so the test functions form a real inner product space
  (`instInnerProductSpace`), whose completion is `H¹₀(Ω)`;
* `load_bound`: `|∫∫ f v| ≤ ‖f‖_{L²} ‖v‖_{H¹₀}` (Cauchy–Schwarz and Poincaré);
* `dirichlet_weak`: **for every continuous `f` there is exactly one `u ∈ H¹₀(Ω)` with
  `⟨u, v⟩ = ∫∫ f v` for all test functions `v`**: the weak solution of `−Δu = f`, `u = 0` on
  `∂Ω`, with the energy bound `‖u‖ ≤ ‖f‖_{L²}` (`dirichlet_energy`).
-/

namespace FormalPhys.H10Square

open intervalIntegral Real

/-! ### The iterated integral over the square -/

/-- `J F = ∫₀¹ ∫₀¹ F(x, y) dx dy`. -/
noncomputable def J (F : ℝ × ℝ → ℝ) : ℝ := ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y)

theorem cont_inner {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous fun y => ∫ x in (0 : ℝ)..1, F (x, y) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => F (x, y))
    (hF.comp continuous_swap) 0 1

theorem cont_slice {F : ℝ × ℝ → ℝ} (hF : Continuous F) (y : ℝ) : Continuous fun x => F (x, y) :=
  hF.comp (continuous_id.prod_mk continuous_const)

theorem J_add {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    J (fun p => F p + G p) = J F + J G := by
  unfold J
  have : ∀ y, ∫ x in (0 : ℝ)..1, (F (x, y) + G (x, y)) =
      (∫ x in (0 : ℝ)..1, F (x, y)) + ∫ x in (0 : ℝ)..1, G (x, y) := fun y =>
    integral_add ((cont_slice hF y).intervalIntegrable _ _) ((cont_slice hG y).intervalIntegrable _ _)
  simp_rw [this]
  exact integral_add ((cont_inner hF).intervalIntegrable _ _) ((cont_inner hG).intervalIntegrable _ _)

theorem J_smul (c : ℝ) (F : ℝ × ℝ → ℝ) : J (fun p => c * F p) = c * J F := by
  unfold J
  simp_rw [intervalIntegral.integral_const_mul]

theorem J_mono {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ p, F p ≤ G p) : J F ≤ J G := by
  unfold J
  refine integral_mono_on zero_le_one ((cont_inner hF).intervalIntegrable _ _)
    ((cont_inner hG).intervalIntegrable _ _) fun y _ => ?_
  exact integral_mono_on zero_le_one ((cont_slice hF y).intervalIntegrable _ _)
    ((cont_slice hG y).intervalIntegrable _ _) fun x _ => h (x, y)

theorem J_nonneg {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h : ∀ p, 0 ≤ F p) : 0 ≤ J F := by
  have := J_mono continuous_const hF h
  simpa [J] using this

/-- A continuous function, nonnegative on `[0,1]`, with zero integral vanishes on `[0,1]`. -/
theorem zero_of_integral {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g y)
    (hI : ∫ y in (0 : ℝ)..1, g y = 0) : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y = 0 := by
  have hint : ∀ y ∈ Set.Ioo (0 : ℝ) 1, g y = 0 := by
    intro y hy
    by_contra hne
    have hpos : 0 < g y := lt_of_le_of_ne (h0 y (Set.Ioo_subset_Icc_self hy)) (Ne.symm hne)
    have hlt : (0 : ℝ) < ∫ y in (0 : ℝ)..1, g y := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae']
      · refine ⟨zero_lt_one, ?_⟩
        have hopen : IsOpen (Function.support g ∩ Set.Ioo 0 1) :=
          hg.isOpen_support.inter isOpen_Ioo
        have hne' : (Function.support g ∩ Set.Ioo 0 1).Nonempty := ⟨y, hpos.ne', hy⟩
        calc (0 : ENNReal) < MeasureTheory.volume (Function.support g ∩ Set.Ioo 0 1) :=
              hopen.measure_pos _ hne'
          _ ≤ MeasureTheory.volume (Function.support g ∩ Set.Ioc 0 1) :=
              MeasureTheory.measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self)
      · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        exact Filter.Eventually.of_forall fun z hz => by
          rw [Set.uIoc_of_le zero_le_one] at hz
          exact h0 z (Set.Ioc_subset_Icc_self hz)
      · exact hg.intervalIntegrable _ _
    linarith
  intro y hy
  have hcl : y ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact hy
  have : Set.EqOn g 0 (closure (Set.Ioo (0 : ℝ) 1)) :=
    Set.EqOn.closure hint hg continuous_const
  exact this hcl

/-- **`J` detects zero:** a continuous nonnegative `F` with `J F = 0` vanishes on `[0,1]²`. -/
theorem J_eq_zero {F : ℝ × ℝ → ℝ} (hF : Continuous F) (h0 : ∀ p, 0 ≤ F p) (hJ : J F = 0)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) : F (x, y) = 0 := by
  have hrow := zero_of_integral (cont_inner hF)
    (fun y _ => integral_nonneg zero_le_one fun x _ => h0 (x, y)) hJ y hy
  exact zero_of_integral (cont_slice hF y) (fun x _ => h0 (x, y)) hrow x hx

/-- Cauchy–Schwarz for `J`. -/
theorem J_cauchy_schwarz {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    J (fun p => F p * G p) ^ 2 ≤ J (fun p => F p ^ 2) * J (fun p => G p ^ 2) := by
  have expand : ∀ t : ℝ, J (fun p => (F p + t * G p) ^ 2) =
      J (fun p => F p ^ 2) + 2 * t * J (fun p => F p * G p) + t ^ 2 * J (fun p => G p ^ 2) := by
    intro t
    have e : (fun p => (F p + t * G p) ^ 2) =
        fun p => (F p ^ 2 + (2 * t) * (F p * G p)) + t ^ 2 * G p ^ 2 := by
      funext p; ring
    rw [e, J_add ((hF.pow 2).add (continuous_const.mul (hF.mul hG)))
      (continuous_const.mul (hG.pow 2)), J_add (hF.pow 2) (continuous_const.mul (hF.mul hG)),
      J_smul, J_smul]
  have hq : ∀ t : ℝ, 0 ≤ J (fun p => G p ^ 2) * t * t + (2 * J (fun p => F p * G p)) * t +
      J (fun p => F p ^ 2) := by
    intro t
    have := J_nonneg ((hF.add (continuous_const.mul hG)).pow 2) (fun p => sq_nonneg (F p + t * G p))
    rw [expand] at this
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

/-! ### Test functions and the Dirichlet inner product -/

/-- The open unit square. -/
def Ω : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- Test functions: `C¹` on `ℝ²`, zero outside `Ω`. -/
def Htest : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {u | ContDiff ℝ 1 u ∧ ∀ p ∉ Ω, u p = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun p hp => by
    show a p + b p = 0; rw [ha.2 p hp, hb.2 p hp, add_zero]⟩
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  smul_mem' := fun c {a} ha => ⟨contDiff_const.smul ha.1, fun p hp => by
    show c * a p = 0; rw [ha.2 p hp, mul_zero]⟩

/-- The test-function space as a bare vector space (no inherited topology). -/
def E : Type := ↥Htest

noncomputable instance : AddCommGroup E := inferInstanceAs (AddCommGroup ↥Htest)
noncomputable instance : Module ℝ E := inferInstanceAs (Module ℝ ↥Htest)

/-- The underlying function. -/
def E.f (u : E) : ℝ × ℝ → ℝ := (u : ↥Htest).1

theorem E.smooth (u : E) : ContDiff ℝ 1 u.f := (u : ↥Htest).2.1

theorem E.vanish (u : E) : ∀ p ∉ Ω, u.f p = 0 := (u : ↥Htest).2.2

@[simp] theorem E.add_f (u v : E) : (u + v).f = u.f + v.f := rfl
@[simp] theorem E.smul_f (c : ℝ) (u : E) : (c • u).f = c • u.f := rfl
@[simp] theorem E.zero_f : (0 : E).f = 0 := rfl

/-- Partial derivatives. -/
noncomputable def dx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ u p (1, 0)
noncomputable def dy (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ u p (0, 1)

theorem cont_dx {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (dx u) :=
  (hu.continuous_fderiv le_rfl).clm_apply continuous_const

theorem cont_dy {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (dy u) :=
  (hu.continuous_fderiv le_rfl).clm_apply continuous_const

theorem dx_add {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (p : ℝ × ℝ) :
    dx (u + v) p = dx u p + dx v p := by
  show fderiv ℝ (fun q => u q + v q) p (1, 0) = _
  rw [fderiv_add ((hu.differentiable le_rfl) p) ((hv.differentiable le_rfl) p)]; rfl

theorem dy_add {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (p : ℝ × ℝ) :
    dy (u + v) p = dy u p + dy v p := by
  show fderiv ℝ (fun q => u q + v q) p (0, 1) = _
  rw [fderiv_add ((hu.differentiable le_rfl) p) ((hv.differentiable le_rfl) p)]; rfl

theorem dx_smul {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (c : ℝ) (p : ℝ × ℝ) :
    dx (c • u) p = c * dx u p := by
  show fderiv ℝ (fun q => c • u q) p (1, 0) = _
  rw [fderiv_const_smul ((hu.differentiable le_rfl) p)]; rfl

theorem dy_smul {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (c : ℝ) (p : ℝ × ℝ) :
    dy (c • u) p = c * dy u p := by
  show fderiv ℝ (fun q => c • u q) p (0, 1) = _
  rw [fderiv_const_smul ((hu.differentiable le_rfl) p)]; rfl

theorem hasDeriv_x {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun x => u (x, y)) (dx u (x, y)) x := by
  have h1 := ((hu.differentiable le_rfl) (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prod (hasDerivAt_const x y)
  exact h1.comp_hasDerivAt x h2

/-- The Dirichlet inner product. -/
noncomputable def energy (u v : ℝ × ℝ → ℝ) : ℝ :=
  J (fun p => dx u p * dx v p + dy u p * dy v p)

theorem cont_integrand {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous fun p => dx u p * dx v p + dy u p * dy v p :=
  ((cont_dx hu).mul (cont_dx hv)).add ((cont_dy hu).mul (cont_dy hv))

/-- The Poincaré inequality for test functions: `∫∫ u² ≤ ∫∫ |∇u|²`. -/
theorem poincare_E (u : E) : J (fun p => u.f p ^ 2) ≤ energy u.f u.f := by
  have hu := u.smooth
  have hP := FormalPhys.PoincareSquare.poincare_gradient (u := fun x y => u.f (x, y))
    (ux := fun x y => dx u.f (x, y)) (uy := fun x y => dy u.f (x, y))
    (fun x y => hasDeriv_x hu x y) (hu.continuous.comp continuous_id)
    ((cont_dx hu).comp continuous_id) ((cont_dy hu).comp continuous_id)
    (fun y => u.vanish _ (by simp [Ω]))
  have hE : energy u.f u.f = J (fun p => dx u.f p ^ 2 + dy u.f p ^ 2) := by
    unfold energy; congr 1; funext p; ring
  rw [hE]; exact hP

/-- **Definiteness of the Dirichlet energy** (Poincaré). -/
theorem definite (u : E) (h : energy u.f u.f = 0) : u = 0 := by
  have hu := u.smooth
  have hP := FormalPhys.PoincareSquare.poincare_gradient (u := fun x y => u.f (x, y))
    (ux := fun x y => dx u.f (x, y)) (uy := fun x y => dy u.f (x, y))
    (fun x y => hasDeriv_x hu x y) (hu.continuous.comp continuous_id)
    ((cont_dx hu).comp continuous_id) ((cont_dy hu).comp continuous_id)
    (fun y => u.vanish _ (by simp [Ω]))
  have hE : J (fun p => dx u.f p ^ 2 + dy u.f p ^ 2) = 0 := by
    rw [← h, energy]; congr 1; funext p; ring
  have hJ : J (fun p => u.f p ^ 2) = 0 := by
    have h1 : J (fun p => u.f p ^ 2) ≤ 0 := by
      have := hP; unfold J at hE; unfold J; rw [hE] at this; exact this
    exact le_antisymm h1 (J_nonneg (hu.continuous.pow 2) fun p => sq_nonneg _)
  have hz : ∀ p, u.f p = 0 := by
    intro ⟨x, y⟩
    by_cases hp : (x, y) ∈ Ω
    · have := J_eq_zero (hu.continuous.pow 2) (fun p => sq_nonneg _) hJ
        (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    · exact u.vanish _ hp
  exact Subtype.ext (funext hz)

/-! ### The inner product space and the weak Dirichlet problem -/

theorem energy_nonneg (u : E) : 0 ≤ energy u.f u.f :=
  J_nonneg (cont_integrand u.smooth u.smooth) fun p => by
    nlinarith [sq_nonneg (dx u.f p), sq_nonneg (dy u.f p)]

/-- The Dirichlet inner product on test functions. -/
noncomputable instance core : InnerProductSpace.Core ℝ E where
  inner u v := energy u.f v.f
  conj_symm u v := by
    show (starRingEnd ℝ) (energy v.f u.f) = energy u.f v.f
    rw [conj_trivial]; unfold energy; congr 1; funext p; ring
  nonneg_re u := by
    show 0 ≤ RCLike.re (energy u.f u.f)
    rw [RCLike.re_to_real]; exact energy_nonneg u
  definite u h := definite u h
  add_left u v w := by
    show energy (u + v).f w.f = energy u.f w.f + energy v.f w.f
    rw [E.add_f]; unfold energy
    rw [← J_add (cont_integrand u.smooth w.smooth) (cont_integrand v.smooth w.smooth)]
    congr 1; funext p
    rw [dx_add u.smooth v.smooth, dy_add u.smooth v.smooth]; ring
  smul_left u v c := by
    show energy (c • u).f v.f = (starRingEnd ℝ) c * energy u.f v.f
    rw [conj_trivial, E.smul_f]; unfold energy
    rw [← J_smul]
    congr 1; funext p
    rw [dx_smul u.smooth, dy_smul u.smooth]; ring

noncomputable instance instNormed : NormedAddCommGroup E :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ core

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ E :=
  InnerProductSpace.ofCore core

theorem inner_def (u v : E) : (inner u v : ℝ) = energy u.f v.f := rfl

theorem norm_sq_eq (u : E) : ‖u‖ ^ 2 = energy u.f u.f := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

/-- The load `v ↦ ∫∫ f v`. -/
noncomputable def load (f : ℝ × ℝ → ℝ) (hf : Continuous f) : E →ₗ[ℝ] ℝ where
  toFun v := J (fun p => f p * v.f p)
  map_add' u v := by
    simp only [E.add_f, Pi.add_apply, mul_add]
    exact J_add (hf.mul u.smooth.continuous) (hf.mul v.smooth.continuous)
  map_smul' c u := by
    simp only [E.smul_f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← J_smul]; congr 1; funext p; ring

/-- **The load is bounded in the energy norm:** `|∫∫ f v| ≤ ‖f‖_{L²} ‖v‖`. -/
theorem load_bound (f : ℝ × ℝ → ℝ) (hf : Continuous f) (v : E) :
    |load f hf v| ≤ Real.sqrt (J (fun p => f p ^ 2)) * ‖v‖ := by
  have hcs := J_cauchy_schwarz hf v.smooth.continuous
  have hP := poincare_E v
  have hf2 : 0 ≤ J (fun p => f p ^ 2) := J_nonneg (hf.pow 2) fun p => sq_nonneg _
  have key : (load f hf v) ^ 2 ≤ (Real.sqrt (J (fun p => f p ^ 2)) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf2, norm_sq_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hP hf2)
  have hb : 0 ≤ Real.sqrt (J (fun p => f p ^ 2)) * ‖v‖ := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hb]
  exact Real.sqrt_le_sqrt key

open UniformSpace in
/-- **The weak Dirichlet problem on the square:** for every continuous `f` there is exactly one
`u ∈ H¹₀(Ω)` (the completion of the test functions in the energy norm) with
`∫∫ ∇u·∇v = ∫∫ f v` for every test function `v`. -/
theorem dirichlet_weak (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∃! u : Completion E, ∀ v : E, inner u (v : Completion E) = J (fun p => f p * v.f p) :=
  FormalPhys.EnergyCompletion.weak_solution_of_bound (load f hf) _ (load_bound f hf)

open UniformSpace in
/-- **Energy bound** for the weak solution: `‖u‖_{H¹₀} ≤ ‖f‖_{L²}`. -/
theorem dirichlet_energy (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ‖(InnerProductSpace.toDual ℝ (Completion E)).symm
      (FormalPhys.EnergyCompletion.load (FormalPhys.EnergyCompletion.ofBound (load f hf) _
        (load_bound f hf)))‖ ≤ Real.sqrt (J (fun p => f p ^ 2)) :=
  FormalPhys.EnergyCompletion.energy_bound (load f hf) (Real.sqrt_nonneg _) (load_bound f hf)

end FormalPhys.H10Square
