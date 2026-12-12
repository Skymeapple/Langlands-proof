import FormalPhys.PoincareSquare
import FormalPhys.EnergyCompletion

/-!
# `H¹₀` and the weak Dirichlet problem in every dimension

The energy space for `−Δu = f` with `u = 0` on `∂D`, for **any bounded open set `D ⊆ ℝⁿ⁺¹`,
in every dimension** (in particular `n + 1 ≥ 3`). Test functions are the `C¹` functions with
compact support vanishing outside `D`; the Dirichlet inner product is
`⟨u, v⟩ = ∫ ∇u·∇v = ∫ Σᵢ ∂ᵢu ∂ᵢv` (Lebesgue integral over `ℝⁿ⁺¹`).

* `poincare_line`: the 1-D inequality `∫ g² ≤ (b − a)² ∫ g'²` for `C¹` functions vanishing
  outside `(a, b)`;
* `split`: Fubini, slicing `ℝⁿ⁺¹ = ℝ × ℝⁿ` along the first coordinate;
* `poincare`: **`∫ u² ≤ (b − a)² ∫ (∂₀u)²`** for test functions vanishing outside the slab
  `a < x₀ < b`, by the 1-D inequality on every line;
* `bounded_slab`: every bounded set lies in such a slab;
* `definite`: the Dirichlet energy is definite, so test functions form a real inner product
  space (`instInnerProductSpace`), whose completion is `H¹₀(D)`;
* `load_bound`: `|∫ f v| ≤ ‖f‖_{L²}(b − a)‖v‖_{H¹₀}` for every continuous `f ∈ L²`;
* `dirichlet_weak`: **there is exactly one `u ∈ H¹₀(D)` with `∫ ∇u·∇v = ∫ f v` for all test
  functions `v`**, with the energy bound `dirichlet_energy`.
-/

open MeasureTheory Set Filter Topology

namespace FormalPhys.H10Rn

variable {n : ℕ}

/-- `ℝⁿ⁺¹`. -/
abbrev X (n : ℕ) := Fin (n + 1) → ℝ

/-! ### The one-dimensional inequality on the whole line -/

theorem deriv_zero_outside {g g' : ℝ → ℝ} {a b : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : ∀ x, x ∉ Ioo a b → g x = 0) {x : ℝ} (hx : x ∉ Icc a b) : g' x = 0 := by
  have hev : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact h0 y fun h => hy (Ioo_subset_Icc_self h)
  exact (hg x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)

theorem poincare_line {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') (h0 : ∀ x, x ∉ Ioo a b → g x = 0) :
    ∫ x, g x ^ 2 ≤ (b - a) ^ 2 * ∫ x, g' x ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hpt : ∀ x ∈ Icc a b, g x ^ 2 ≤ (b - a) * ∫ s in a..b, g' s ^ 2 := by
    intro x hx
    have hftc : ∫ s in a..x, g' s = g x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
        (hg'.intervalIntegrable _ _), h0 a fun h => lt_irrefl a h.1, sub_zero]
    have hcs := FormalPhys.PoincareSquare.cauchy_schwarz (f := fun _ => (1 : ℝ))
      continuous_const hg' hx.1
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    rw [hftc] at hcs
    have hmono : ∫ s in a..x, g' s ^ 2 ≤ ∫ s in a..b, g' s ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun s => sq_nonneg _) ((hg'.pow 2).intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ s in a..x, g' s ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 fun s _ => sq_nonneg _
    calc g x ^ 2 ≤ (x - a) * ∫ s in a..x, g' s ^ 2 := hcs
      _ ≤ (b - a) * ∫ s in a..b, g' s ^ 2 :=
        mul_le_mul (by linarith [hx.2]) hmono hnn (by linarith [hx.1, hx.2])
  have e1 : ∫ x, g x ^ 2 = ∫ x in a..b, g x ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [h0 x fun h => hx (Ioo_subset_Ioc_self h)]; ring
  have e2 : ∫ x, g' x ^ 2 = ∫ x in a..b, g' x ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [deriv_zero_outside hg h0 hx]; ring
  rw [e1, e2]
  calc ∫ x in a..b, g x ^ 2 ≤ ∫ _ in a..b, (b - a) * ∫ s in a..b, g' s ^ 2 :=
        intervalIntegral.integral_mono_on hab ((hgc.pow 2).intervalIntegrable _ _)
          (intervalIntegrable_const (c := (b - a) * ∫ s in a..b, g' s ^ 2)) hpt
    _ = (b - a) ^ 2 * ∫ s in a..b, g' s ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### Slicing `ℝⁿ⁺¹` -/

theorem hasDerivAt_cons (y : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (Fin.cons x y : X n)) (Pi.single 0 1) x := by
  rw [hasDerivAt_pi]
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa using hasDerivAt_id x
  · simpa using hasDerivAt_const x (y k)

theorem continuous_cons (y : Fin n → ℝ) : Continuous fun x : ℝ => (Fin.cons x y : X n) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_cons y x).continuousAt

theorem cons_eq (z : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z = Fin.cons z.1 z.2 := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']

/-- **Fubini** along the first coordinate. -/
theorem split {F : X n → ℝ} (hF : Integrable F) :
    Integrable (fun y : Fin n → ℝ => ∫ x : ℝ, F (Fin.cons x y)) ∧
      ∫ p, F p = ∫ y : Fin n → ℝ, ∫ x : ℝ, F (Fin.cons x y) := by
  have hm := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
  have hi := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have hfun : F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm =
      fun z => F (Fin.cons z.1 z.2) := funext fun z => by simp only [Function.comp, cons_eq]
  rw [hfun] at hi
  refine ⟨hi.integral_prod_right, ?_⟩
  have h := hm.integral_comp (MeasurableEquiv.measurableEmbedding _) F
  simp only [cons_eq] at h
  calc ∫ p, F p = ∫ p, F p ∂(Measure.pi fun _ => volume) := rfl
    _ = _ := h.symm
    _ = _ := integral_prod_symm _ hi

/-! ### Partial derivatives and the Poincaré inequality -/

/-- The partial derivative `∂ᵢu`. -/
noncomputable def pd (i : Fin (n + 1)) (u : X n → ℝ) (p : X n) : ℝ :=
  fderiv ℝ u p (Pi.single i 1)

theorem cont_pd {u : X n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin (n + 1)) : Continuous (pd i u) :=
  (hu.continuous_fderiv le_rfl).clm_apply continuous_const

theorem pd_zero {u : X n → ℝ} (i : Fin (n + 1)) {p : X n} (hp : p ∉ tsupport u) :
    pd i u p = 0 := by
  have : fderiv ℝ u p = 0 := Function.nmem_support.1 fun h => hp (support_fderiv_subset ℝ h)
  simp [pd, this]

theorem pd_add {u v : X n → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (i : Fin (n + 1))
    (p : X n) : pd i (u + v) p = pd i u p + pd i v p := by
  show fderiv ℝ (fun q => u q + v q) p _ = _
  rw [fderiv_add ((hu.differentiable le_rfl) p) ((hv.differentiable le_rfl) p)]; rfl

theorem pd_smul {u : X n → ℝ} (hu : ContDiff ℝ 1 u) (c : ℝ) (i : Fin (n + 1)) (p : X n) :
    pd i (c • u) p = c * pd i u p := by
  show fderiv ℝ (fun q => c • u q) p _ = _
  rw [fderiv_const_smul ((hu.differentiable le_rfl) p)]; rfl

theorem hasDeriv_line {u : X n → ℝ} (hu : ContDiff ℝ 1 u) (y : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun x => u (Fin.cons x y)) (pd 0 u (Fin.cons x y)) x :=
  ((hu.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_cons y x)

theorem integrable_of {F u : X n → ℝ} (hF : Continuous F) (hc : HasCompactSupport u)
    (h : ∀ p, p ∉ tsupport u → F p = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport
    (hc.mono' fun p hp => by_contra fun h' => hp (h p h'))

/-- **The Poincaré inequality in every dimension:** `∫ u² ≤ (b − a)² ∫ (∂₀u)²`. -/
theorem poincare {u : X n → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {a b : ℝ}
    (hab : a ≤ b) (h0 : ∀ p : X n, p 0 ∉ Ioo a b → u p = 0) :
    ∫ p, u p ^ 2 ≤ (b - a) ^ 2 * ∫ p, pd 0 u p ^ 2 := by
  have hI1 : Integrable fun p => u p ^ 2 :=
    integrable_of (hu.continuous.pow 2) hc fun p hp => by
      rw [image_eq_zero_of_nmem_tsupport hp]; ring
  have hI2 : Integrable fun p => pd 0 u p ^ 2 :=
    integrable_of ((cont_pd hu 0).pow 2) hc fun p hp => by rw [pd_zero 0 hp]; ring
  obtain ⟨i1, e1⟩ := split hI1
  obtain ⟨i2, e2⟩ := split hI2
  rw [e1, e2, ← integral_mul_left]
  refine integral_mono i1 (i2.const_mul _) fun y => ?_
  exact poincare_line hab (fun x => hasDeriv_line hu y x)
    ((cont_pd hu 0).comp (continuous_cons y)) fun x hx => h0 _ (by simpa using hx)

/-- Every bounded set lies in a slab `a < x₀ < b`. -/
theorem bounded_slab {D : Set (X n)} (hD : Bornology.IsBounded D) :
    ∃ a b : ℝ, a < b ∧ ∀ p ∈ D, a < p 0 ∧ p 0 < b := by
  obtain ⟨C, hC⟩ := hD.exists_norm_le
  refine ⟨-|C| - 1, |C| + 1, by linarith [abs_nonneg C], fun p hp => ?_⟩
  have h1 : |p 0| ≤ C :=
    (show |p 0| ≤ ‖p‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm p 0).trans (hC p hp)
  have h2 := le_abs_self C
  constructor <;> linarith [abs_le.1 h1]

/-! ### The energy space of a domain -/

/-- A domain inside the slab `a < x₀ < b` (every bounded set is one, `bounded_slab`). -/
structure Dom (n : ℕ) where
  D : Set (X n)
  a : ℝ
  b : ℝ
  hab : a < b
  slab : ∀ p ∈ D, a < p 0 ∧ p 0 < b

variable (Ω : Dom n)

/-- Test functions: `C¹`, compactly supported, zero outside `D`. -/
def Htest : Submodule ℝ (X n → ℝ) where
  carrier := {u | ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ ∀ p ∉ Ω.D, u p = 0}
  add_mem' := fun {u v} hu hv => ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun p hp => by
    show u p + v p = 0; rw [hu.2.2 p hp, hv.2.2 p hp, add_zero]⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun _ _ => rfl⟩
  smul_mem' := fun c {u} hu => ⟨contDiff_const.smul hu.1,
    hu.2.1.mono (fun p hp => by
      simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hp ⊢
      exact right_ne_zero_of_mul hp), fun p hp => by
      show c * u p = 0; rw [hu.2.2 p hp, mul_zero]⟩

/-- The test-function space as a bare vector space. -/
def E : Type := ↥(Htest Ω)

noncomputable instance : AddCommGroup (E Ω) := inferInstanceAs (AddCommGroup ↥(Htest Ω))
noncomputable instance : Module ℝ (E Ω) := inferInstanceAs (Module ℝ ↥(Htest Ω))

variable {Ω}

def E.f (u : E Ω) : X n → ℝ := (u : ↥(Htest Ω)).1
theorem E.smooth (u : E Ω) : ContDiff ℝ 1 u.f := (u : ↥(Htest Ω)).2.1
theorem E.cs (u : E Ω) : HasCompactSupport u.f := (u : ↥(Htest Ω)).2.2.1
theorem E.vanish (u : E Ω) : ∀ p ∉ Ω.D, u.f p = 0 := (u : ↥(Htest Ω)).2.2.2
@[simp] theorem E.add_f (u v : E Ω) : (u + v).f = u.f + v.f := rfl
@[simp] theorem E.smul_f (c : ℝ) (u : E Ω) : (c • u).f = c • u.f := rfl

theorem E.slab0 (u : E Ω) : ∀ p : X n, p 0 ∉ Ioo Ω.a Ω.b → u.f p = 0 := fun p hp =>
  u.vanish p fun hD => hp (Ω.slab p hD)

/-- The Dirichlet integrand `∇u·∇v`. -/
noncomputable def grad (u v : X n → ℝ) (p : X n) : ℝ := ∑ i, pd i u p * pd i v p

theorem cont_grad {u v : X n → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous (grad u v) :=
  continuous_finset_sum _ fun i _ => (cont_pd hu i).mul (cont_pd hv i)

theorem integrable_grad {u v : X n → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport u) : Integrable (grad u v) :=
  integrable_of (cont_grad hu hv) hc fun p hp => by simp [grad, pd_zero _ hp]

/-- The Dirichlet inner product `∫ ∇u·∇v`. -/
noncomputable def energy (u v : X n → ℝ) : ℝ := ∫ p, grad u v p

theorem energy_nonneg (u : E Ω) : 0 ≤ energy u.f u.f :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Poincaré for test functions: `∫ u² ≤ (b − a)² ‖u‖²`. -/
theorem poincare_E (u : E Ω) : ∫ p, u.f p ^ 2 ≤ (Ω.b - Ω.a) ^ 2 * energy u.f u.f := by
  refine (poincare u.smooth u.cs Ω.hab.le u.slab0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine integral_mono (integrable_of ((cont_pd u.smooth 0).pow 2) u.cs fun p hp => by
    rw [pd_zero 0 hp]; ring) (integrable_grad u.smooth u.smooth u.cs) fun p => ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => pd i u.f p * pd i u.f p)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ 0)

/-- **Definiteness of the Dirichlet energy.** -/
theorem definite (u : E Ω) (h : energy u.f u.f = 0) : u = 0 := by
  have hP := poincare_E u
  rw [h, mul_zero] at hP
  have hI : Integrable fun p => u.f p ^ 2 :=
    integrable_of (u.smooth.continuous.pow 2) u.cs fun p hp => by
      rw [image_eq_zero_of_nmem_tsupport hp]; ring
  have h0 : ∫ p, u.f p ^ 2 = 0 := le_antisymm hP (integral_nonneg fun p => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (u.f p)) hI).1 h0
  have heq : (fun p => u.f p ^ 2) = fun _ => (0 : ℝ) :=
    (Continuous.ae_eq_iff_eq volume (u.smooth.continuous.pow 2) continuous_const).1 hae
  have hz : u.f = 0 := funext fun p => pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (congrFun heq p)
  exact Subtype.ext hz

noncomputable instance core : InnerProductSpace.Core ℝ (E Ω) where
  inner u v := energy u.f v.f
  conj_symm u v := by
    show (starRingEnd ℝ) (energy v.f u.f) = energy u.f v.f
    rw [conj_trivial]; unfold energy grad; congr 1; funext p
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  nonneg_re u := by
    show 0 ≤ RCLike.re (energy u.f u.f)
    rw [RCLike.re_to_real]; exact energy_nonneg u
  definite u h := definite u h
  add_left u v w := by
    show energy (u + v).f w.f = energy u.f w.f + energy v.f w.f
    rw [E.add_f]; unfold energy
    rw [← integral_add (integrable_grad u.smooth w.smooth u.cs)
      (integrable_grad v.smooth w.smooth v.cs)]
    congr 1; funext p
    simp only [grad, pd_add u.smooth v.smooth, add_mul, Finset.sum_add_distrib]
  smul_left u v c := by
    show energy (c • u).f v.f = (starRingEnd ℝ) c * energy u.f v.f
    rw [conj_trivial, E.smul_f]; unfold energy
    rw [← integral_mul_left]
    congr 1; funext p
    simp only [grad, pd_smul u.smooth, Finset.mul_sum, mul_assoc]

noncomputable instance instNormed : NormedAddCommGroup (E Ω) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (E Ω) _ _ _ core

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (E Ω) :=
  InnerProductSpace.ofCore core

theorem inner_def (u v : E Ω) : (inner u v : ℝ) = energy u.f v.f := rfl

theorem norm_sq_eq (u : E Ω) : ‖u‖ ^ 2 = energy u.f u.f := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

/-! ### The load and the weak Dirichlet problem -/

/-- Cauchy–Schwarz for Lebesgue integrals. -/
theorem cauchy_schwarz {f g : X n → ℝ} (hf : Integrable fun p => f p ^ 2)
    (hg : Integrable fun p => g p ^ 2) (hfg : Integrable fun p => f p * g p) :
    (∫ p, f p * g p) ^ 2 ≤ (∫ p, f p ^ 2) * ∫ p, g p ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ (∫ p, g p ^ 2) * t * t + (2 * ∫ p, f p * g p) * t + ∫ p, f p ^ 2 := by
    intro t
    have e : ∫ p, (f p + t * g p) ^ 2 = (∫ p, g p ^ 2) * t * t
        + (2 * ∫ p, f p * g p) * t + ∫ p, f p ^ 2 := by
      have e1 : ∀ p, (f p + t * g p) ^ 2 = (t * t * g p ^ 2 + 2 * t * (f p * g p)) + f p ^ 2 :=
        fun p => by ring
      simp_rw [e1]
      have hA : Integrable fun p => t * t * g p ^ 2 + 2 * t * (f p * g p) :=
        (hg.const_mul _).add (hfg.const_mul _)
      rw [integral_add hA hf,
        integral_add (hg.const_mul _) (hfg.const_mul _), integral_mul_left, integral_mul_left]
      ring
    rw [← e]
    exact integral_nonneg fun p => sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

variable (Ω)

/-- The load `v ↦ ∫ f v`. -/
noncomputable def load (f : X n → ℝ) (hf : Continuous f) : E Ω →ₗ[ℝ] ℝ where
  toFun v := ∫ p, f p * v.f p
  map_add' u v := by
    simp only [E.add_f, Pi.add_apply, mul_add]
    exact integral_add
      (integrable_of (hf.mul u.smooth.continuous) u.cs fun p hp => by
        rw [image_eq_zero_of_nmem_tsupport hp, mul_zero])
      (integrable_of (hf.mul v.smooth.continuous) v.cs fun p hp => by
        rw [image_eq_zero_of_nmem_tsupport hp, mul_zero])
  map_smul' c u := by
    simp only [E.smul_f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_mul_left]; congr 1; funext p; ring

/-- **The load is bounded:** `|∫ f v| ≤ ‖f‖_{L²} (b − a) ‖v‖_{H¹₀}`. -/
theorem load_bound (f : X n → ℝ) (hf : Continuous f) (hf2 : Integrable fun p => f p ^ 2)
    (v : E Ω) :
    |load Ω f hf v| ≤ (Real.sqrt (∫ p, f p ^ 2) * (Ω.b - Ω.a)) * ‖v‖ := by
  have hv2 : Integrable fun p => v.f p ^ 2 :=
    integrable_of (v.smooth.continuous.pow 2) v.cs fun p hp => by
      rw [image_eq_zero_of_nmem_tsupport hp]; ring
  have hfv : Integrable fun p => f p * v.f p :=
    integrable_of (hf.mul v.smooth.continuous) v.cs fun p hp => by
      rw [image_eq_zero_of_nmem_tsupport hp, mul_zero]
  have hcs := cauchy_schwarz hf2 hv2 hfv
  have hP := poincare_E v
  have hF : 0 ≤ ∫ p, f p ^ 2 := integral_nonneg fun p => sq_nonneg _
  have hba : 0 ≤ Ω.b - Ω.a := by linarith [Ω.hab]
  have key : (load Ω f hf v) ^ 2 ≤ ((Real.sqrt (∫ p, f p ^ 2) * (Ω.b - Ω.a)) * ‖v‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hF, norm_sq_eq]
    calc (load Ω f hf v) ^ 2 ≤ (∫ p, f p ^ 2) * ∫ p, v.f p ^ 2 := hcs
      _ ≤ (∫ p, f p ^ 2) * ((Ω.b - Ω.a) ^ 2 * energy v.f v.f) :=
        mul_le_mul_of_nonneg_left hP hF
      _ = _ := by ring
  have hb : 0 ≤ (Real.sqrt (∫ p, f p ^ 2) * (Ω.b - Ω.a)) * ‖v‖ := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hb]
  exact Real.sqrt_le_sqrt key

open UniformSpace in
/-- **The weak Dirichlet problem in every dimension:** for every continuous `f ∈ L²` there is
exactly one `u ∈ H¹₀(D)` with `∫ ∇u·∇v = ∫ f v` for every test function `v`. -/
theorem dirichlet_weak (f : X n → ℝ) (hf : Continuous f) (hf2 : Integrable fun p => f p ^ 2) :
    ∃! u : Completion (E Ω), ∀ v : E Ω, inner u (v : Completion (E Ω)) = ∫ p, f p * v.f p :=
  FormalPhys.EnergyCompletion.weak_solution_of_bound (load Ω f hf) _ (load_bound Ω f hf hf2)

open UniformSpace in
/-- **Energy bound:** `‖u‖_{H¹₀} ≤ (b − a) ‖f‖_{L²}`. -/
theorem dirichlet_energy (f : X n → ℝ) (hf : Continuous f) (hf2 : Integrable fun p => f p ^ 2) :
    ‖(InnerProductSpace.toDual ℝ (Completion (E Ω))).symm
      (FormalPhys.EnergyCompletion.load (FormalPhys.EnergyCompletion.ofBound (load Ω f hf) _
        (load_bound Ω f hf hf2)))‖ ≤ Real.sqrt (∫ p, f p ^ 2) * (Ω.b - Ω.a) :=
  FormalPhys.EnergyCompletion.energy_bound (load Ω f hf)
    (mul_nonneg (Real.sqrt_nonneg _) (by linarith [Ω.hab])) (load_bound Ω f hf hf2)

/-- Every bounded domain, in every dimension, carries this theory. -/
theorem exists_dom {D : Set (X n)} (hD : Bornology.IsBounded D) : ∃ Ω : Dom n, Ω.D = D := by
  obtain ⟨a, b, hab, h⟩ := bounded_slab hD
  exact ⟨⟨D, a, b, hab, h⟩, rfl⟩

end FormalPhys.H10Rn
