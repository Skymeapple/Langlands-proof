import FormalPhys.SobolevH10
import FormalPhys.WeakDirichlet

/-!
# Regularity of weak solutions in one dimension

`SobolevH10.lean` produces, for every load, a unique weak solution of `−u'' = f`,
`u(0) = u(1) = 0`, in the Hilbert space `H¹₀(0,1)` (modelled by derivatives `v ∈ L²(0,1)`
with zero mean, `u = ∫₀ˣ v`). `WeakDirichlet.lean` writes down the classical solution
`u(x) = Cx − ∫₀ˣ (x − y) f(y) dy`. This module proves that **for continuous `f` the abstract
weak solution is the classical one**, hence `C²`:

* `toL2_const`: constants are multiples of `one`;
* `deriv_mem_H`: the classical derivative `u' = C − ∫₀ˣ f` has zero mean, so lies in `H¹₀`;
* `deriv_solves`: it satisfies the weak equation `⟪u', w⟫ = ⟪F, w⟫` for every `w ∈ H¹₀`, where
  `F = −∫₀ˣ f` is the load of `−u'' = f`;
* `weak_deriv_eq`: **the weak solution's derivative is `u'` in `L²`** (uniqueness);
* `regularity`: the weak solution `prim v` equals the classical `u` on `[0, 1]`, which is
  `C²` with `−u'' = f` and the Dirichlet conditions: weak solutions are classical.
-/

noncomputable section

open MeasureTheory Set RealInnerProductSpace Filter

namespace FormalPhys.Regularity1D

open FormalPhys.SobolevH10 FormalPhys.WeakDirichlet

theorem memL2 {g : ℝ → ℝ} (hg : Continuous g) : Memℒp g 2 μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Memℒp.of_bound hg.aestronglyMeasurable M ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun x hx => hM x (Ioc_subset_Icc_self hx))

/-- A continuous function as an element of `L²(0,1)`. -/
def toL2 {g : ℝ → ℝ} (hg : Continuous g) : L2 := (memL2 hg).toLp g

theorem toL2_ae {g : ℝ → ℝ} (hg : Continuous g) : (toL2 hg : ℝ → ℝ) =ᵐ[μ] g :=
  (memL2 hg).coeFn_toLp

theorem one_ae : (one : ℝ → ℝ) =ᵐ[μ] fun _ => (1 : ℝ) := by
  have h := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Ioc (0 : ℝ) 1) (hs := measurableSet_Ioc)
    (hμs := μ_ne_top _) (c := (1 : ℝ))
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with x hx hmem
  simp only [one, ind]
  rw [hx, indicator_of_mem hmem]

/-- Constants are multiples of `one`. -/
theorem toL2_const (c : ℝ) : toL2 (continuous_const : Continuous fun _ : ℝ => c) = c • one := by
  apply Lp.ext
  filter_upwards [toL2_ae (continuous_const : Continuous fun _ : ℝ => c), Lp.coeFn_smul c one,
    one_ae] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]

variable {f : ℝ → ℝ}

theorem cont_F1 (hf : Continuous f) : Continuous (F1 f) :=
  continuous_iff_continuousAt.2 fun x => (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

/-- The classical derivative `u' = C − ∫₀ˣ f`. -/
def g (f : ℝ → ℝ) (x : ℝ) : ℝ := C f - F1 f x

theorem cont_g (hf : Continuous f) : Continuous (g f) := continuous_const.sub (cont_F1 hf)

/-- The load `F = −∫₀ˣ f` of `−u'' = f`. -/
def load (hf : Continuous f) : L2 := toL2 (cont_F1 hf).neg

theorem integral_Ioc_eq {h : ℝ → ℝ} (v : L2) (hv : (v : ℝ → ℝ) =ᵐ[μ] h) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : ∫ t in Ioc 0 x, v t ∂μ = ∫ t in (0 : ℝ)..x, h t := by
  rw [integral_congr_ae (ae_restrict_of_ae hv), Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc_right hx1), intervalIntegral.integral_of_le hx0]

theorem prim_g (hf : Continuous f) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    prim (toL2 (cont_g hf)) x = u f x := by
  rw [prim, integral_Ioc_eq _ (toL2_ae (cont_g hf)) hx0 hx1]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun y _ => (u_strong hf y).1) ((cont_g hf).intervalIntegrable _ _)
  rw [u_zero, sub_zero] at this
  exact this

/-- The classical derivative has zero mean: it lies in `H¹₀(0,1)`. -/
theorem deriv_mem_H (hf : Continuous f) : toL2 (cont_g hf) ∈ H := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, one, inner_ind]
  have := prim_g hf zero_le_one le_rfl
  rw [prim, u_one hf] at this
  exact this

/-- `u' − F` is the constant `C`. -/
theorem g_sub_load (hf : Continuous f) : toL2 (cont_g hf) - load hf = C f • one := by
  rw [← toL2_const]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (toL2 (cont_g hf)) (load hf), toL2_ae (cont_g hf),
    toL2_ae (cont_F1 hf).neg, toL2_ae (continuous_const : Continuous fun _ : ℝ => C f)]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, load, h3, h4, g]; ring

/-- **The classical derivative solves the weak problem.** -/
theorem deriv_solves (hf : Continuous f) (w : H) :
    ⟪((⟨toL2 (cont_g hf), deriv_mem_H hf⟩ : H) : L2), (w : L2)⟫ = ⟪load hf, (w : L2)⟫ := by
  have hw : ⟪one, (w : L2)⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
  have e : toL2 (cont_g hf) = load hf + C f • one := by rw [← g_sub_load hf]; abel
  show ⟪toL2 (cont_g hf), (w : L2)⟫ = _
  rw [e, inner_add_left, inner_smul_left, hw, mul_zero, add_zero]

/-- **The weak solution's derivative is the classical `u'`.** -/
theorem weak_deriv_eq (hf : Continuous f) {v : H}
    (hv : ∀ w : H, ⟪(v : L2), w⟫ = ⟪load hf, (w : L2)⟫) : (v : L2) = toL2 (cont_g hf) := by
  have := (dirichlet_weak (load hf)).unique hv (deriv_solves hf)
  rw [this]

/-- **Regularity:** the weak `H¹₀(0,1)` solution of `−u'' = f` (continuous `f`) is the classical
solution: `prim v = u` on `[0, 1]`, and `u` is `C²` with `−u'' = f`, `u(0) = u(1) = 0`. -/
theorem regularity (hf : Continuous f) {v : H}
    (hv : ∀ w : H, ⟪(v : L2), w⟫ = ⟪load hf, (w : L2)⟫) :
    (∀ x ∈ Icc (0 : ℝ) 1, prim v x = u f x) ∧
      (∀ x, HasDerivAt (u f) (g f x) x ∧ HasDerivAt (g f) (-f x) x) ∧
      u f 0 = 0 ∧ u f 1 = 0 := by
  refine ⟨fun x hx => ?_, fun x => u_strong hf x, u_zero, u_one hf⟩
  rw [weak_deriv_eq hf hv]
  exact prim_g hf hx.1 hx.2

end FormalPhys.Regularity1D
