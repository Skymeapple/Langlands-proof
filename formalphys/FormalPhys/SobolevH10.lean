import Mathlib
import FormalPhys.LaxMilgram

/-!
# The Sobolev space `H¹₀(0,1)` as a Hilbert space, and weak solutions of `−u'' = f`

A function `u ∈ H¹₀(0,1)` is determined by its weak derivative `u' ∈ L²(0,1)` through
`u(x) = ∫₀ˣ u'`, and the boundary condition `u(1) = 0` says `∫₀¹ u' = ⟪1, u'⟫ = 0`. With the
energy inner product `⟪u, w⟫_{H¹₀} = ∫ u' w'`, the derivative map is therefore an
isometric isomorphism from `H¹₀(0,1)` onto the closed subspace `H = (ℝ ∙ 1)ᗮ ⊂ L²(0,1)`.
We take `H` as the model of `H¹₀`: it is a complete inner-product space.

* `prim v x = ∫₀ˣ v` is the function with weak derivative `v`;
  `prim_zero` and `prim_one` give the Dirichlet boundary values `u(0) = u(1) = 0` on `H`.
* `prim_bound`: the Poincaré/Sobolev bound `|u(x)| ≤ ‖u'‖_{L²}`.
* `prim_holder`: the 1-D **Sobolev embedding** `H¹ ⊂ C^{0,1/2}`:
  `|u(y) − u(x)| ≤ (y − x)^{1/2} ‖u'‖_{L²}`.
* `dirichlet_weak`: for every load `F ∈ L²` there is exactly one `v ∈ H` with
  `⟪v, w⟫ = ⟪F, w⟫` for all `w ∈ H`, by `LaxMilgram.exists_unique_weak`. For `F = −∫ f`
  (so `F' = −f`) this is the weak form `∫ u' w' = ∫ f w` of `−u'' = f`, `u(0) = u(1) = 0`.
* `proj_solves`, `solution_eq_proj`, `stability`: the solution is the orthogonal
  projection of `F` onto `H`, with `‖u'‖ ≤ ‖F‖` and hence `|u(x)| ≤ ‖F‖`.
-/

noncomputable section

open MeasureTheory Set RealInnerProductSpace

namespace FormalPhys.SobolevH10

/-- Lebesgue measure on `(0, 1]`. -/
abbrev μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply_univ]⟩

/-- `L²(0,1)`. -/
abbrev L2 := Lp ℝ 2 μ

lemma μ_ne_top (s : Set ℝ) : μ s ≠ ⊤ := measure_ne_top μ s

lemma μ_le_one (s : Set ℝ) : (μ s).toReal ≤ 1 := by
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  calc μ s ≤ μ univ := measure_mono (subset_univ s)
    _ = ENNReal.ofReal 1 := by simp [μ, Measure.restrict_apply_univ]

lemma μ_Ioc_le {x y : ℝ} (hxy : x ≤ y) : (μ (Ioc x y)).toReal ≤ y - x := by
  apply ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hxy)
  calc μ (Ioc x y) ≤ volume (Ioc x y) := by
        rw [Measure.restrict_apply measurableSet_Ioc]; exact measure_mono inter_subset_left
    _ = ENNReal.ofReal (y - x) := Real.volume_Ioc

/-- The indicator of a set as an element of `L²`. -/
def ind (s : Set ℝ) (hs : MeasurableSet s) : L2 := indicatorConstLp 2 hs (μ_ne_top s) (1 : ℝ)

lemma norm_ind (s : Set ℝ) (hs : MeasurableSet s) :
    ‖ind s hs‖ = (μ s).toReal ^ (1 / 2 : ℝ) := by
  rw [ind, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp

lemma norm_ind_le (s : Set ℝ) (hs : MeasurableSet s) : ‖ind s hs‖ ≤ 1 := by
  rw [norm_ind]
  exact Real.rpow_le_one ENNReal.toReal_nonneg (μ_le_one s) (by norm_num)

lemma inner_ind (s : Set ℝ) (hs : MeasurableSet s) (v : L2) :
    ⟪ind s hs, v⟫ = ∫ t in s, v t ∂μ :=
  MeasureTheory.L2.inner_indicatorConstLp_one hs (μ_ne_top s) v

/-- The function with weak derivative `v`: `u(x) = ∫₀ˣ v`. -/
def prim (v : L2) (x : ℝ) : ℝ := ∫ t in Ioc 0 x, v t ∂μ

theorem prim_eq_inner (v : L2) (x : ℝ) : prim v x = ⟪ind (Ioc 0 x) measurableSet_Ioc, v⟫ :=
  (inner_ind _ _ v).symm

theorem prim_zero (v : L2) : prim v 0 = 0 := by simp [prim]

theorem prim_add (v w : L2) (x : ℝ) : prim (v + w) x = prim v x + prim w x := by
  rw [prim_eq_inner, prim_eq_inner, prim_eq_inner, inner_add_right]

theorem prim_smul (c : ℝ) (v : L2) (x : ℝ) : prim (c • v) x = c * prim v x := by
  rw [prim_eq_inner, prim_eq_inner, real_inner_smul_right]

/-- **Poincaré–Sobolev bound** `|u(x)| ≤ ‖u'‖`. -/
theorem prim_bound (v : L2) (x : ℝ) : |prim v x| ≤ ‖v‖ := by
  rw [prim_eq_inner]
  calc |⟪ind (Ioc 0 x) measurableSet_Ioc, v⟫| ≤ ‖ind (Ioc 0 x) measurableSet_Ioc‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_ind_le _ _) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- **Sobolev embedding** `H¹ ⊂ C^{0,1/2}` in one dimension. -/
theorem prim_holder (v : L2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |prim v y - prim v x| ≤ (y - x) ^ (1 / 2 : ℝ) * ‖v‖ := by
  have hint : Integrable (fun t => v t) μ :=
    (Lp.memℒp v).integrable (by norm_num)
  have hsplit : prim v y = prim v x + ∫ t in Ioc x y, v t ∂μ := by
    unfold prim
    rw [← Ioc_union_Ioc_eq_Ioc hx hxy]
    exact integral_union (Ioc_disjoint_Ioc_same) measurableSet_Ioc
      hint.integrableOn hint.integrableOn
  rw [hsplit, add_sub_cancel_left, ← inner_ind _ measurableSet_Ioc]
  calc |⟪ind (Ioc x y) measurableSet_Ioc, v⟫| ≤ ‖ind (Ioc x y) measurableSet_Ioc‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (y - x) ^ (1 / 2 : ℝ) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        rw [norm_ind]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg (μ_Ioc_le hxy) (by norm_num)

/-- The constant function `1` on `(0, 1]`. -/
def one : L2 := ind (Ioc 0 1) measurableSet_Ioc

/-- The model of `H¹₀(0,1)`: derivatives with zero mean. -/
abbrev H : Submodule ℝ L2 := (ℝ ∙ one)ᗮ

example : CompleteSpace H := inferInstance

/-- The Dirichlet condition at `x = 1`. -/
theorem prim_one {v : L2} (hv : v ∈ H) : prim v 1 = 0 := by
  rw [prim_eq_inner]
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 hv

/-- The energy inner product is coercive. -/
theorem coercive : IsCoercive (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ) :=
  ⟨1, one_pos, fun u => by rw [innerSL_apply, real_inner_self_eq_norm_mul_norm, one_mul]⟩

lemma inner_proj (F : L2) (w : H) : ⟪orthogonalProjection H F, w⟫ = ⟪F, (w : L2)⟫ := by
  rw [Submodule.coe_inner, inner_orthogonalProjection_left_eq_right,
    orthogonalProjection_mem_subspace_eq_self]

/-- **Existence and uniqueness of the weak solution** of the Dirichlet problem. -/
theorem dirichlet_weak (F : L2) : ∃! v : H, ∀ w : H, ⟪(v : L2), w⟫ = ⟪F, (w : L2)⟫ := by
  obtain ⟨v, hv, huniq⟩ := LaxMilgram.exists_unique_weak coercive (orthogonalProjection H F)
  refine ⟨v, fun w => ?_, fun v' hv' => huniq v' fun w => ?_⟩
  · have := hv w
    rw [innerSL_apply, inner_proj] at this
    rwa [← Submodule.coe_inner]
  · rw [innerSL_apply, inner_proj, Submodule.coe_inner]; exact hv' w

/-- The orthogonal projection solves the weak problem. -/
theorem proj_solves (F : L2) (w : H) : ⟪(orthogonalProjection H F : L2), w⟫ = ⟪F, (w : L2)⟫ := by
  rw [← Submodule.coe_inner, inner_proj]

theorem solution_eq_proj (F : L2) {v : H} (hv : ∀ w : H, ⟪(v : L2), w⟫ = ⟪F, (w : L2)⟫) :
    v = orthogonalProjection H F :=
  (dirichlet_weak F).unique hv (proj_solves F)

/-- **Stability**: `‖u'‖ ≤ ‖F‖`, hence `|u(x)| ≤ ‖F‖` for every `x`. -/
theorem stability (F : L2) {v : H} (hv : ∀ w : H, ⟪(v : L2), w⟫ = ⟪F, (w : L2)⟫) (x : ℝ) :
    ‖v‖ ≤ ‖F‖ ∧ |prim v x| ≤ ‖F‖ := by
  have h : ‖v‖ ≤ ‖F‖ := by
    rw [solution_eq_proj F hv]
    calc ‖orthogonalProjection H F‖ ≤ ‖orthogonalProjection H‖ * ‖F‖ :=
          (orthogonalProjection H).le_opNorm F
      _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right (orthogonalProjection_norm_le H) (norm_nonneg F)
      _ = ‖F‖ := one_mul _
  exact ⟨h, (prim_bound v x).trans h⟩

end FormalPhys.SobolevH10
