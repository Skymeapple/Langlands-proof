import FormalPhys.H10Domain

/-!
# `H¹₀(D)` and the weak Dirichlet problem on every bounded open set of the plane

Let `D ⊆ (−L, L)²` be open (every bounded open set of the plane is of this kind, `bounded_sub`).
The affine map `S(p) = 2L p − (L, L)` carries the unit square onto `(−L, L)²`. In two dimensions
the Dirichlet energy is invariant under dilations, so `u ↦ u ∘ S` is an **isometry** from the
test functions on `D` (with `⟨u, v⟩ = ∫∫ ∇u·∇v` over `(−L, L)²`) onto the test functions on
`S⁻¹(D) ⊆ (0,1)²` (`energy_T`, `T_surj`). Hence `H10Domain` applies to every bounded `D`:

* `JL_eq`: `∫_{(−L,L)²} F = 4L² ∫_{(0,1)²} F ∘ S`;
* `dx_comp`, `dy_comp`: `∂(u ∘ S) = 2L (∂u) ∘ S`;
* `poincare`: `∫∫ u² ≤ 4L² ∫∫ |∇u|²` for test functions on `D`;
* `dirichlet_plane`: **for every continuous `f` there is exactly one `u ∈ H¹₀(D)` with
  `∫∫ ∇u·∇v = ∫∫ f v` for every test function `v` on `D`**, `H¹₀(D)` being the completion of the
  test functions on `D`, realised isometrically as `H10Domain.H (S⁻¹ D)`.
-/

namespace FormalPhys.H10Plane

open UniformSpace FormalPhys.H10Square

variable {L : ℝ}

/-- The affine map from the unit square onto `(−L, L)²`. -/
def S (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (2 * L) • p - (L, L)

/-- Its inverse. -/
noncomputable def Sinv (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (2 * L)⁻¹ • (p + (L, L))

theorem S_apply (L x y : ℝ) : S L (x, y) = (2 * L * x - L, 2 * L * y - L) := by
  simp [S]

theorem S_Sinv (hL : 0 < L) (p : ℝ × ℝ) : S L (Sinv L p) = p := by
  have : (2 * L) ≠ 0 := by positivity
  simp only [S, Sinv, smul_smul, mul_inv_cancel₀ this, one_smul, add_sub_cancel_right]

theorem Sinv_S (hL : 0 < L) (p : ℝ × ℝ) : Sinv L (S L p) = p := by
  have : (2 * L) ≠ 0 := by positivity
  simp only [S, Sinv, sub_add_cancel, smul_smul, inv_mul_cancel₀ this, one_smul]

theorem hasFDerivAt_S (L : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (S L) ((2 * L) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
  ((hasFDerivAt_id p).const_smul (2 * L)).sub_const (L, L)

theorem contDiff_S (L : ℝ) : ContDiff ℝ ⊤ (S L) :=
  (contDiff_id.const_smul (2 * L)).sub contDiff_const

theorem contDiff_Sinv (L : ℝ) : ContDiff ℝ ⊤ (Sinv L) :=
  (contDiff_id.add contDiff_const).const_smul _

/-! ### The box integral -/

/-- `JL F = ∫_{−L}^{L} ∫_{−L}^{L} F(x, y) dx dy`. -/
noncomputable def JL (L : ℝ) (F : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in (-L)..L, ∫ x in (-L)..L, F (x, y)

theorem interval_sub (hL : 0 < L) (g : ℝ → ℝ) :
    ∫ x in (-L)..L, g x = 2 * L * ∫ s in (0 : ℝ)..1, g (2 * L * s - L) := by
  rw [intervalIntegral.integral_comp_mul_sub (fun x => g x) (by positivity : (2 * L) ≠ 0) L]
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * L) ≠ 0), one_mul]
  congr 1 <;> ring

/-- **Change of variables:** `JL F = 4L² J (F ∘ S)`. -/
theorem JL_eq (hL : 0 < L) (F : ℝ × ℝ → ℝ) : JL L F = 4 * L ^ 2 * J (fun p => F (S L p)) := by
  unfold JL J
  rw [interval_sub hL]
  simp_rw [interval_sub hL (fun x => F (x, _))]
  rw [intervalIntegral.integral_const_mul]
  simp only [S_apply]
  ring

/-! ### Test functions on `D` and the isometry -/

/-- Test functions on `D`: `C¹` on the plane, zero outside `D`. -/
def TD (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ → ℝ) := {u | ContDiff ℝ 1 u ∧ ∀ p ∉ D, u p = 0}

variable {D : Set (ℝ × ℝ)}

theorem preimage_sub (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) :
    S L ⁻¹' D ⊆ Ω := by
  intro ⟨x, y⟩ hp
  have h := hD hp
  rw [S_apply] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  dsimp only at h1 h2 h3 h4
  have h2L : 0 < 2 * L := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only
  · by_contra hc; push_neg at hc; nlinarith
  · by_contra hc; push_neg at hc; nlinarith
  · by_contra hc; push_neg at hc; nlinarith
  · by_contra hc; push_neg at hc; nlinarith

/-- The pull-back of a test function on `D` to the unit square. -/
def T (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) {u : ℝ × ℝ → ℝ}
    (hu : u ∈ TD D) : E :=
  ⟨fun p => u (S L p), hu.1.comp ((contDiff_S L).of_le le_top), fun p hp =>
    hu.2 _ fun h => hp (preimage_sub hL hD h)⟩

theorem T_f (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) {u : ℝ × ℝ → ℝ}
    (hu : u ∈ TD D) : (T hL hD hu).f = fun p => u (S L p) := rfl

theorem T_mem (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) {u : ℝ × ℝ → ℝ}
    (hu : u ∈ TD D) : T hL hD hu ∈ H10Domain.ED (S L ⁻¹' D) :=
  fun p hp => hu.2 _ hp

theorem dx_comp {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ) :
    dx (fun p => u (S L p)) p = 2 * L * dx u (S L p) := by
  have h := ((hu.differentiable le_rfl) (S L p)).hasFDerivAt.comp p (hasFDerivAt_S L p)
  unfold dx
  rw [show (fun p => u (S L p)) = u ∘ S L from rfl, h.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq]
  rw [map_smul, smul_eq_mul]

theorem dy_comp {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ) :
    dy (fun p => u (S L p)) p = 2 * L * dy u (S L p) := by
  have h := ((hu.differentiable le_rfl) (S L p)).hasFDerivAt.comp p (hasFDerivAt_S L p)
  unfold dy
  rw [show (fun p => u (S L p)) = u ∘ S L from rfl, h.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq]
  rw [map_smul, smul_eq_mul]

/-- **The pull-back is an isometry** for the Dirichlet energy (conformal invariance in 2-D). -/
theorem energy_T (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) {u v : ℝ × ℝ → ℝ}
    (hu : u ∈ TD D) (hv : v ∈ TD D) :
    (inner (T hL hD hu) (T hL hD hv) : ℝ) = JL L (fun p => dx u p * dx v p + dy u p * dy v p) := by
  rw [inner_def, T_f, T_f, energy, JL_eq hL, ← J_smul]
  congr 1; funext p
  rw [dx_comp hu.1, dx_comp hv.1, dy_comp hu.1, dy_comp hv.1]; ring

/-- Every test function on `S⁻¹(D)` is a pull-back. -/
theorem T_surj (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) {w : E}
    (hw : w ∈ H10Domain.ED (S L ⁻¹' D)) :
    ∃ u, ∃ hu : u ∈ TD D, T hL hD hu = w := by
  refine ⟨fun p => w.f (Sinv L p), ⟨w.smooth.comp ((contDiff_Sinv L).of_le le_top), fun p hp =>
    hw _ fun h => hp (by simpa [Set.mem_preimage, S_Sinv hL] using h)⟩, ?_⟩
  apply Subtype.ext; funext p
  show w.f (Sinv L (S L p)) = w.f p
  rw [Sinv_S hL]

/-- **Poincaré on `D`:** `∫∫ u² ≤ 4L² ∫∫ |∇u|²`. -/
theorem poincare (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L) {u : ℝ × ℝ → ℝ}
    (hu : u ∈ TD D) :
    JL L (fun p => u p ^ 2) ≤ 4 * L ^ 2 * JL L (fun p => dx u p ^ 2 + dy u p ^ 2) := by
  have h1 := poincare_E (T hL hD hu)
  have h2 := energy_T hL hD hu hu
  rw [inner_def] at h2
  rw [h2, T_f] at h1
  rw [JL_eq hL]
  have h3 : JL L (fun p => dx u p * dx u p + dy u p * dy u p)
      = JL L (fun p => dx u p ^ 2 + dy u p ^ 2) := by congr 1; funext p; ring
  rw [h3] at h1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### The weak Dirichlet problem on `D` -/

/-- **The weak Dirichlet problem on every bounded open plane domain.** -/
theorem dirichlet_plane (hL : 0 < L) (hD : D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∃! u : H10Domain.H (S L ⁻¹' D), ∀ v (hv : v ∈ TD D),
      (inner (u : Completion E) (T hL hD hv : Completion E) : ℝ) = JL L (fun p => f p * v p) := by
  have hf' : Continuous fun p => 4 * L ^ 2 * f (S L p) :=
    continuous_const.mul (hf.comp (contDiff_S L).continuous)
  have key : ∀ v (hv : v ∈ TD D), J (fun p => 4 * L ^ 2 * f (S L p) * (T hL hD hv).f p)
      = JL L (fun p => f p * v p) := by
    intro v hv
    rw [JL_eq hL, ← J_smul, T_f]
    congr 1; funext p; ring
  obtain ⟨u, hu, huniq⟩ := H10Domain.dirichlet (S L ⁻¹' D) hf'
  refine ⟨u, fun v hv => by rw [hu _ (T_mem hL hD hv), key v hv], fun u' hu' => huniq u' ?_⟩
  intro w hw
  obtain ⟨v, hv, rfl⟩ := T_surj hL hD hw
  rw [hu' v hv, key v hv]

/-- Every bounded set of the plane lies in some box `(−L, L)²`. -/
theorem bounded_sub (hB : Bornology.IsBounded D) :
    ∃ L > 0, D ⊆ Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max r 0 + 1, by positivity, fun p hp => ?_⟩
  have h := hr hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [Real.norm_eq_abs, abs_le] at h1 h2
  have : r ≤ max r 0 := le_max_left _ _
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

end FormalPhys.H10Plane
