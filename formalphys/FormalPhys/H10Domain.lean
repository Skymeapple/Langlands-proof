import FormalPhys.H10Ident

/-!
# `H¹₀(D)` and the weak Dirichlet problem on any open subset of the square

`H10Ident.lean` identifies `H¹₀((0,1)²)` with a space of weakly differentiable `L²` functions.
This module passes to an **arbitrary open set** `D ⊆ (0,1)²` (any bounded open set of the plane
is of this kind after an affine change of variables):

* `ED D`: test functions (`C¹`, zero outside `D`);
* `H D`: `H¹₀(D)`, the closure of `ED D` in `H¹₀((0,1)²)`, a Hilbert space (`instComplete`);
* `dirichlet`: **for every continuous `f` there is exactly one `u ∈ H¹₀(D)` with
  `∫ ∇u·∇v = ∫ f v` for every test function `v` supported in `D`**: the weak solution of
  `−Δu = f` in `D`, `u = 0` on `∂D`;
* `vanish`: every `w ∈ H¹₀(D)` defines an `L²` function vanishing a.e. outside `D`;
* `eq_zero_on`: the fundamental lemma on `D`, so weak derivatives on `D` are unique;
* `injective`: `H¹₀(D) → L²` is injective, and each element has weak derivatives in `L²`
  (`H10Ident.weak_x`, `H10Ident.weak_y`) with `‖∇w‖ = ‖w‖`.
-/

namespace FormalPhys.H10Domain

open MeasureTheory UniformSpace FormalPhys.H10Square FormalPhys.H10Ident

local notation "L2" => Lp ℝ 2 μ
local notation "Ē" => Completion E

variable (D : Set (ℝ × ℝ))

/-- Test functions supported in `D`. -/
noncomputable def ED : Submodule ℝ E where
  carrier := {u | ∀ p ∉ D, u.f p = 0}
  add_mem' := fun {a b} ha hb p hp => by
    show a.f p + b.f p = 0; rw [ha p hp, hb p hp, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {a} ha p hp => by
    show c * a.f p = 0; rw [ha p hp, mul_zero]

/-- `H¹₀(D)`: the closure of the test functions supported in `D`. -/
noncomputable def H : Submodule ℝ Ē :=
  ((ED D).map (Completion.toComplL : E →L[ℝ] Ē).toLinearMap).topologicalClosure

instance instComplete : CompleteSpace (H D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem coe_mem {v : E} (hv : v ∈ ED D) : (v : Ē) ∈ H D :=
  Submodule.le_topologicalClosure _ ⟨v, hv, by simp⟩

/-- A closed submodule containing the test functions contains `H¹₀(D)`. -/
theorem H_le {t : Submodule ℝ Ē} (ht : IsClosed (t : Set Ē)) (h : ∀ v ∈ ED D, (v : Ē) ∈ t) :
    H D ≤ t := by
  refine Submodule.topologicalClosure_minimal _ ?_ ht
  rintro _ ⟨v, hv, rfl⟩
  simpa using h v hv

/-! ### The weak Dirichlet problem -/

/-- The load `w ↦ ⟨f, V w⟩_{L²}` on `H¹₀((0,1)²)`. -/
noncomputable def load {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Ē →L[ℝ] ℝ :=
  (innerSL ℝ (toL2 hf)).comp V

theorem load_coe {f : ℝ × ℝ → ℝ} (hf : Continuous f) (v : E) :
    load hf (v : Ē) = J (fun p => f p * v.f p) := by
  rw [load, ContinuousLinearMap.comp_apply, innerSL_apply, V_coe, inner_toL2,
    integral_eq_J (hf.mul v.smooth.continuous)]

theorem eq_of_orth {u₁ u₂ : Ē} (h₁ : u₁ ∈ H D) (h₂ : u₂ ∈ H D)
    (h : ∀ v ∈ ED D, (inner u₁ (v : Ē) : ℝ) = inner u₂ (v : Ē)) : u₁ = u₂ := by
  have hle : H D ≤ LinearMap.ker (innerSL ℝ (u₁ - u₂)) := by
    refine H_le D (ContinuousLinearMap.isClosed_ker (innerSL ℝ (u₁ - u₂))) fun v hv => ?_
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply, inner_sub_left,
      h v hv, sub_self]
  have := hle (Submodule.sub_mem _ h₁ h₂)
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply] at this
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this

/-- **The weak Dirichlet problem on `D`.** -/
theorem dirichlet {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∃! u : H D, ∀ v ∈ ED D, (inner (u : Ē) (v : Ē) : ℝ) = J (fun p => f p * v.f p) := by
  set ℓ : H D →L[ℝ] ℝ := (load hf).comp (H D).subtypeL
  refine ⟨(InnerProductSpace.toDual ℝ (H D)).symm ℓ, fun v hv => ?_, fun u hu => ?_⟩
  · have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H D) (x := ⟨v, coe_mem D hv⟩)
      (y := ℓ)
    rw [Submodule.coe_inner] at this
    rw [this]
    simp only [ℓ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact load_coe hf v
  · apply Subtype.ext
    refine eq_of_orth D u.2 (Subtype.mem _) fun v hv => ?_
    rw [hu v hv]
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H D) (x := ⟨v, coe_mem D hv⟩)
      (y := ℓ)
    rw [Submodule.coe_inner] at this
    rw [this]
    simp only [ℓ, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact (load_coe hf v).symm

/-! ### Support and the fundamental lemma on `D` -/

variable {D}

/-- `L²` functions vanishing a.e. on `D`. -/
def offD (D : Set (ℝ × ℝ)) : Set L2 := {g | ∀ᵐ p ∂μ, p ∈ D → g p = 0}

/-- The `L²` functions orthogonal to everything supported off `D`. -/
noncomputable def Zsub (D : Set (ℝ × ℝ)) : Submodule ℝ L2 where
  carrier := {a | ∀ g ∈ offD D, (inner a g : ℝ) = 0}
  add_mem' := fun {a b} ha hb g hg => by
    show (inner (a + b) g : ℝ) = 0; rw [inner_add_left, ha g hg, hb g hg, add_zero]
  zero_mem' := fun g _ => inner_zero_left _
  smul_mem' := fun c {a} ha g hg => by
    show (inner (c • a) g : ℝ) = 0; rw [real_inner_smul_left, ha g hg, mul_zero]

theorem isClosed_Zsub : IsClosed (Zsub D : Set L2) := by
  have : (Zsub D : Set L2) = ⋂ g ∈ offD D, {a | (inner a g : ℝ) = 0} := by
    ext a; simp [Zsub]
  rw [this]
  exact isClosed_biInter fun g _ => isClosed_eq (continuous_id.inner continuous_const)
    continuous_const

theorem vanish_of_mem (hD : MeasurableSet D) {a : L2} (ha : a ∈ Zsub D) :
    ∀ᵐ p ∂μ, p ∉ D → a p = 0 := by
  have hm := (Lp.memℒp a).indicator hD.compl
  set g : L2 := hm.toLp _
  have hg : g ∈ offD D := by
    filter_upwards [hm.coeFn_toLp] with p hp hpD
    rw [hp, Set.indicator_of_not_mem (Set.not_mem_compl_iff.2 hpD)]
  have h0 := ha g hg
  rw [inner_L2] at h0
  have hfun : (fun p => a p * g p) =ᵐ[μ] fun p => Dᶜ.indicator (fun p => a p ^ 2) p := by
    filter_upwards [hm.coeFn_toLp] with p hp
    rw [hp]
    by_cases hpD : p ∈ Dᶜ
    · rw [Set.indicator_of_mem hpD, Set.indicator_of_mem hpD]; ring
    · rw [Set.indicator_of_not_mem hpD, Set.indicator_of_not_mem hpD, mul_zero]
  have hint : Integrable (fun p => a p * g p) μ := by
    have := L2.integrable_inner (𝕜 := ℝ) a g
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    show (inner (a p) (g p) : ℝ) = a p * g p
    first | rfl | (rw [mul_comm]; rfl) | simp [mul_comm]
  rw [integral_congr_ae hfun] at h0
  have hnn : 0 ≤ᵐ[μ] fun p => Dᶜ.indicator (fun p => a p ^ 2) p :=
    Filter.Eventually.of_forall fun p => Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
  have := (integral_eq_zero_iff_of_nonneg_ae hnn (hint.congr hfun)).1 h0
  filter_upwards [this] with p hp hpD
  rw [Pi.zero_apply, Set.indicator_of_mem (show p ∈ Dᶜ from hpD)] at hp
  exact pow_eq_zero_iff two_ne_zero |>.1 hp

theorem V_mem_Zsub {v : E} (hv : v ∈ ED D) : V (v : Ē) ∈ Zsub D := by
  intro g hg
  rw [V_coe, inner_L2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(memL2 v.smooth.continuous).coeFn_toLp, hg] with p h1 h2
  rw [show ((toL2 v.smooth.continuous : L2) : ℝ × ℝ → ℝ) p = v.f p from h1, Pi.zero_apply]
  by_cases hp : p ∈ D
  · rw [h2 hp, mul_zero]
  · rw [hv p hp, zero_mul]

/-- **Elements of `H¹₀(D)` vanish outside `D`.** -/
theorem vanish (hD : MeasurableSet D) {w : Ē} (hw : w ∈ H D) :
    ∀ᵐ p ∂μ, p ∉ D → V w p = 0 := by
  have hle : H D ≤ (Zsub D).comap V.toLinearMap :=
    H_le D (isClosed_Zsub.preimage V.continuous) fun v hv => V_mem_Zsub hv
  exact vanish_of_mem hD (hle hw)

/-- A smooth function compactly supported in `D` is a test function supported in `D`. -/
theorem testOf_mem (hDΩ : D ⊆ Ω) (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (hs : tsupport g ⊆ D) :
    testOf g hg (hs.trans hDΩ) ∈ ED D :=
  fun p hp => image_eq_zero_of_nmem_tsupport fun h => hp (hs h)

/-- **Fundamental lemma on `D`:** an `L²` function orthogonal to every test function supported
in `D` vanishes a.e. on `D`. Hence weak derivatives on `D` are unique. -/
theorem eq_zero_on (hD : IsOpen D) (hDΩ : D ⊆ Ω) (a : L2)
    (h : ∀ φ ∈ ED D, ∫ p, a p * φ.f p ∂μ = 0) : ∀ᵐ p ∂μ, p ∈ D → a p = 0 := by
  have hint : IntegrableOn (a : ℝ × ℝ → ℝ) Ω volume := (Lp.memℒp a).integrable one_le_two
  have hz := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hint.mono_set hDΩ).locallyIntegrableOn fun g hg _ hs => by
      have h0 := h _ (testOf_mem hDΩ g hg hs)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun p hp => by
        rw [image_eq_zero_of_nmem_tsupport fun h' => hp (hDΩ (hs h')), zero_smul]]
      refine Eq.trans ?_ h0
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show g p • a p = a p * g p
      rw [smul_eq_mul, mul_comm]
  exact ae_restrict_of_ae hz

/-- **`H¹₀(D)` is a space of functions:** the map to `L²` is injective on it. -/
theorem injective : Function.Injective fun w : H D => V (w : Ē) :=
  fun _ _ h => Subtype.ext (V_injective h)

end FormalPhys.H10Domain
