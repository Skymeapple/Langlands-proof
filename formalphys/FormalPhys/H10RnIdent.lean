import FormalPhys.H10Rn

/-!
# `H¹₀(D)` in every dimension as a space of weakly differentiable `L²` functions

`H10Rn.lean` builds `H¹₀(D)`, for any bounded `D ⊆ ℝⁿ⁺¹`, as the completion `Ē` of the
compactly supported `C¹` functions vanishing outside `D` under `⟨u, v⟩ = ∫ ∇u·∇v`. This module
identifies that abstract Hilbert space with functions in `L²(ℝⁿ⁺¹)`:

* `V : Ē →L[ℝ] L²` and `G i : Ē →L[ℝ] L²` (`i ≤ n`): the extensions of `u ↦ u` and
  `u ↦ ∂ᵢu`;
* `norm_grad`: `Σᵢ ‖Gᵢ w‖² = ‖w‖²` (the weak gradient is isometric), and `poincare`:
  `‖V w‖ ≤ (b − a)‖w‖`;
* `ibp`: integration by parts `∫ u ∂ᵢφ = −∫ ∂ᵢu φ` for compactly supported `C¹` functions;
* `weak_deriv`: **`Gᵢ w` is the weak `i`-th derivative of `V w`** on all of `ℝⁿ⁺¹`:
  `∫ (V w) ∂ᵢφ = −∫ (Gᵢ w) φ` for every compactly supported `C¹` `φ`;
* `eq_zero_of_orth`, `weakDeriv_unique`: the fundamental lemma and uniqueness of weak
  derivatives in `L²(ℝⁿ⁺¹)`;
* `orth_outside`: `V w` is orthogonal to every test function vanishing on `D`;
* `V_injective`: **`V : H¹₀(D) → L²(ℝⁿ⁺¹)` is injective**: `H¹₀(D)` is a space of `L²`
  functions with `L²` weak gradients, the gradient determined by the function, its norm the
  `H¹₀` norm.
-/

namespace FormalPhys.H10RnIdent

open MeasureTheory UniformSpace FormalPhys.H10Rn

variable {n : ℕ} {Ω : Dom n}

/-- `L²(ℝⁿ⁺¹)`. -/
noncomputable abbrev L2 (n : ℕ) := Lp ℝ 2 (volume : Measure (X n))

theorem memL2 {F : X n → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Memℒp F 2 (volume : Measure (X n)) :=
  hF.memℒp_of_hasCompactSupport hc

/-- A continuous compactly supported function as an element of `L²`. -/
noncomputable def toL2 {F : X n → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) : L2 n :=
  (memL2 hF hc).toLp F

theorem inner_L2 (a b : L2 n) : (inner a b : ℝ) = ∫ p, a p * b p := by
  rw [L2.inner_def]; congr 1

theorem inner_toL2_left (a : L2 n) {G : X n → ℝ} (hG : Continuous G) (hc : HasCompactSupport G) :
    (inner a (toL2 hG hc) : ℝ) = ∫ p, a p * G p := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [(memL2 hG hc).coeFn_toLp] with p h2
  simp only [toL2, h2]

theorem inner_toL2 {F G : X n → ℝ} (hF : Continuous F) (hcF : HasCompactSupport F)
    (hG : Continuous G) (hcG : HasCompactSupport G) :
    (inner (toL2 hF hcF) (toL2 hG hcG) : ℝ) = ∫ p, F p * G p := by
  rw [inner_toL2_left]
  refine integral_congr_ae ?_
  filter_upwards [(memL2 hF hcF).coeFn_toLp] with p h1
  simp only [toL2, h1]

theorem toL2_congr {F G : X n → ℝ} (hF : Continuous F) (hcF : HasCompactSupport F)
    (hG : Continuous G) (hcG : HasCompactSupport G) (h : F = G) :
    toL2 hF hcF = toL2 hG hcG := by subst h; rfl

theorem norm_toL2_sq {F : X n → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    ‖toL2 hF hc‖ ^ 2 = ∫ p, F p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2]
  congr 1; funext p; ring

theorem cs_pd {u : X n → ℝ} (hc : HasCompactSupport u) (i : Fin (n + 1)) :
    HasCompactSupport (pd i u) :=
  hc.mono' fun _ hp => by_contra fun h => hp (pd_zero i h)

/-! ### The maps on test functions -/

/-- `u ↦ u ∈ L²`. -/
noncomputable def V₀ : E Ω →ₗ[ℝ] L2 n where
  toFun u := toL2 u.smooth.continuous u.cs
  map_add' u v := by
    show toL2 (u + v).smooth.continuous (u + v).cs =
      toL2 u.smooth.continuous u.cs + toL2 v.smooth.continuous v.cs
    exact Memℒp.toLp_add _ _
  map_smul' c u := by
    show toL2 (c • u).smooth.continuous (c • u).cs = c • toL2 u.smooth.continuous u.cs
    exact Memℒp.toLp_const_smul c _

/-- `u ↦ ∂ᵢu ∈ L²`. -/
noncomputable def G₀ (i : Fin (n + 1)) : E Ω →ₗ[ℝ] L2 n where
  toFun u := toL2 (cont_pd u.smooth i) (cs_pd u.cs i)
  map_add' u v := by
    show toL2 (cont_pd (u + v).smooth i) (cs_pd (u + v).cs i) =
      toL2 (cont_pd u.smooth i) (cs_pd u.cs i) + toL2 (cont_pd v.smooth i) (cs_pd v.cs i)
    rw [toL2_congr _ _ ((cont_pd u.smooth i).add (cont_pd v.smooth i))
      ((cs_pd u.cs i).add (cs_pd v.cs i)) (funext fun p => pd_add u.smooth v.smooth i p)]
    exact Memℒp.toLp_add _ _
  map_smul' c u := by
    show toL2 (cont_pd (c • u).smooth i) (cs_pd (c • u).cs i) =
      c • toL2 (cont_pd u.smooth i) (cs_pd u.cs i)
    rw [toL2_congr _ _ (continuous_const.mul (cont_pd u.smooth i))
      ((cs_pd u.cs i).mul_left) (funext fun p => pd_smul u.smooth c i p)]
    exact Memℒp.toLp_const_smul c _

theorem V₀_apply (u : E Ω) : V₀ u = toL2 u.smooth.continuous u.cs := rfl
theorem G₀_apply (i : Fin (n + 1)) (u : E Ω) :
    G₀ i u = toL2 (cont_pd u.smooth i) (cs_pd u.cs i) := rfl

theorem norm_grad₀ (u : E Ω) : ∑ i, ‖G₀ i u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [G₀_apply, norm_toL2_sq]
  rw [norm_sq_eq, energy, ← integral_finset_sum]
  · congr 1; funext p; simp only [grad]; exact Finset.sum_congr rfl fun i _ => sq _
  · intro i _
    exact integrable_of ((cont_pd u.smooth i).pow 2) u.cs fun p hp => by
      rw [pd_zero i hp]; ring

theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  abs_le_of_sq_le_sq' h hb |>.2

theorem norm_V₀ (u : E Ω) : ‖V₀ u‖ ≤ (Ω.b - Ω.a) * ‖u‖ := by
  refine le_of_sq (mul_nonneg (by linarith [Ω.hab]) (norm_nonneg _)) ?_
  rw [V₀_apply, norm_toL2_sq, mul_pow, norm_sq_eq]; exact poincare_E u

theorem norm_G₀ (i : Fin (n + 1)) (u : E Ω) : ‖G₀ i u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  refine le_of_sq (norm_nonneg _) ?_
  rw [← norm_grad₀]
  exact Finset.single_le_sum (f := fun j => ‖G₀ j u‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

/-! ### Extension to `H¹₀(D)` -/

theorem dense_coe : DenseRange (Completion.toComplL : E Ω →L[ℝ] Completion (E Ω)) := by
  rw [Completion.coe_toComplL]; exact Completion.denseRange_coe

theorem inducing_coe : UniformInducing (Completion.toComplL : E Ω →L[ℝ] Completion (E Ω)) := by
  rw [Completion.coe_toComplL]; exact Completion.uniformInducing_coe (E Ω)

noncomputable def ext (φ : E Ω →ₗ[ℝ] L2 n) (C : ℝ) (h : ∀ u, ‖φ u‖ ≤ C * ‖u‖) :
    Completion (E Ω) →L[ℝ] L2 n :=
  (φ.mkContinuous C h).extend Completion.toComplL dense_coe inducing_coe

theorem ext_coe (φ : E Ω →ₗ[ℝ] L2 n) (C : ℝ) (h : ∀ u, ‖φ u‖ ≤ C * ‖u‖) (u : E Ω) :
    ext φ C h (u : Completion (E Ω)) = φ u := by
  have := ContinuousLinearMap.extend_eq (φ.mkContinuous C h) Completion.toComplL dense_coe
    inducing_coe u
  rw [Completion.coe_toComplL] at this
  exact this

variable (Ω) in
/-- The embedding `H¹₀(D) → L²(ℝⁿ⁺¹)`. -/
noncomputable def V : Completion (E Ω) →L[ℝ] L2 n := ext V₀ _ norm_V₀

variable (Ω) in
/-- The weak partial derivative `∂ᵢ : H¹₀(D) → L²(ℝⁿ⁺¹)`. -/
noncomputable def G (i : Fin (n + 1)) : Completion (E Ω) →L[ℝ] L2 n := ext (G₀ i) _ (norm_G₀ i)

theorem V_coe (u : E Ω) : V Ω (u : Completion (E Ω)) = toL2 u.smooth.continuous u.cs :=
  ext_coe _ _ _ u
theorem G_coe (i : Fin (n + 1)) (u : E Ω) :
    G Ω i (u : Completion (E Ω)) = toL2 (cont_pd u.smooth i) (cs_pd u.cs i) := ext_coe _ _ _ u

/-- **The weak gradient is isometric:** `Σᵢ ‖∂ᵢw‖² = ‖w‖²_{H¹₀}`. -/
theorem norm_grad (w : Completion (E Ω)) : ∑ i, ‖G Ω i w‖ ^ 2 = ‖w‖ ^ 2 := by
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_eq (continuous_finset_sum _ fun i _ => ((G Ω i).continuous.norm).pow 2)
      (continuous_norm.pow 2)
  · intro u
    rw [Completion.norm_coe]
    simp only [G_coe]
    exact norm_grad₀ u

/-- **Poincaré on `H¹₀(D)`:** `‖w‖_{L²} ≤ (b − a)‖w‖_{H¹₀}`. -/
theorem poincare (w : Completion (E Ω)) : ‖V Ω w‖ ≤ (Ω.b - Ω.a) * ‖w‖ := by
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_le (V Ω).continuous.norm (continuous_const.mul continuous_norm)
  · intro u; rw [Completion.norm_coe, V_coe]; exact norm_V₀ u

/-! ### Integration by parts and weak derivatives -/

/-- **Integration by parts** in `ℝⁿ⁺¹` for compactly supported `C¹` functions. -/
theorem ibp {u φ : X n → ℝ} (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u)
    (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    ∫ p, u p * pd i φ p = -∫ p, pd i u p * φ p := by
  have hz : ∀ p, p ∉ tsupport u → ∀ c : ℝ, u p * c = 0 := fun p hp c => by
    rw [image_eq_zero_of_nmem_tsupport hp, zero_mul]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_of ((cont_pd hu i).mul hφ.continuous) hcu fun p hp => by
      show pd i u p * φ p = 0; rw [pd_zero i hp, zero_mul])
    (integrable_of (hu.continuous.mul (cont_pd hφ i)) hcu fun p hp => hz p hp _)
    (integrable_of (hu.continuous.mul hφ.continuous) hcu fun p hp => hz p hp _)
    (hu.differentiable le_rfl) (hφ.differentiable le_rfl)

/-- **`Gᵢ w` is the weak `i`-th derivative of `V w`:** `∫ (V w) ∂ᵢφ = −∫ (Gᵢ w) φ`. -/
theorem weak_deriv (w : Completion (E Ω)) (i : Fin (n + 1)) {φ : X n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∫ p, V Ω w p * pd i φ p = -∫ p, G Ω i w p * φ p := by
  rw [← inner_toL2_left _ (cont_pd hφ i) (cs_pd hc i), ← inner_toL2_left _ hφ.continuous hc]
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_eq ((V Ω).continuous.inner continuous_const)
      (((G Ω i).continuous.inner continuous_const).neg)
  · intro u
    rw [V_coe, G_coe, inner_toL2, inner_toL2]; exact ibp u.smooth u.cs hφ i

/-- `V w` is orthogonal to every continuous compactly supported function vanishing on `D`. -/
theorem orth_outside (w : Completion (E Ω)) {φ : X n → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (h0 : ∀ p ∈ Ω.D, φ p = 0) : ∫ p, V Ω w p * φ p = 0 := by
  rw [← inner_toL2_left _ hφ hc]
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_eq ((V Ω).continuous.inner continuous_const) continuous_const
  · intro u
    rw [V_coe, inner_toL2]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)).trans (integral_zero _ _)
    show u.f p * φ p = 0
    by_cases hp : p ∈ Ω.D
    · rw [h0 p hp, mul_zero]
    · rw [u.vanish p hp, zero_mul]

/-! ### The fundamental lemma and injectivity -/

/-- **Fundamental lemma:** an `L²(ℝⁿ⁺¹)` function orthogonal to every smooth compactly
supported function is zero. -/
theorem eq_zero_of_orth (a : L2 n)
    (h : ∀ φ : X n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ p, a p * φ p = 0) : a = 0 := by
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    ((Lp.memℒp a).locallyIntegrable one_le_two) fun g hg hs => by
      refine Eq.trans ?_ (h g (hg.of_le le_top) hs)
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show g p • a p = a p * g p
      rw [smul_eq_mul, mul_comm]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact hz

/-- **Uniqueness of weak derivatives** in `L²(ℝⁿ⁺¹)`. -/
theorem weakDeriv_unique (a b : L2 n)
    (h : ∀ φ : X n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ p, a p * φ p = ∫ p, b p * φ p) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_orth _ fun φ hφ hc => ?_
  rw [← inner_toL2_left _ hφ.continuous hc, inner_sub_left, inner_toL2_left, inner_toL2_left,
    h φ hφ hc, sub_self]

/-- **`H¹₀(D) → L²(ℝⁿ⁺¹)` is injective.** -/
theorem V_injective : Function.Injective (V Ω) := by
  intro w₁ w₂ hw
  rw [← sub_eq_zero]
  set w := w₁ - w₂
  have hV : V Ω w = 0 := by simp [w, hw]
  have hG : ∀ i, G Ω i w = 0 := fun i => eq_zero_of_orth _ fun φ hφ hc => by
    have := weak_deriv w i hφ hc; rw [hV] at this
    have h0 : ∫ p, ((0 : L2 n) : X n → ℝ) p * pd i φ p = 0 := by
      rw [← inner_toL2_left _ (cont_pd hφ i) (cs_pd hc i), inner_zero_left]
    linarith [this.symm.trans h0]
  have := norm_grad w
  simp only [hG, norm_zero] at this
  have h2 : ‖w‖ ^ 2 = 0 := by rw [← this]; simp
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

end FormalPhys.H10RnIdent
