import FormalPhys.InducedUnitary

/-!
# Strong continuity of the translation subgroup

In momentum space a spacetime translation by `a` acts on a one-particle wave function by the
phase `(U(a)ψ)(p) = e^{i a θ(p)} ψ(p)` (with `θ(p) = p·n` for translations along `n`, or the
energy for time translations). This module proves Stone-type **strong continuity** of this
unitary one-parameter group on `L²`, for every spin space and measure:

* `phase_norm`: the phases have modulus one, so each `U(a)` is unitary (`InducedUnitary`);
* `group_law`: `U(a + b) = U(a) U(b)`, `U(0) = 1`;
* `strong_continuity`: **`∫ ‖U(a)ψ − ψ‖² dμ → 0` as `a → 0`** for every `ψ` with
  `∫ ‖ψ‖² < ∞` (dominated convergence with the bound `4‖ψ‖²`);
* `strong_continuity_at`: hence `a ↦ U(a)ψ` is continuous in `L²` at every `a₀`.
-/

open MeasureTheory Filter Topology Complex

namespace FormalPhys.StrongContinuity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The translation phase. -/
noncomputable def phase (θ : X → ℝ) (a : ℝ) (p : X) : ℂ := exp (↑(a * θ p) * I)

/-- The translation operator. -/
noncomputable def U (θ : X → ℝ) (a : ℝ) (ψ : X → V) (p : X) : V := phase θ a p • ψ p

omit [MeasurableSpace X] in
theorem phase_norm (θ : X → ℝ) (a : ℝ) (p : X) : ‖phase θ a p‖ = 1 := by
  rw [phase, Complex.norm_eq_abs, abs_exp_ofReal_mul_I]

omit [MeasurableSpace X] in
theorem group_law (θ : X → ℝ) (a b : ℝ) (ψ : X → V) :
    U θ (a + b) ψ = U θ a (U θ b ψ) ∧ U θ 0 ψ = ψ := by
  refine ⟨funext fun p => ?_, funext fun p => by simp [U, phase]⟩
  simp only [U, phase, smul_smul, ← exp_add]
  congr 2; push_cast; ring

omit [MeasurableSpace X] in
theorem pointwise (θ : X → ℝ) (a : ℝ) (ψ : X → V) (p : X) :
    ‖U θ a ψ p - ψ p‖ ^ 2 = ‖phase θ a p - 1‖ ^ 2 * ‖ψ p‖ ^ 2 := by
  rw [U, show phase θ a p • ψ p - ψ p = (phase θ a p - 1) • ψ p by rw [sub_smul, one_smul],
    norm_smul, mul_pow]

omit [MeasurableSpace X] in
theorem pointwise_le (θ : X → ℝ) (a : ℝ) (ψ : X → V) (p : X) :
    ‖U θ a ψ p - ψ p‖ ^ 2 ≤ 4 * ‖ψ p‖ ^ 2 := by
  rw [pointwise]
  have h : ‖phase θ a p - 1‖ ≤ 2 := by
    calc ‖phase θ a p - 1‖ ≤ ‖phase θ a p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [phase_norm, norm_one]; norm_num
  have h0 : 0 ≤ ‖phase θ a p - 1‖ := norm_nonneg _
  have : ‖phase θ a p - 1‖ ^ 2 ≤ 4 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Strong continuity at the identity.** -/
theorem strong_continuity {θ : X → ℝ} (hθ : Measurable θ) {ψ : X → V}
    (hψm : AEStronglyMeasurable ψ μ) (hψ : Integrable (fun p => ‖ψ p‖ ^ 2) μ) :
    Tendsto (fun a : ℝ => ∫ p, ‖U θ a ψ p - ψ p‖ ^ 2 ∂μ) (𝓝 0) (𝓝 0) := by
  have hlim : ∫ _, (0 : ℝ) ∂μ = 0 := integral_zero _ _
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => 4 * ‖ψ p‖ ^ 2) ?_ ?_
    (hψ.const_mul 4) ?_
  · refine Eventually.of_forall fun a => ?_
    have hph : AEStronglyMeasurable (phase θ a) μ := by
      unfold phase
      exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (measurable_const.mul hθ)).mul_const I)).aestronglyMeasurable
    exact ((hph.smul hψm).sub hψm).norm.pow 2
  · exact Eventually.of_forall fun a => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity)]; exact pointwise_le θ a ψ p
  · refine Eventually.of_forall fun p => ?_
    simp_rw [pointwise]
    have hc : Continuous (fun a : ℝ => ‖phase θ a p - 1‖ ^ 2 * ‖ψ p‖ ^ 2) := by
      unfold phase; fun_prop
    have := hc.tendsto 0
    simpa [phase] using this

/-- **Strong continuity everywhere**: `‖U(a)ψ − U(a₀)ψ‖ → 0` as `a → a₀`. -/
theorem strong_continuity_at {θ : X → ℝ} (hθ : Measurable θ) {ψ : X → V}
    (hψm : AEStronglyMeasurable ψ μ) (hψ : Integrable (fun p => ‖ψ p‖ ^ 2) μ) (a₀ : ℝ) :
    Tendsto (fun a : ℝ => ∫ p, ‖U θ a ψ p - U θ a₀ ψ p‖ ^ 2 ∂μ) (𝓝 a₀) (𝓝 0) := by
  have key : ∀ a p, ‖U θ a ψ p - U θ a₀ ψ p‖ ^ 2 = ‖U θ (a - a₀) ψ p - ψ p‖ ^ 2 := by
    intro a p
    have h : U θ a ψ p = phase θ a₀ p • U θ (a - a₀) ψ p := by
      simp only [U, phase, smul_smul, ← exp_add]; congr 2; push_cast; ring
    rw [h, show U θ a₀ ψ p = phase θ a₀ p • ψ p from rfl, ← smul_sub, norm_smul, phase_norm,
      one_mul]
  simp_rw [key]
  have h0 := strong_continuity (μ := μ) hθ hψm hψ
  have ht : Tendsto (fun a : ℝ => a - a₀) (𝓝 a₀) (𝓝 0) := by
    have := (continuous_id.sub continuous_const).tendsto a₀ (f := fun a : ℝ => a - a₀)
    rwa [sub_self] at this
  exact h0.comp ht

end FormalPhys.StrongContinuity
