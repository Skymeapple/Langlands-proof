import FormalPhys.StoneConverse

/-!
# Norm-continuous one-parameter groups are differentiable (bounded Stone)

`StoneConverse.lean` shows that a unitary group differentiable at `0` is `exp(−itH)` with `H`
bounded and self-adjoint. Here the differentiability hypothesis is removed: in any complete
normed algebra, a **norm-continuous** one-parameter group `V(s + t) = V(s)V(t)`, `V(0) = 1`,
is automatically differentiable.

Proof by averaging. Let `F(t) = ∫₀ᵗ V`. Then
* `shift`: `V(t) F(ε) = F(t + ε) − F(t)`;
* `exists_unit`: for some `ε ≠ 0`, `G = ε⁻¹ F(ε)` is invertible (it is close to `V(0) = 1`);
* `formula`: hence `V(t) = ε⁻¹ (F(t + ε) − F(t)) G⁻¹`, and the right side is differentiable
  by the fundamental theorem of calculus;
* `differentiable_at_zero`: `V` is differentiable at `0`;
* `stone_continuous`: every norm-continuous unitary group is `exp(−itH)` with `H` bounded
  and self-adjoint.
-/

open NormedSpace intervalIntegral Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace FormalPhys.StoneContinuous

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

variable {V : ℝ → 𝔸} (hadd : ∀ s t, V (s + t) = V s * V t) (hV0 : V 0 = 1)
  (hcont : Continuous V)

/-- The running average integral `F(t) = ∫₀ᵗ V`. -/
def F (V : ℝ → 𝔸) (t : ℝ) : 𝔸 := ∫ s in (0 : ℝ)..t, V s

include hcont in
lemma hasDerivAt_F (t : ℝ) : HasDerivAt (F V) (V t) t :=
  (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt

include hadd hcont in
/-- `V(t) F(ε) = F(t + ε) − F(t)`. -/
theorem shift (t ε : ℝ) : V t * F V ε = F V (t + ε) - F V t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  unfold F
  have h1 : V t * ∫ s in (0 : ℝ)..ε, V s = ∫ s in (0 : ℝ)..ε, V t * V s :=
    ((ContinuousLinearMap.mul ℝ 𝔸 (V t)).intervalIntegral_comp_comm (hint 0 ε)).symm
  rw [h1]
  simp_rw [← hadd]
  rw [intervalIntegral.integral_comp_add_left (fun u => V u) t, add_zero,
    integral_interval_sub_left (hint 0 (t + ε)) (hint 0 t)]

include hV0 hcont in
/-- Some average `ε⁻¹ F(ε)` is invertible. -/
theorem exists_unit : ∃ ε : ℝ, ε ≠ 0 ∧ ‖(1 : 𝔸) - ε⁻¹ • F V ε‖ < 1 := by
  have hd := hasDerivAt_F hcont 0
  rw [hV0, hasDerivAt_iff_tendsto_slope] at hd
  have hlim : Tendsto (fun ε => (1 : 𝔸) - slope (F V) 0 ε) (𝓝[≠] 0) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : 𝔸))).sub hd
    rwa [sub_self] at this
  have hev := hlim.eventually (Metric.ball_mem_nhds (0 : 𝔸) one_pos)
  obtain ⟨ε, hε, hne⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ε, hne, ?_⟩
  have hF0 : F V 0 = 0 := by simp [F]
  simpa [slope, hF0, vsub_eq_sub] using hε

include hadd hV0 hcont in
/-- **Norm-continuous groups are differentiable.** -/
theorem differentiable_at_zero : ∃ B : 𝔸, HasDerivAt V B 0 := by
  obtain ⟨ε, -, hsmall⟩ := exists_unit hV0 hcont
  set u : 𝔸ˣ := Units.oneSub _ hsmall
  have hu : (u : 𝔸) = ε⁻¹ • F V ε := by simp [u, Units.val_oneSub]
  have hformula : ∀ t, V t = (ε⁻¹ • (F V (t + ε) - F V t)) * ↑u⁻¹ := by
    intro t
    rw [← shift hadd hcont t ε, ← mul_smul_comm, ← hu, mul_assoc, Units.mul_inv, mul_one]
  have hd : HasDerivAt (fun t => (ε⁻¹ • (F V (t + ε) - F V t)) * ↑u⁻¹)
      ((ε⁻¹ • (V (0 + ε) - V 0)) * ↑u⁻¹) 0 := by
    have h1 : HasDerivAt (fun t => F V (t + ε)) (V (0 + ε)) 0 := by
      exact (hasDerivAt_F hcont (0 + ε)).comp_add_const 0 ε
    exact ((h1.sub (hasDerivAt_F hcont 0)).const_smul ε⁻¹).mul_const _
  refine ⟨(ε⁻¹ • (V (0 + ε) - V 0)) * ↑u⁻¹, ?_⟩
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hformula)

include hadd hV0 hcont in
/-- **Stone's theorem, norm-continuous case**: a norm-continuous one-parameter group of
unitaries is `exp(−itH)` for a bounded self-adjoint `H`. -/
theorem stone_continuous [StarRing 𝔸] [ContinuousStar 𝔸] [StarModule ℂ 𝔸]
    (hunit : ∀ t, V t ∈ unitary 𝔸) :
    ∃ H : 𝔸, IsSelfAdjoint H ∧ ∀ t, V t = Stone.U H t := by
  obtain ⟨B, hB⟩ := differentiable_at_zero hadd hV0 hcont
  exact ⟨StoneConverse.H B, StoneConverse.generator_selfAdjoint V B hV0 hunit hB,
    StoneConverse.stone_converse V B hadd hV0 hunit hB⟩

end FormalPhys.StoneContinuous
