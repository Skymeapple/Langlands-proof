import FormalPhys.StrongContinuity

/-!
# Strong continuity of the Lorentz part on compactly supported states

A continuous one-parameter family of (Lorentz) transformations `T_s` of momentum space acts on
wave functions by `ψ ↦ ψ ∘ T_s`. This module proves **strong continuity at `s = 0`** for every
continuous wave function with compact support, the dense class on which (with unitarity,
`InducedUnitary.lean`) strong continuity on all of `L²` follows by an `ε/3` argument:

* `pointwise_tendsto`: `ψ(T_s p) → ψ(p)` for every `p`;
* `strong_continuity`: **`∫ ‖ψ ∘ T_s − ψ‖² dμ → 0` as `s → 0`**, provided the supports of
  `ψ ∘ T_s` for `|s| ≤ 1` lie in a fixed set of finite measure (dominated convergence).
-/

open MeasureTheory Filter Topology Set

namespace FormalPhys.LorentzContinuity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}
  {V : Type*} [NormedAddCommGroup V]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem pointwise_tendsto {T : ℝ → X → X} (hT : Continuous (fun q : ℝ × X => T q.1 q.2))
    (hT0 : ∀ p, T 0 p = p) {ψ : X → V} (hψ : Continuous ψ) (p : X) :
    Tendsto (fun s => ψ (T s p)) (𝓝 0) (𝓝 (ψ p)) := by
  have h : Continuous (fun s : ℝ => ψ (T s p)) :=
    hψ.comp (hT.comp (continuous_id.prod_mk continuous_const))
  simpa [hT0] using h.tendsto 0

/-- **Strong continuity** on continuous compactly supported states. -/
theorem strong_continuity {T : ℝ → X → X} (hT : Continuous (fun q : ℝ × X => T q.1 q.2))
    (hT0 : ∀ p, T 0 p = p) {ψ : X → V} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {K : Set X} (hKm : MeasurableSet K) (hμK : μ K ≠ ⊤)
    (hK : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ p, p ∉ K → ψ (T s p) = 0 ∧ ψ p = 0) :
    Tendsto (fun s => ∫ p, ‖ψ (T s p) - ψ p‖ ^ 2 ∂μ) (𝓝 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hc
  have hlim : ∫ _, (0 : ℝ) ∂μ = 0 := integral_zero _ _
  suffices h : Tendsto (fun s => ∫ p, ‖ψ (T s p) - ψ p‖ ^ 2 ∂μ) (𝓝 0) (𝓝 (∫ _, (0 : ℝ) ∂μ)) by
    rwa [hlim] at h
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ => (2 * M) ^ 2) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun s => ?_
    have h : Continuous (fun p => ‖ψ (T s p) - ψ p‖ ^ 2) :=
      ((hψ.comp (hT.comp (continuous_const.prod_mk continuous_id))).sub hψ).norm.pow 2
    exact h.aestronglyMeasurable
  · have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hI] with s hs
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity)]
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp]
      have h1 : ‖ψ (T s p) - ψ p‖ ≤ 2 * M := by
        calc ‖ψ (T s p) - ψ p‖ ≤ ‖ψ (T s p)‖ + ‖ψ p‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      exact pow_le_pow_left (norm_nonneg _) h1 2
    · rw [indicator_of_not_mem hp]
      obtain ⟨h1, h2⟩ := hK s hs p hp
      simp [h1, h2]
  · rw [integrable_indicator_iff hKm]
    exact integrableOn_const.2 (Or.inr hμK.lt_top)
  · refine Eventually.of_forall fun p => ?_
    have := ((pointwise_tendsto hT hT0 hψ p).sub (tendsto_const_nhds (x := ψ p))).norm.pow 2
    simpa using this

end FormalPhys.LorentzContinuity
