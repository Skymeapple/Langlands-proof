import Mathlib

/-!
# Compactness of the space of causal curves

In a spacetime `ℝ × E` with a time function whose causal curves are graphs `t ↦ γ(t)` of speed at
most `c` (Minkowski space with `c` the speed of light, or any spacetime whose light cones are
uniformly bounded in the chart), a causal curve on `[0, T]` is a `c`-Lipschitz map into the
spatial slice `E` (finite-dimensional, or any proper space).

* `causal_closed`: uniform limits of causal curves are causal;
* `causal_compact`: **the causal curves on `[0, T]` starting in a compact set `K` form a compact
  set** for uniform convergence (Arzelà–Ascoli: they are equicontinuous and stay in the compact
  `c T`-thickening of `K`);
* `limit_curve`: every sequence of such causal curves has a uniformly convergent subsequence
  whose limit is again a causal curve from `K` (the limit-curve lemma of causality theory).

This is the compactness of causal curves used in the Penrose and Hawking singularity theorems,
in the setting of a global time function with bounded light cones.
-/

noncomputable section

open Set Filter Topology Metric BoundedContinuousFunction

namespace FormalPhys.CausalCompactness

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {T : ℝ}

/-- Causal curves on `[0, T]` of speed `≤ c` starting in `K`. -/
def Causal (c T : ℝ) (K : Set E) : Set (Icc (0 : ℝ) T →ᵇ E) :=
  {γ | (∀ h : (0 : ℝ) ∈ Icc 0 T, γ ⟨0, h⟩ ∈ K) ∧ ∀ s t, dist (γ s) (γ t) ≤ c * dist s t}

theorem causal_closed (c : ℝ) {K : Set E} (hK : IsClosed K) : IsClosed (Causal c T K) := by
  have e : Causal c T K = (⋂ h : (0 : ℝ) ∈ Icc 0 T,
      (fun γ : Icc (0 : ℝ) T →ᵇ E => γ ⟨0, h⟩) ⁻¹' K) ∩
      ⋂ s, ⋂ t, {γ : Icc (0 : ℝ) T →ᵇ E | dist (γ s) (γ t) ≤ c * dist s t} := by
    ext γ; simp only [Causal, mem_inter_iff, mem_iInter, mem_preimage, mem_setOf_eq]
  rw [e]
  exact (isClosed_iInter fun h => hK.preimage continuous_eval_const).inter
    (isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le (continuous_eval_const.dist continuous_eval_const) continuous_const)

theorem causal_mem_thickening {c : ℝ} {K : Set E} (hc : 0 ≤ c) (hT : 0 ≤ T) {γ : Icc (0 : ℝ) T →ᵇ E}
    (hγ : γ ∈ Causal c T K) (x : Icc (0 : ℝ) T) : γ x ∈ cthickening (c * T) K := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine mem_cthickening_of_dist_le _ _ _ _ (hγ.1 h0) ?_
  have := hγ.2 x ⟨0, h0⟩
  refine this.trans ?_
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]
  exact x.2.2

theorem equicontinuous_causal (c : ℝ) (K : Set E) :
    Equicontinuous ((↑) : Causal c T K → Icc (0 : ℝ) T → E) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨ε / (|c| + 1), by positivity, fun x hx γ => ?_⟩
  have h := γ.2.2 x₀ x
  have h1 : c * dist x₀ x ≤ |c| * dist x₀ x := mul_le_mul_of_nonneg_right (le_abs_self c) dist_nonneg
  have h2 : |c| * dist x₀ x < (|c| + 1) * (ε / (|c| + 1)) := by
    rw [dist_comm] at hx
    have : |c| * dist x₀ x ≤ (|c| + 1) * dist x₀ x :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    calc |c| * dist x₀ x ≤ (|c| + 1) * dist x₀ x := this
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at h2
  show dist (γ.1 x₀) (γ.1 x) < ε
  linarith

/-- **Compactness of causal curves.** -/
theorem causal_compact {c : ℝ} (hc : 0 ≤ c) {K : Set E} (hK : IsCompact K) (hT : 0 ≤ T) :
    IsCompact (Causal c T K) := by
  haveI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact arzela_ascoli₂ (cthickening (c * T) K) (hK.cthickening) (Causal c T K)
    (causal_closed c hK.isClosed) (fun γ x hγ => causal_mem_thickening hc hT hγ x)
    (equicontinuous_causal c K)

/-- **Limit-curve lemma**: a sequence of causal curves from `K` has a uniformly convergent
subsequence with a causal limit from `K`. -/
theorem limit_curve {c : ℝ} (hc : 0 ≤ c) {K : Set E} (hK : IsCompact K) (hT : 0 ≤ T)
    {γ : ℕ → Icc (0 : ℝ) T →ᵇ E} (hγ : ∀ n, γ n ∈ Causal c T K) :
    ∃ γlim ∈ Causal c T K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (γ ∘ φ) atTop (𝓝 γlim) :=
  (causal_compact hc hK hT).tendsto_subseq hγ

end FormalPhys.CausalCompactness
