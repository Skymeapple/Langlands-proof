import Mathlib

/-!
# Strong continuity extends from a dense set (the `ε/3` argument)

The last step in making the Poincaré action a *strongly continuous* unitary group: strong
continuity proved on a dense class of states (continuous compactly supported wave functions,
`LorentzContinuity.lean`; all states for translations, `StrongContinuity.lean`) extends to the
whole Hilbert space because each operator is an isometry (`InducedUnitary.lean`).

For any family of isometries `U s` of a metric space `W` (along any filter, e.g. `s → s₀`):

* `tendsto_of_dense`: if `U s φ → φ` for all `φ` in a dense set, then `U s ψ → ψ` for all `ψ`;
* `tendsto_of_dense_at`: the same for limits `U s ψ → U s₀ ψ`;
* `continuous_of_dense`: for a one-parameter family of isometries on a normed group with
  `U (s + t) = U s ∘ U t`, `U 0 = id`, continuity at `0` on a dense set gives continuity of
  `s ↦ U s ψ` everywhere, for every `ψ`.
-/

open Filter Topology Metric

namespace FormalPhys.DenseContinuity

variable {W : Type*} [PseudoMetricSpace W] {ι : Type*} {l : Filter ι}

/-- **The `ε/3` argument.** -/
theorem tendsto_of_dense {U : ι → W → W} (hU : ∀ s, Isometry (U s)) {D : Set W}
    (hD : Dense D) (hconv : ∀ φ ∈ D, Tendsto (fun s => U s φ) l (𝓝 φ)) (ψ : W) :
    Tendsto (fun s => U s ψ) l (𝓝 ψ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨φ, hφD, hφ⟩ := hD.exists_dist_lt ψ (by linarith : 0 < ε / 3)
  have h := Metric.tendsto_nhds.1 (hconv φ hφD) (ε / 3) (by linarith)
  filter_upwards [h] with s hs
  have h1 : dist (U s ψ) (U s φ) = dist ψ φ := (hU s).dist_eq ψ φ
  calc dist (U s ψ) ψ ≤ dist (U s ψ) (U s φ) + dist (U s φ) φ + dist φ ψ := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [h1]; rw [dist_comm φ ψ]; gcongr
    _ = ε := by ring

/-- Version with a moving limit `U s ψ → V ψ`, `V` an isometry. -/
theorem tendsto_of_dense_at {U : ι → W → W} (hU : ∀ s, Isometry (U s)) {V : W → W}
    (hV : Isometry V) {D : Set W} (hD : Dense D)
    (hconv : ∀ φ ∈ D, Tendsto (fun s => U s φ) l (𝓝 (V φ))) (ψ : W) :
    Tendsto (fun s => U s ψ) l (𝓝 (V ψ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨φ, hφD, hφ⟩ := hD.exists_dist_lt ψ (by linarith : 0 < ε / 3)
  have h := Metric.tendsto_nhds.1 (hconv φ hφD) (ε / 3) (by linarith)
  filter_upwards [h] with s hs
  have h1 : dist (U s ψ) (U s φ) = dist ψ φ := (hU s).dist_eq ψ φ
  have h2 : dist (V φ) (V ψ) = dist φ ψ := hV.dist_eq φ ψ
  calc dist (U s ψ) (V ψ) ≤ dist (U s ψ) (U s φ) + dist (U s φ) (V φ) + dist (V φ) (V ψ) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [h1, h2, dist_comm φ ψ]; gcongr
    _ = ε := by ring

/-- **Strong continuity of a one-parameter isometry group** from continuity at `0` on a dense
set. -/
theorem continuous_of_dense {U : ℝ → W → W} (hU : ∀ s, Isometry (U s))
    (hadd : ∀ s t ψ, U (s + t) ψ = U s (U t ψ)) {D : Set W} (hD : Dense D)
    (h0 : ∀ φ ∈ D, Tendsto (fun s => U s φ) (𝓝 0) (𝓝 φ)) (ψ : W) :
    Continuous (fun s => U s ψ) := by
  have hall : ∀ χ, Tendsto (fun s => U s χ) (𝓝 0) (𝓝 χ) := tendsto_of_dense hU hD h0
  rw [continuous_iff_continuousAt]
  intro s₀
  -- `U (s₀ + h) ψ = U s₀ (U h ψ) → U s₀ ψ`
  have hshift : Tendsto (fun h => U (s₀ + h) ψ) (𝓝 0) (𝓝 (U s₀ ψ)) := by
    simp_rw [hadd]
    exact ((hU s₀).continuous.tendsto ψ).comp (hall ψ)
  have hmap : Tendsto (fun s => s - s₀) (𝓝 s₀) (𝓝 0) := by
    have := (continuous_id.sub continuous_const).tendsto s₀ (f := fun s : ℝ => s - s₀)
    rwa [sub_self] at this
  have := hshift.comp hmap
  refine this.congr fun s => ?_
  simp

end FormalPhys.DenseContinuity
