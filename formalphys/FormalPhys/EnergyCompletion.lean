import Mathlib

/-!
# Weak solutions in the energy completion (the `H¹₀` step in any dimension)

`H¹₀(Ω)` is the completion of smooth compactly supported functions in the energy inner product
`⟨u, v⟩ = ∫ ∇u·∇v`; the Poincaré inequality (`PoincareSquare.lean`) makes that inner product
definite and bounds the load `v ↦ ∫ f v` in the energy norm. This module proves the
functional-analytic half, for **any** real pre-Hilbert space `E` of test functions (any domain,
any dimension):

* `load`: a bounded load on `E` extends uniquely to the completion `Ē` (`load_coe`);
* `weak_solution`: **there is exactly one `u ∈ Ē` with `⟨u, v⟩ = ℓ v` for every test function
  `v ∈ E`** (Riesz in the completion, uniqueness by density);
* `weak_solution_of_bound`: the same for any linear load with `|ℓ v| ≤ C ‖v‖`, e.g.
  `|∫ f v| ≤ ‖f‖_{L²} ‖v‖_{L²} ≤ ‖f‖_{L²} ‖∇v‖_{L²}` by Cauchy–Schwarz and Poincaré;
* `energy_bound`: `‖u‖ ≤ C`.
-/

open UniformSpace InnerProductSpace

namespace FormalPhys.EnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Ē" => Completion E

theorem dense_coe : DenseRange (Completion.toComplL : E →L[ℝ] Ē) := by
  rw [Completion.coe_toComplL]; exact Completion.denseRange_coe

theorem inducing_coe : UniformInducing (Completion.toComplL : E →L[ℝ] Ē) := by
  rw [Completion.coe_toComplL]; exact Completion.uniformInducing_coe E

/-- The extension of a bounded load to the completion. -/
noncomputable def load (ℓ : E →L[ℝ] ℝ) : Ē →L[ℝ] ℝ :=
  ℓ.extend Completion.toComplL dense_coe inducing_coe

theorem load_coe (ℓ : E →L[ℝ] ℝ) (v : E) : load ℓ (v : Ē) = ℓ v := by
  have := ContinuousLinearMap.extend_eq ℓ Completion.toComplL dense_coe inducing_coe v
  rwa [Completion.coe_toComplL] at this

/-- Two elements of the completion with the same inner products against `E` coincide. -/
theorem eq_of_inner {u₁ u₂ : Ē} (h : ∀ v : E, inner u₁ (v : Ē) = (inner u₂ (v : Ē) : ℝ)) :
    u₁ = u₂ := by
  have hz : ∀ w : Ē, inner (u₁ - u₂) w = (0 : ℝ) := by
    intro w
    refine Completion.induction_on w ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    · intro v; rw [inner_sub_left, h v, sub_self]
  have := hz (u₁ - u₂)
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this

/-- **Existence and uniqueness of the weak solution** in the energy completion. -/
theorem weak_solution (ℓ : E →L[ℝ] ℝ) : ∃! u : Ē, ∀ v : E, inner u (v : Ē) = ℓ v := by
  refine ⟨(toDual ℝ Ē).symm (load ℓ), fun v => ?_, fun u hu => ?_⟩
  · rw [toDual_symm_apply, load_coe]
  · apply eq_of_inner
    intro v
    rw [hu v, toDual_symm_apply, load_coe]

/-- The load from a linear functional bounded in the energy norm. -/
noncomputable def ofBound (ℓ : E →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ v, |ℓ v| ≤ C * ‖v‖) : E →L[ℝ] ℝ :=
  ℓ.mkContinuous C fun v => by rw [Real.norm_eq_abs]; exact h v

/-- **Weak solution for a bounded load** (e.g. `v ↦ ∫ f v` via the Poincaré inequality). -/
theorem weak_solution_of_bound (ℓ : E →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ v, |ℓ v| ≤ C * ‖v‖) :
    ∃! u : Ē, ∀ v : E, inner u (v : Ē) = ℓ v :=
  weak_solution (ofBound ℓ C h)

/-- **Energy estimate**: the solution has norm at most the load's bound. -/
theorem energy_bound (ℓ : E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, |ℓ v| ≤ C * ‖v‖) :
    ‖(toDual ℝ Ē).symm (load (ofBound ℓ C h))‖ ≤ C := by
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w => ?_
  refine Completion.induction_on w ?_ ?_
  · exact isClosed_le ((load _).continuous.norm) (continuous_const.mul continuous_norm)
  · intro v
    rw [load_coe, Completion.norm_coe, Real.norm_eq_abs]
    exact h v

end FormalPhys.EnergyCompletion
