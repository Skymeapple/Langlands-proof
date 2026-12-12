import Mathlib

/-!
# Quantum information: the no-cloning theorem

Quantum evolution is linear. A *cloner* would be a linear map `C : E → E ⊗ E` with
`C x = x ⊗ x` for every state `x`. We prove no such map exists on any nonzero vector
space over a field of characteristic zero (so for qubits `ℂ²`, any `ℂⁿ`, and any Hilbert
space): linearity forces `x ⊗ x = 0`, while `x ⊗ x ≠ 0` for `x ≠ 0`.

We also prove the unitarity version of the argument: if a cloner preserves amplitudes
`⟨φ|ψ⟩` while sending them to `⟨φ|ψ⟩²` (the overlap of two copies), then `⟨φ|ψ⟩` is
`0` or `1`: only orthogonal or identical states could be cloned together.
-/

open TensorProduct

namespace FormalPhys.QuantumInfo

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]

/-- Linearity alone forces any would-be cloner to send each state to `x ⊗ x = 0`. -/
theorem cloner_kills (C : E →ₗ[K] E ⊗[K] E) (hC : ∀ x, C x = x ⊗ₜ x) (x : E) :
    x ⊗ₜ[K] x = 0 := by
  have h1 := hC ((2 : K) • x)
  rw [map_smul, hC x, smul_tmul_smul] at h1
  have h2 : ((2 : K) * 2 - 2) • (x ⊗ₜ[K] x) = 0 := by
    rw [sub_smul, ← h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

omit [CharZero K] in
/-- `x ⊗ x ≠ 0` for every nonzero vector `x`. -/
theorem tmul_self_ne_zero {x : E} (hx : x ≠ 0) : x ⊗ₜ[K] x ≠ 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual K E, f x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx ((Module.forall_dual_apply_eq_zero_iff K x).mp h)
  intro h0
  have := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ f f)) h0
  simp at this
  exact hf this

/-- **No-cloning theorem.** On any nonzero vector space over a characteristic-zero field
there is no linear map `C` with `C x = x ⊗ x` for all `x`. -/
theorem no_cloning [Nontrivial E] : ¬ ∃ C : E →ₗ[K] E ⊗[K] E, ∀ x, C x = x ⊗ₜ x := by
  rintro ⟨C, hC⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact tmul_self_ne_zero hx (cloner_kills C hC x)

/-- In particular, qubits cannot be cloned. -/
theorem no_qubit_cloning :
    ¬ ∃ C : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ), ∀ x, C x = x ⊗ₜ x :=
  no_cloning

/-- Unitarity version: if cloning preserves overlaps (`z ↦ z`) and also maps them to the
overlap of two copies (`z ↦ z²`), the overlap is `0` or `1`. -/
theorem cloning_overlap (z : ℂ) (h : z = z ^ 2) : z = 0 ∨ z = 1 := by
  have : z * (z - 1) = 0 := by rw [mul_sub, mul_one, ← sq, ← h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end FormalPhys.QuantumInfo
