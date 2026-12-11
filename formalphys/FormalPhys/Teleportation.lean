import Mathlib

/-!
# Quantum teleportation

Alice holds `|ψ⟩ = ψ₀|0⟩ + ψ₁|1⟩` (qubit `a`) and shares `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` with Bob
(qubits `b`, `c`). Three-qubit amplitude: `ψ(a) Φ⁺(b, c)`. Alice measures `(a, b)` in the
Bell basis; Bob's (unnormalised) conditional state is
`φ(c) = Σ_{a,b} B(a,b) ψ(a) Φ⁺(b,c)` for the outcome `B` (all Bell states are real).

For each of the four outcomes, Bob's state is `½ (correction)⁻¹ ψ`, and after the
classical-controlled correction `I`, `Z`, `X` or `ZX` he holds exactly `½ ψ`: the state
is transferred, each outcome with probability `1/4`.
-/

open BigOperators

noncomputable section

namespace FormalPhys.Teleportation

/-- `1/√2` as a complex number, with `s² = 1/2`. -/
def s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem s_sq : s * s = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [s, ← Complex.ofReal_mul]
  rw [← mul_inv, h]; push_cast; ring

def δ (i j : Fin 2) : ℂ := if i = j then 1 else 0

def phiPlus (b c : Fin 2) : ℂ := s * δ b c
def bellPhiPlus (a b : Fin 2) : ℂ := s * δ a b
def bellPhiMinus (a b : Fin 2) : ℂ := s * (if a = b then (if a = 0 then 1 else -1) else 0)
def bellPsiPlus (a b : Fin 2) : ℂ := s * (if a ≠ b then 1 else 0)
def bellPsiMinus (a b : Fin 2) : ℂ := s * (if a ≠ b then (if a = 0 then 1 else -1) else 0)

/-- Bob's conditional state after Alice obtains Bell outcome `B`. -/
def bob (B : Fin 2 → Fin 2 → ℂ) (ψ : Fin 2 → ℂ) (c : Fin 2) : ℂ :=
  ∑ a, ∑ b, B a b * ψ a * phiPlus b c

def X (φ : Fin 2 → ℂ) : Fin 2 → ℂ := fun c => φ (1 - c)
def Zg (φ : Fin 2 → ℂ) : Fin 2 → ℂ := fun c => if c = 0 then φ c else -φ c

/-- **Teleportation**: for each Bell outcome, the corrected state is `½ ψ`. -/
theorem teleport (ψ : Fin 2 → ℂ) :
    bob bellPhiPlus ψ = (fun c => (1 / 2) * ψ c) ∧
    Zg (bob bellPhiMinus ψ) = (fun c => (1 / 2) * ψ c) ∧
    X (bob bellPsiPlus ψ) = (fun c => (1 / 2) * ψ c) ∧
    Zg (X (bob bellPsiMinus ψ)) = (fun c => (1 / 2) * ψ c) := by
  have hs := s_sq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext c <;> fin_cases c <;>
    simp [bob, bellPhiPlus, bellPhiMinus, bellPsiPlus, bellPsiMinus, phiPlus, δ, X, Zg,
      Fin.sum_univ_two] <;>
    linear_combination (ψ _) * hs

/-- Each outcome occurs with probability `1/4` of the norm: `Σ_c |φ(c)|² = ‖ψ‖²/4`. -/
theorem outcome_probability (ψ : Fin 2 → ℂ) :
    ∑ c, Complex.normSq ((1 / 2 : ℂ) * ψ c) = (1 / 4) * ∑ c, Complex.normSq (ψ c) := by
  simp [Complex.normSq_mul, Finset.mul_sum, Fin.sum_univ_two]; norm_num; ring

end FormalPhys.Teleportation
