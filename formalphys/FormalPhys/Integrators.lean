/-
Verified time-stepping for the oscillator x' = v, v' = −ω² x.

The step functions are written once, generically, and used two ways: the theorems are
proved over any commutative ring (so over ℝ and over ℚ), and the same functions run in
`Simulate.lean` over `Float` and exact `ℚ`.

* Explicit Euler multiplies the energy v² + ω²x² by exactly 1 + h²ω² every step, so it
  always blows up.
* Symplectic Euler conserves the modified energy v² + ω²x² − hω² x v exactly, and for
  hω < 2 that pins the true energy inside a fixed band forever.
-/
import Mathlib

namespace FormalPhys

/-- Position and velocity. -/
structure State (α : Type) where
  x : α
  v : α
  deriving Repr

section Steps
variable {α : Type} [Add α] [Sub α] [Mul α]

def eulerStep (h w2 : α) (s : State α) : State α := ⟨s.x + h * s.v, s.v - h * w2 * s.x⟩

def symplecticStep (h w2 : α) (s : State α) : State α :=
  let v1 := s.v - h * w2 * s.x
  ⟨s.x + h * v1, v1⟩

def energy (w2 : α) (s : State α) : α := s.v * s.v + w2 * (s.x * s.x)

def modEnergy (h w2 : α) (s : State α) : α := s.v * s.v + w2 * (s.x * s.x) - h * w2 * s.x * s.v

end Steps

section Proofs
variable {α : Type} [CommRing α]

theorem euler_energy (h w2 : α) (s : State α) :
    energy w2 (eulerStep h w2 s) = (1 + h * h * w2) * energy w2 s := by
  simp only [energy, eulerStep]; ring

theorem euler_energy_iter (h w2 : α) (s : State α) (n : ℕ) :
    energy w2 ((eulerStep h w2)^[n] s) = (1 + h * h * w2) ^ n * energy w2 s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, euler_energy]; ring

theorem symplectic_invariant (h w2 : α) (s : State α) :
    modEnergy h w2 (symplecticStep h w2 s) = modEnergy h w2 s := by
  simp only [modEnergy, symplecticStep]; ring

theorem symplectic_invariant_iter (h w2 : α) (s : State α) (n : ℕ) :
    modEnergy h w2 ((symplecticStep h w2)^[n] s) = modEnergy h w2 s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, symplectic_invariant]

end Proofs

/-- Long-time stability of symplectic Euler: with ω > 0, h ≥ 0 and hω < 2, the true
energy after any number of steps is at most Ẽ₀ / (1 − hω/2), where Ẽ₀ is the initial
modified energy. Explicit Euler has no such bound (`euler_energy_iter`). -/
theorem symplectic_bounded (h ω : ℝ) (hh : 0 ≤ h) (hω : 0 < ω) (hs : h * ω < 2)
    (s : State ℝ) (n : ℕ) :
    energy (ω ^ 2) ((symplecticStep h (ω ^ 2))^[n] s) ≤
      modEnergy h (ω ^ 2) s / (1 - h * ω / 2) := by
  set t := (symplecticStep h (ω ^ 2))^[n] s
  have hinv := symplectic_invariant_iter h (ω ^ 2) s n
  have hpos : 0 < 1 - h * ω / 2 := by linarith
  rw [le_div_iff hpos, ← hinv]
  simp only [energy, modEnergy]
  -- |h ω² x v| ≤ (h ω / 2)(v² + ω² x²) because 2|ω x v| ≤ ω²x² + v²
  have h1 : 0 ≤ (ω * t.x - t.v) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (ω * t.x + t.v) ^ 2 := sq_nonneg _
  have hhw : 0 ≤ h * ω := mul_nonneg hh hω.le
  nlinarith [mul_nonneg hhw h1, mul_nonneg hhw h2]

/-! ## Exponential decay y' = −k y -/

def decayStep {α : Type} [Sub α] [Mul α] (h k : α) (y : α) : α := y - h * k * y

theorem decay_iter (h k y : ℝ) (n : ℕ) : (decayStep h k)^[n] y = (1 - h * k) ^ n * y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, decayStep]; ring

/-- Forward Euler for decay stays bounded exactly when 0 ≤ hk ≤ 2. -/
theorem decay_stable (h k y : ℝ) (h0 : 0 ≤ h * k) (h2 : h * k ≤ 2) (n : ℕ) :
    |(decayStep h k)^[n] y| ≤ |y| := by
  rw [decay_iter, abs_mul, abs_pow]
  have : |1 - h * k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |1 - h * k| ^ n * |y| ≤ 1 ^ n * |y| := by
        gcongr
    _ = |y| := by simp

theorem decay_unstable (h k : ℝ) (h2 : 2 < h * k) (n : ℕ) :
    (decayStep h k)^[n] 1 = (1 - h * k) ^ n ∧ 1 < |1 - h * k| := by
  refine ⟨by rw [decay_iter]; ring, ?_⟩
  rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith

end FormalPhys
