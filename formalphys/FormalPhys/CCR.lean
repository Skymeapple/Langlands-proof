import Mathlib

/-!
# Canonical commutation relations and the quantum harmonic oscillator's Fock space

* **No finite-dimensional representation**: there are no `n × n` matrices (`n ≥ 1`) over
  a characteristic-zero field with `AB − BA = 1`, since the left side has trace `0` and
  the right side trace `n`. Quantum mechanics (`[x, p] = iħ`) therefore needs
  infinite-dimensional Hilbert space.
* On sequences `ℕ → ℂ` (Fock space of one mode), the ladder operators
  `(a f)(k) = √(k+1) f(k+1)`, `(a† f)(k) = √k f(k−1)` satisfy `[a, a†] = 1` exactly; the
  vacuum is annihilated; the number operator `a†a` has eigenvalue `m` on `|m⟩`.
-/

open BigOperators

noncomputable section

namespace FormalPhys.CCR

/-- **No finite-dimensional CCR.** -/
theorem no_finite_ccr {K : Type*} [Field K] [CharZero K] (n : ℕ) (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) K) : A * B - B * A ≠ 1 := by
  intro h
  have := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one,
    Fintype.card_fin] at this
  exact (Nat.cast_ne_zero.mpr hn.ne') this.symm

def sq (k : ℕ) : ℂ := ((Real.sqrt k : ℝ) : ℂ)

theorem sq_mul_self (k : ℕ) : sq k * sq k = k := by
  simp only [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]
  simp

def a (f : ℕ → ℂ) (k : ℕ) : ℂ := sq (k + 1) * f (k + 1)
def ad (f : ℕ → ℂ) (k : ℕ) : ℂ := sq k * f (k - 1)

/-- **`[a, a†] = 1`** on every Fock-space sequence. -/
theorem ccr (f : ℕ → ℂ) (k : ℕ) : a (ad f) k - ad (a f) k = f k := by
  simp only [a, ad]
  rcases k with _ | k
  · simp [sq]
  · simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, ← mul_assoc, sq_mul_self, sq_mul_self]
    push_cast; ring

def basis (m : ℕ) : ℕ → ℂ := fun k => if k = m then 1 else 0

/-- The vacuum `|0⟩` is annihilated: `a|0⟩ = 0`. -/
theorem vacuum (k : ℕ) : a (basis 0) k = 0 := by simp [a, basis]

/-- Number operator: `a†a |m⟩ = m |m⟩`. -/
theorem number_eigen (m k : ℕ) : ad (a (basis m)) k = m * basis m k := by
  simp only [a, ad, basis]
  rcases k with _ | k
  · by_cases hm : m = 0
    · simp [sq, hm]
    · simp [sq, hm, Ne.symm hm]
  · simp only [Nat.add_sub_cancel]
    by_cases hm : k + 1 = m
    · subst hm; simp only [if_true]; rw [← mul_assoc, sq_mul_self]
    · simp [hm]

end FormalPhys.CCR
