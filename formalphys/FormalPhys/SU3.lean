import Mathlib

/-!
# Colour SU(3): the fundamental representation

The eight Gell-Mann matrices `λₐ` (`3 × 3`, Hermitian, traceless) with generators
`Tₐ = λₐ/2` — the representation carried by quarks in QCD. We verify:

* tracelessness and the normalization `tr(TₐT_b) = ½ δ_ab` on the diagonal;
* representative structure constants: `[T₁, T₂] = i T₃`, `[T₄, T₅] = i(T₃/2 + (√3/2) T₈)`;
* the **quadratic Casimir** `Σₐ TₐTₐ = (4/3)·1 = C_F`, the colour factor of
  quark–gluon couplings (e.g. in the QCD running coupling and the quark self-energy);
* the **Fierz identity** `Σₐ TₐXTₐ = ½tr(X) − X/6`, and from it the **adjoint Casimir**
  `C_A = 3` (`Σₐ[Tₐ,[Tₐ,X]] = 3X` on traceless `X`), the gluon colour factor that drives
  asymptotic freedom (`β₀ = 11C_A/3 − …`).
-/

open Matrix Complex BigOperators

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace FormalPhys.SU3

def s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem s3_sq : s3 * s3 = 3 := by
  simp only [s3, ← ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
theorem s3_sq' : s3 ^ 2 = 3 := by rw [sq, s3_sq]

def T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => !![0, 1/2, 0; 1/2, 0, 0; 0, 0, 0]
  | 1 => !![0, -I/2, 0; I/2, 0, 0; 0, 0, 0]
  | 2 => !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0]
  | 3 => !![0, 0, 1/2; 0, 0, 0; 1/2, 0, 0]
  | 4 => !![0, 0, -I/2; 0, 0, 0; I/2, 0, 0]
  | 5 => !![0, 0, 0; 0, 0, 1/2; 0, 1/2, 0]
  | 6 => !![0, 0, 0; 0, 0, -I/2; 0, I/2, 0]
  | 7 => !![s3/6, 0, 0; 0, s3/6, 0; 0, 0, -s3/3]

theorem s3_ne : s3 ≠ 0 := by
  intro h; have := s3_sq; rw [h] at this; norm_num at this

set_option hygiene false in
macro "su3_tac" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [T, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.vecHead,
    Matrix.vecTail] <;>
  (try ring_nf) <;> (try simp only [I_sq, s3_sq, s3_sq']) <;>
  (try ring_nf)))

theorem traceless (a : Fin 8) : (T a).trace = 0 := by
  fin_cases a <;> simp [T, Matrix.trace, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem comm12 : T 0 * T 1 - T 1 * T 0 = I • T 2 := by su3_tac

theorem comm45 : T 3 * T 4 - T 4 * T 3 = I • ((1/2 : ℂ) • T 2 + (s3 / 2) • T 7) := by su3_tac

theorem normalization (a : Fin 8) : (T a * T a).trace = 1 / 2 := by
  fin_cases a <;> simp [T, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply,
    Matrix.vecHead, Matrix.vecTail] <;> (try ring_nf) <;>
    (try simp only [I_sq, s3_sq, s3_sq']) <;> (try ring_nf)

set_option maxHeartbeats 2000000 in
/-- **Quadratic Casimir** `C_F = 4/3`. -/
theorem casimir : ∑ a, T a * T a = (4/3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [Fin.sum_univ_eight]; su3_tac

end FormalPhys.SU3

namespace FormalPhys.SU3

set_option maxHeartbeats 4000000 in
/-- **Fierz identity**: `Σₐ Tₐ X Tₐ = ½ tr(X)·1 − X/6` for every `3 × 3` matrix `X`. -/
theorem fierz (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ a, T a * X * T a = (1/2 : ℂ) • (X.trace • 1) - (1/6 : ℂ) • X := by
  rw [Fin.sum_univ_eight]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.one_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.vecHead, Matrix.vecTail] <;>
    (try ring_nf) <;> (try simp only [I_sq, s3_sq, s3_sq']) <;> (try ring_nf)

/-- **Adjoint Casimir** `C_A = 3`: on every traceless `X` (the adjoint representation, i.e.
the gluons), `Σₐ [Tₐ, [Tₐ, X]] = 3X`. -/
theorem adjoint_casimir (X : Matrix (Fin 3) (Fin 3) ℂ) (hX : X.trace = 0) :
    ∑ a, (T a * (T a * X - X * T a) - (T a * X - X * T a) * T a) = (3 : ℂ) • X := by
  have expand : ∀ a, T a * (T a * X - X * T a) - (T a * X - X * T a) * T a =
      T a * T a * X - (2 : ℂ) • (T a * X * T a) + X * (T a * T a) := by
    intro a; simp only [mul_sub, sub_mul, two_smul, Matrix.mul_assoc]; abel
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, casimir, fierz, hX]
  ext i j
  simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
  ring

end FormalPhys.SU3
