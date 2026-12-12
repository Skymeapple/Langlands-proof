import Mathlib

/-!
# Why quantum mechanics needs unbounded operators

* **Wielandt–Wintner theorem.** In any nontrivial normed algebra over `ℝ` (e.g. bounded
  operators on any Banach space), no two elements satisfy `AB − BA = 1` (`no_bounded_ccr`).
  From `[A, Bⁿ⁺¹] = (n+1)Bⁿ` (`comm_pow`) and `Bⁿ ≠ 0` (`pow_ne_zero_of_ccr`) we would get
  `n + 1 ≤ 2‖A‖‖B‖` for all `n`. So the canonical commutation relation `[x, p] = iħ` forces at
  least one of position and momentum to be **unbounded**. `CCR.lean` proves the
  finite-dimensional case.
* **Symmetric unbounded operators**, for partially defined operators `E →ₗ.[ℂ] E` on an
  inner-product space (Mathlib's `LinearPMap`): if `T` is symmetric (`⟪Tx, y⟫ = ⟪x, Ty⟫` on its
  domain), its eigenvalues are real (`eigenvalue_real`), eigenvectors for distinct eigenvalues are
  orthogonal (`eigenvectors_orthogonal`), and expectation values are real (`expectation_real`).
  Every self-adjoint operator (`A† = A`) is symmetric (`selfAdjoint_symmetric`) and densely defined.
-/

set_option linter.unusedSectionVars false

namespace FormalPhys.Unbounded

section WielandtWintner

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Nontrivial R]

theorem comm_pow (a b : R) (h : a * b - b * a = 1) (n : ℕ) :
    a * b ^ (n + 1) - b ^ (n + 1) * a = ((n : ℝ) + 1) • b ^ n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have e : a * b ^ (n + 2) - b ^ (n + 2) * a =
        (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
      simp only [pow_succ]; noncomm_ring
    rw [e, ih, h, smul_mul_assoc, ← pow_succ, mul_one]
    push_cast
    rw [add_smul, add_smul, one_smul, add_smul, one_smul]

theorem pow_ne_zero_of_ccr (a b : R) (h : a * b - b * a = 1) (n : ℕ) : b ^ n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro hz
    have := comm_pow a b h n
    rw [hz, mul_zero, zero_mul, sub_zero] at this
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact ih ((smul_eq_zero.mp this.symm).resolve_left hpos)

/-- **Wielandt–Wintner:** bounded operators cannot satisfy the canonical commutation relation. -/
theorem no_bounded_ccr (a b : R) : a * b - b * a ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
  have e := comm_pow a b h n
  have hb : 0 < ‖b ^ n‖ := norm_pos_iff.mpr (pow_ne_zero_of_ccr a b h n)
  have hle : ((n : ℝ) + 1) * ‖b ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by
    have : ‖((n : ℝ) + 1) • b ^ n‖ = ((n : ℝ) + 1) * ‖b ^ n‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [← this, ← e]
    calc ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖
        ≤ ‖a * b ^ (n + 1)‖ + ‖b ^ (n + 1) * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * (‖b ^ n‖ * ‖b‖) + (‖b ^ n‖ * ‖b‖) * ‖a‖ := by
          gcongr
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
              (by rw [pow_succ]; exact norm_mul_le _ _) (norm_nonneg _))
          · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (by rw [pow_succ]; exact norm_mul_le _ _) (norm_nonneg _))
      _ = 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by ring
  have := le_of_mul_le_mul_right hle hb
  linarith

end WielandtWintner

section Symmetric

open LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- **Eigenvalues of symmetric operators are real.** -/
theorem eigenvalue_real (T : E →ₗ.[ℂ] E) (hT : T.IsFormalAdjoint T) (x : T.domain)
    (hx : (x : E) ≠ 0) (l : ℂ) (hl : T x = l • (x : E)) : (starRingEnd ℂ) l = l := by
  have h := hT x x
  rw [hl, inner_smul_left, inner_smul_right] at h
  have hxx : ⟪(x : E), (x : E)⟫ ≠ 0 := inner_self_ne_zero.mpr hx
  exact mul_right_cancel₀ hxx h

/-- **Eigenvectors for distinct eigenvalues are orthogonal.** -/
theorem eigenvectors_orthogonal (T : E →ₗ.[ℂ] E) (hT : T.IsFormalAdjoint T) (x y : T.domain)
    (hx : (x : E) ≠ 0) (μ ν : ℂ) (hμ : T x = μ • (x : E)) (hν : T y = ν • (y : E))
    (hne : μ ≠ ν) : ⟪(x : E), (y : E)⟫ = 0 := by
  have hreal := eigenvalue_real T hT x hx μ hμ
  have h := hT x y
  rw [hμ, hν, inner_smul_left, inner_smul_right, hreal] at h
  have : (μ - ν) * ⟪(x : E), (y : E)⟫ = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

/-- **Expectation values of symmetric operators are real.** -/
theorem expectation_real (T : E →ₗ.[ℂ] E) (hT : T.IsFormalAdjoint T) (x : T.domain) :
    (starRingEnd ℂ) ⟪(x : E), T x⟫ = ⟪(x : E), T x⟫ := by
  rw [inner_conj_symm, hT x x]

/-- **Self-adjoint operators are symmetric** (and densely defined). -/
theorem selfAdjoint_symmetric [CompleteSpace E] (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    A.IsFormalAdjoint A ∧ Dense (A.domain : Set E) := by
  refine ⟨?_, hA.dense_domain⟩
  have h := adjoint_isFormalAdjoint (T := A) hA.dense_domain
  have hA' : A† = A := hA
  rw [hA'] at h
  exact h

end Symmetric

end FormalPhys.Unbounded
