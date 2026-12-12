import Mathlib

/-!
# Tsirelson's bound

On **any** complex Hilbert space, let `A, A', B, B'` be self-adjoint observables with
eigenvalues `±1` (`A² = 1`, …). For the CHSH operator `C = A(B + B') + A'(B − B')` and every
unit state `ψ`,

  `|Re ⟨ψ, C ψ⟩| ≤ 2√2`.

Proof: `Re⟨ψ, Cψ⟩ = Re⟨Aψ, (B+B')ψ⟩ + Re⟨A'ψ, (B−B')ψ⟩ ≤ ‖(B+B')ψ‖ + ‖(B−B')ψ‖`
(Cauchy–Schwarz, `‖Aψ‖ = 1`) and `‖(B+B')ψ‖² + ‖(B−B')ψ‖² = 4` (parallelogram law), so the
sum is at most `√2 · √4 = 2√2`. Together with `Bell.lean` (local models `≤ 2`, the singlet
attains `2√2`) this pins down exactly how far quantum correlations exceed classical ones.
-/

open ContinuousLinearMap Real

noncomputable section

namespace FormalPhys.Tsirelson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- A self-adjoint involution is an isometry. -/
theorem norm_involution (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hA2 : A * A = 1) (ψ : H) :
    ‖A ψ‖ = ‖ψ‖ := by
  have h : ⟪A ψ, A ψ⟫ = ⟪ψ, ψ⟫ := by
    rw [← adjoint_inner_right, hA.adjoint_eq, ← mul_apply, hA2, one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have : ‖A ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (A ψ), norm_nonneg ψ, sq_nonneg (‖A ψ‖ - ‖ψ‖), sq_nonneg (‖A ψ‖ + ‖ψ‖)]

/-- Elementary bound: if `u, v ≥ 0` and `u² + v² = 4` then `u + v ≤ 2√2`. -/
theorem sum_le (u v : ℝ) (h : u ^ 2 + v ^ 2 = 4) : u + v ≤ 2 * √2 := by
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg (u - v), mul_self_lt_mul_self (by positivity) hc]

/-- **Tsirelson's bound** (upper half). -/
theorem tsirelson_upper (A A' B B' : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A')
    (hB : IsSelfAdjoint B) (hB' : IsSelfAdjoint B') (hA2 : A * A = 1) (hA'2 : A' * A' = 1)
    (hB2 : B * B = 1) (hB'2 : B' * B' = 1) (ψ : H) (hψ : ‖ψ‖ = 1) :
    (⟪ψ, (A * (B + B') + A' * (B - B')) ψ⟫).re ≤ 2 * √2 := by
  have e : ⟪ψ, (A * (B + B') + A' * (B - B')) ψ⟫ =
      ⟪A ψ, B ψ + B' ψ⟫ + ⟪A' ψ, B ψ - B' ψ⟫ := by
    simp only [add_apply, mul_apply, sub_apply, inner_add_right]
    rw [← adjoint_inner_left, hA.adjoint_eq, ← adjoint_inner_left A', hA'.adjoint_eq]
    simp only [map_add, map_sub, inner_add_right]
  rw [e, Complex.add_re]
  have c1 := re_inner_le_norm (𝕜 := ℂ) (A ψ) (B ψ + B' ψ)
  have c2 := re_inner_le_norm (𝕜 := ℂ) (A' ψ) (B ψ - B' ψ)
  rw [norm_involution A hA hA2, hψ, one_mul] at c1
  rw [norm_involution A' hA' hA'2, hψ, one_mul] at c2
  have par := parallelogram_law_with_norm ℂ (B ψ) (B' ψ)
  rw [norm_involution B hB hB2, norm_involution B' hB' hB'2, hψ] at par
  have := sum_le ‖B ψ + B' ψ‖ ‖B ψ - B' ψ‖ (by nlinarith [par])
  simp only [RCLike.re_to_complex] at c1 c2
  linarith

/-- **Tsirelson's bound** `|Re⟨ψ, Cψ⟩| ≤ 2√2`. -/
theorem tsirelson (A A' B B' : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A')
    (hB : IsSelfAdjoint B) (hB' : IsSelfAdjoint B') (hA2 : A * A = 1) (hA'2 : A' * A' = 1)
    (hB2 : B * B = 1) (hB'2 : B' * B' = 1) (ψ : H) (hψ : ‖ψ‖ = 1) :
    |(⟪ψ, (A * (B + B') + A' * (B - B')) ψ⟫).re| ≤ 2 * √2 := by
  rw [abs_le]
  refine ⟨?_, tsirelson_upper A A' B B' hA hA' hB hB' hA2 hA'2 hB2 hB'2 ψ hψ⟩
  have h := tsirelson_upper A A' (-B) (-B') hA hA' hB.neg hB'.neg hA2 hA'2
    (by rw [neg_mul_neg, hB2]) (by rw [neg_mul_neg, hB'2]) ψ hψ
  have e : A * (-B + -B') + A' * (-B - -B') = -(A * (B + B') + A' * (B - B')) := by noncomm_ring
  rw [e, neg_apply, inner_neg_right, Complex.neg_re] at h
  linarith

end FormalPhys.Tsirelson
