import Mathlib

/-!
# Unbounded symmetric operators: the Cayley-transform core

The spectral theorem for unbounded self-adjoint operators (position, momentum, Hamiltonians) is
reduced, following von Neumann, to the bounded unitary case through the Cayley transform
`V = (T − i)(T + i)⁻¹`. This module proves the domain-level input for every **unbounded
symmetric** operator `T` (a `LinearPMap` with `⟨Tx, y⟩ = ⟨x, Ty⟩` on its domain):

* `inner_self_real`: `⟨Tx, x⟩` is real;
* `norm_add_I_sq`: **`‖(T ± i)x‖² = ‖Tx‖² + ‖x‖²`**;
* `injective_add_I`: `T ± i` is injective on the domain (so `±i` are never eigenvalues);
* `cayley_isometric`: **`‖(T − i)x‖ = ‖(T + i)x‖`**, i.e. the Cayley transform is an isometry
  from `ran(T + i)` onto `ran(T − i)`;
* `eigenvalue_real`: every eigenvalue of `T` is real;
* `eigenvectors_orthogonal`: eigenvectors for distinct eigenvalues are orthogonal.
-/

open Complex

namespace FormalPhys.UnboundedCayley

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- Symmetry of a densely-or-not defined operator on its domain. -/
def Symmetric (T : H →ₗ.[ℂ] H) : Prop := ∀ x y : T.domain, ⟪T x, (y : H)⟫ = ⟪(x : H), T y⟫

variable {T : H →ₗ.[ℂ] H}

theorem inner_self_real (hT : Symmetric T) (x : T.domain) : (⟪T x, (x : H)⟫).im = 0 := by
  have h := hT x x
  rw [← inner_conj_symm (x : H)] at h
  have := congrArg Complex.im h
  simp only [conj_im] at this
  linarith

/-- **`‖(T ± i)x‖² = ‖Tx‖² + ‖x‖²`.** -/
theorem norm_add_I_sq (hT : Symmetric T) (x : T.domain) (s : ℝ) (hs : s ^ 2 = 1) :
    ‖T x + ((s : ℂ) * I) • (x : H)‖ ^ 2 = ‖T x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  rw [@norm_add_sq ℂ, norm_smul]
  have hre : re ⟪T x, ((s : ℂ) * I) • (x : H)⟫ = 0 := by
    rw [inner_smul_right]
    have h0 := inner_self_real hT x
    set z := ⟪T x, (x : H)⟫
    simp [Complex.mul_re, h0]
  have hn : ‖(s : ℂ) * I‖ = 1 := by
    rw [norm_mul, Complex.norm_eq_abs, Complex.norm_eq_abs, abs_I, abs_ofReal, mul_one]
    have : |s| ^ 2 = 1 := by rw [_root_.sq_abs]; exact hs
    nlinarith [abs_nonneg s]
  rw [RCLike.re_to_complex, hre, hn]; ring

theorem norm_le_add_I (hT : Symmetric T) (x : T.domain) (s : ℝ) (hs : s ^ 2 = 1) :
    ‖(x : H)‖ ≤ ‖T x + ((s : ℂ) * I) • (x : H)‖ := by
  have h := norm_add_I_sq hT x s hs
  have : ‖(x : H)‖ ^ 2 ≤ ‖T x + ((s : ℂ) * I) • (x : H)‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg ‖T x‖]
  nlinarith [norm_nonneg (x : H), norm_nonneg (T x + ((s : ℂ) * I) • (x : H))]

/-- `T ± i` is injective on the domain. -/
theorem injective_add_I (hT : Symmetric T) (s : ℝ) (hs : s ^ 2 = 1) {x : T.domain}
    (hx : T x + ((s : ℂ) * I) • (x : H) = 0) : x = 0 := by
  have := norm_le_add_I hT x s hs
  rw [hx, norm_zero] at this
  have h0 : (x : H) = 0 := norm_le_zero_iff.1 this
  exact Subtype.ext h0

/-- **The Cayley transform is isometric**: `‖(T − i)x‖ = ‖(T + i)x‖`. -/
theorem cayley_isometric (hT : Symmetric T) (x : T.domain) :
    ‖T x - I • (x : H)‖ = ‖T x + I • (x : H)‖ := by
  have h1 := norm_add_I_sq hT x 1 (by norm_num)
  have h2 := norm_add_I_sq hT x (-1) (by norm_num)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, neg_smul, ← sub_eq_add_neg] at h1 h2
  have : ‖T x - I • (x : H)‖ ^ 2 = ‖T x + I • (x : H)‖ ^ 2 := by rw [h1, h2]
  have a := norm_nonneg (T x - I • (x : H))
  have b := norm_nonneg (T x + I • (x : H))
  nlinarith [sq_nonneg (‖T x - I • (x : H)‖ - ‖T x + I • (x : H)‖),
    sq_nonneg (‖T x - I • (x : H)‖ + ‖T x + I • (x : H)‖)]

/-- Eigenvalues of a symmetric operator are real. -/
theorem eigenvalue_real (hT : Symmetric T) {x : T.domain} (hx : (x : H) ≠ 0) {μ : ℂ}
    (h : T x = μ • (x : H)) : μ.im = 0 := by
  have h1 := inner_self_real hT x
  rw [h, inner_smul_left, inner_self_eq_norm_sq_to_K] at h1
  have hpos : 0 < ‖(x : H)‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have h2 : ((starRingEnd ℂ) μ * ((‖(x : H)‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
    rw [← h1]; push_cast; rfl
  rw [Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, conj_im] at h2
  have : -μ.im * ‖(x : H)‖ ^ 2 = 0 := h2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hpos.ne'

/-- Eigenvectors of distinct eigenvalues are orthogonal. -/
theorem eigenvectors_orthogonal (hT : Symmetric T) {x y : T.domain} {μ ν : ℝ}
    (hx : T x = (μ : ℂ) • (x : H)) (hy : T y = (ν : ℂ) • (y : H)) (hne : μ ≠ ν) :
    ⟪(x : H), (y : H)⟫ = 0 := by
  have h := hT x y
  rw [hx, hy, inner_smul_left, inner_smul_right, conj_ofReal] at h
  have : ((μ : ℂ) - ν) * ⟪(x : H), (y : H)⟫ = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h1) hne
  · exact h1

end FormalPhys.UnboundedCayley
