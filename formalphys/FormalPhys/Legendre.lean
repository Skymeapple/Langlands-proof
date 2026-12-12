import Mathlib

/-!
# Multipoles of every order: Legendre polynomials and zonal harmonics

For **every** `l`, the polynomial `P_l` with coefficients from the recursion

  `c_{k+2} = (k(k+1) − l(l+1)) c_k / ((k+1)(k+2))`, started with the parity of `l`,

terminates at degree `l` and satisfies **Legendre's equation**
`(1 − x²)P'' − 2xP' + l(l+1)P = 0` (`legendre_ode`).

In spherical coordinates with `x = cos θ`, Laplace's operator on an axisymmetric function is
`r⁻²[∂_r(r²∂_r) + ∂_x((1 − x²)∂_x)]`. Both radial factors `r^m` with `m = l` (interior
multipole) and `m = −(l+1)` (exterior multipole, the `1/r^{l+1}` field of a `2^l`-pole) satisfy
`∂_r(r² ∂_r r^m) = l(l+1) r^m` (`radial_interior`, `radial_exterior`), so
`r^m P_l(cos θ)` is harmonic (`multipole_harmonic`). `l = 0, 1` recover `Coulomb` and
`Multipole`.
-/

open Polynomial BigOperators Finset

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace FormalPhys.Legendre

variable (l : ℕ)

def c : ℕ → ℝ
  | 0 => if l % 2 = 0 then 1 else 0
  | 1 => if l % 2 = 0 then 0 else 1
  | k + 2 => ((k : ℝ) * (k + 1) - l * (l + 1)) * c k / ((k + 1) * (k + 2))

theorem c_parity : ∀ k, (k + l) % 2 = 1 → c l k = 0
  | 0, h => by simp [c]; omega
  | 1, h => by simp [c]; omega
  | k + 2, h => by
      rw [c, c_parity k (by omega)]; simp

theorem c_vanish : ∀ k, l < k → c l k = 0
  | 0, h => by omega
  | 1, h => by
      have : l = 0 := by omega
      subst this; simp [c]
  | k + 2, h => by
      rw [c]
      rcases Nat.lt_or_ge l k with hk | hk
      · rw [c_vanish k hk]; simp
      · rcases Nat.eq_or_lt_of_le hk with hk | hk
        · subst hk; simp
        · -- k < l < k + 2, so l = k + 1: opposite parity
          rw [c_parity l k (by omega)]; simp

def P : ℝ[X] := ∑ k in range (l + 1), monomial k (c l k)

theorem P_coeff (k : ℕ) : (P l).coeff k = c l k := by
  simp only [P, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [c_vanish l k (by simp at h; omega)]

/-- **Legendre's equation** for every `l`. -/
theorem legendre_ode :
    derivative (derivative (P l)) - X ^ 2 * derivative (derivative (P l))
      - C 2 * (X * derivative (P l)) + C ((l : ℝ) * (l + 1)) * P l = 0 := by
  ext k
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero]
  rcases k with _ | _ | k
  · simp only [coeff_X_pow_mul', coeff_X_mul_zero, coeff_derivative, P_coeff]
    simp only [c]; split_ifs <;> (try (exfalso; omega)) <;> push_cast <;> field_simp <;> ring
  · simp only [coeff_X_pow_mul', coeff_X_mul, coeff_derivative, P_coeff]
    simp only [c]; split_ifs <;> (try (exfalso; omega)) <;> push_cast <;> field_simp <;> ring
  · simp only [coeff_X_pow_mul', coeff_X_mul, coeff_derivative, P_coeff]
    simp only [show 2 ≤ k + 1 + 1 by omega, if_true, show k + 1 + 1 - 2 = k by omega]
    rw [show k + 1 + 1 + 1 + 1 = (k + 2) + 2 by ring, c]
    push_cast
    have : ((k : ℝ) + 2 + 1) * ((k : ℝ) + 2 + 2) ≠ 0 := by positivity
    field_simp; ring

/-- Radial factor `r^m`, any integer `m`: `∂_r(r² ∂_r r^m) = m(m+1) r^m`. -/
theorem radial (m : ℤ) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => r ^ m) ((m : ℝ) * r ^ (m - 1)) r ∧
    HasDerivAt (fun r : ℝ => r ^ 2 * ((m : ℝ) * r ^ (m - 1))) ((m : ℝ) * (m + 1) * r ^ m) r := by
  refine ⟨hasDerivAt_zpow m r (Or.inl hr), ?_⟩
  have := (hasDerivAt_pow 2 r).mul ((hasDerivAt_zpow (m - 1) r (Or.inl hr)).const_mul (m : ℝ))
  convert this using 1
  rw [zpow_sub_one₀ hr, zpow_sub_one₀ hr, zpow_sub_one₀ hr]
  push_cast; field_simp; ring

theorem radial_interior (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => r ^ 2 * (((l : ℤ) : ℝ) * r ^ ((l : ℤ) - 1)))
      ((l : ℝ) * (l + 1) * r ^ (l : ℤ)) r := by
  have := (radial (l : ℤ) r hr).2
  convert this using 1 <;> (try push_cast) <;> (try ring)

theorem radial_exterior (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => r ^ 2 * (((-(l + 1 : ℤ) : ℤ) : ℝ) * r ^ (-(l + 1 : ℤ) - 1)))
      ((l : ℝ) * (l + 1) * r ^ (-(l + 1 : ℤ))) r := by
  have := (radial (-(l + 1 : ℤ)) r hr).2
  convert this using 1 <;> (try push_cast) <;> (try ring)

/-- Angular part: `∂_x((1 − x²) P'(x)) = (1 − x²)P''(x) − 2x P'(x)`. -/
theorem angular (x : ℝ) :
    HasDerivAt (fun x => (1 - x ^ 2) * (derivative (P l)).eval x)
      ((1 - x ^ 2) * (derivative (derivative (P l))).eval x - 2 * x * (derivative (P l)).eval x) x := by
  have := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).mul
    ((derivative (P l)).hasDerivAt x)
  convert this using 1 <;> (try push_cast) <;> (try ring)

/-- **Every multipole is harmonic**: for `m = l` or `m = −(l+1)`, the spherical Laplacian of
`r^m P_l(x)` — radial part `l(l+1) r^m P_l(x)` plus angular part
`r^m ∂_x((1−x²)P_l'(x))` — vanishes. -/
theorem multipole_harmonic (m : ℤ) (hm : m = l ∨ m = -(l + 1 : ℤ)) (r x : ℝ) :
    ((m : ℝ) * (m + 1)) * r ^ m * (P l).eval x +
      r ^ m * ((1 - x ^ 2) * (derivative (derivative (P l))).eval x
        - 2 * x * (derivative (P l)).eval x) = 0 := by
  have hode := congrArg (eval x) (legendre_ode l)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_zero] at hode
  have hmm : ((m : ℝ) * (m + 1)) = l * (l + 1) := by
    rcases hm with rfl | rfl <;> push_cast <;> ring
  rw [hmm]
  linear_combination r ^ m * hode

/-- The first Legendre polynomials: `P₀ = 1`, `P₁ = x`. -/
theorem P0 : P 0 = 1 := by simp [P, c]
theorem P1 : P 1 = X := by simp [P, c, Finset.sum_range_succ, monomial_one_one_eq_X]

end FormalPhys.Legendre
