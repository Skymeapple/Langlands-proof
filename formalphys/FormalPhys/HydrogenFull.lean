import Mathlib

/-!
# The complete hydrogen spectrum: every `n` and every `l < n`

Radial Schrödinger equation (atomic units) for `u(r) = r R(r)`:

  `u'' = (l(l+1)/r² − 2/r + 1/n²) u`,  i.e. energy `Eₙ = −1/(2n²)`.

For **every** principal quantum number `n` and **every** angular momentum `l < n` we build
the exact eigenfunction `u = r^{l+1} e^{−r/n} P(r)`, where `P` is the polynomial of degree
`N = n − l − 1` with coefficients given by the (associated Laguerre) recursion

  `c₀ = 1`,  `c_{k+1} = (2/n)(k − N) c_k / ((k+1)(k+2l+2))`.

The recursion terminates (`c_k = 0` for `k > N`) exactly because `n − l − 1` is a natural
number — the quantization condition. The energy depends on `n` only: the `l`-degeneracy
of hydrogen (whose symmetry origin is the Laplace–Runge–Lenz vector of `KeplerLRL`).
-/

open Polynomial BigOperators Finset Real

noncomputable section

namespace FormalPhys.HydrogenFull

variable (n l : ℕ)

/-- Degree of the radial polynomial. -/
def N : ℕ := n - l - 1

/-- Laguerre-type coefficients. -/
def c : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 / n * ((k : ℝ) - N n l) * c k / ((k + 1) * (k + 2 * l + 2))

theorem c_vanish (d : ℕ) : c n l (N n l + 1 + d) = 0 := by
  induction d with
  | zero => simp [c]
  | succ d ih => rw [← add_assoc, c, ih]; simp

/-- The radial polynomial. -/
def P : ℝ[X] := ∑ k in range (N n l + 1), monomial k (c n l k)

theorem P_coeff (k : ℕ) : (P n l).coeff k = c n l k := by
  simp only [P, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have : N n l + 1 ≤ k := by simp at h; omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [c_vanish]

/-- **The polynomial ODE** `x P'' + 2(l+1) P' − (2/n) x P' + (2N/n) P = 0`. -/
theorem laguerre_ode (hn : 0 < n) :
    X * derivative (derivative (P n l)) + C (2 * ((l : ℝ) + 1)) * derivative (P n l)
      - C (2 / (n : ℝ)) * (X * derivative (P n l)) + C (2 * (N n l : ℝ) / n) * P n l = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext k
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero]
  rcases k with _ | k
  · simp only [coeff_X_mul_zero, coeff_derivative, P_coeff]
    simp only [c]
    field_simp; ring
  · simp only [coeff_X_mul, coeff_derivative, P_coeff]
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, c]
    push_cast
    have h1 : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2 * l + 2) ≠ 0 := by positivity
    field_simp; ring

/-- `v = e^{−x/n} P(x)` and its first two derivatives. -/
def v (x : ℝ) : ℝ := exp (-x / n) * (P n l).eval x
def v1 (x : ℝ) : ℝ := exp (-x / n) * ((derivative (P n l)).eval x - (P n l).eval x / n)
def v2 (x : ℝ) : ℝ := exp (-x / n) * ((derivative (derivative (P n l))).eval x
  - 2 * (derivative (P n l)).eval x / n + (P n l).eval x / n ^ 2)

theorem exp_deriv (x : ℝ) : HasDerivAt (fun x => exp (-x / n)) (exp (-x / n) * (-1 / n)) x := by
  have := ((hasDerivAt_id x).neg.div_const (n : ℝ)).exp
  convert this using 1

theorem v_deriv (x : ℝ) : HasDerivAt (v n l) (v1 n l x) x := by
  have := (exp_deriv n x).mul ((P n l).hasDerivAt x)
  convert this using 1; simp only [v1]; ring

theorem v1_deriv (x : ℝ) : HasDerivAt (v1 n l) (v2 n l x) x := by
  have := (exp_deriv n x).mul (((derivative (P n l)).hasDerivAt x).sub
    (((P n l).hasDerivAt x).div_const (n : ℝ)))
  convert this using 1; simp only [v2]; ring

/-- The radial eigenfunction `u = r^{l+1} e^{−r/n} P(r)` and its derivatives. -/
def u (x : ℝ) : ℝ := x ^ (l + 1) * v n l x
def u1 (x : ℝ) : ℝ := (l + 1) * x ^ l * v n l x + x ^ (l + 1) * v1 n l x
def u2 (x : ℝ) : ℝ := (l + 1) * (l * x ^ l / x) * v n l x + (l + 1) * x ^ l * v1 n l x
  + ((l + 1) * x ^ l * v1 n l x + x ^ (l + 1) * v2 n l x)

theorem pow_deriv' (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun x => x ^ l) (l * x ^ l / x) x := by
  have := hasDerivAt_pow l x
  convert this using 1
  rcases l with _ | l
  · simp
  · rw [pow_succ]; field_simp; ring

theorem u_deriv (x : ℝ) : HasDerivAt (u n l) (u1 n l x) x := by
  have := (hasDerivAt_pow (l + 1) x).mul (v_deriv n l x)
  convert this using 1; simp [u1]

theorem u1_deriv (x : ℝ) (hx : x ≠ 0) : HasDerivAt (u1 n l) (u2 n l x) x := by
  have h1 := ((pow_deriv' l x hx).const_mul ((l : ℝ) + 1)).mul (v_deriv n l x)
  have h2 := (hasDerivAt_pow (l + 1) x).mul (v1_deriv n l x)
  have := h1.add h2
  convert this using 1
  simp only [u2, Nat.add_sub_cancel]; push_cast; ring

/-- **Hydrogen, every `n` and every `l < n`**: `u'' = (l(l+1)/r² − 2/r + 1/n²) u`, i.e. the
energy is `Eₙ = −1/(2n²)` independently of `l`. -/
theorem radial_equation (hl : l < n) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (u n l) (u1 n l x) x ∧ HasDerivAt (u1 n l) (u2 n l x) x ∧
      u2 n l x = ((l : ℝ) * (l + 1) / x ^ 2 - 2 / x + 1 / (n : ℝ) ^ 2) * u n l x := by
  refine ⟨u_deriv n l x, u1_deriv n l x hx.ne', ?_⟩
  have hn : 0 < n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (N n l : ℝ) = n - l - 1 := by
    have : N n l + l + 1 = n := by simp only [N]; omega
    have h := congrArg (fun m : ℕ => (m : ℝ)) this
    push_cast at h; linarith
  have hQ := congrArg (eval x) (laguerre_ode n l hn)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hQ
  rw [hN] at hQ
  have key : u2 n l x - ((l : ℝ) * (l + 1) / x ^ 2 - 2 / x + 1 / (n : ℝ) ^ 2) * u n l x =
      x ^ l * exp (-x / n) * (x * (derivative (derivative (P n l))).eval x
        + 2 * ((l : ℝ) + 1) * (derivative (P n l)).eval x
        - 2 / n * (x * (derivative (P n l)).eval x)
        + 2 * ((n : ℝ) - l - 1) / n * (P n l).eval x) := by
    simp only [u2, u, v, v1, v2, pow_succ]
    field_simp; ring
  rw [hQ, mul_zero] at key
  linarith

/-- The ground state `n = 1, l = 0` has `P = 1`: `u = r e^{−r}`. -/
theorem ground_state_poly : P 1 0 = 1 := by
  simp [P, N, c]

end FormalPhys.HydrogenFull
