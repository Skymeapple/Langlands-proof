import Mathlib

/-!
# Mode functions for every half-integer index `ν = n + 1/2`

In terms of `x = −kτ`, the Mukhanov–Sasaki equation of a mode with index `ν` is
`w'' + (1 − (ν² − 1/4)/x²) w = 0`. Its Hankel-function solutions are elementary when
`ν = n + 1/2`, where `ν² − 1/4 = n(n+1)`:

  `w(x) = e^{−ix} Σ_{j=0}^{n} c_j x^{−j}`,  `c₀ = 1`,
  `c_{j+1} = i (j(j+1) − n(n+1)) c_j / (2(j+1))`.

The recursion stops by itself: `c_{n+1} = 0` (`c_succ_n`). `mode_equation` proves that `w`
solves the equation for **every** `n`. The cases `n = 0` (`ν = 1/2`, conformal coupling) and
`n = 1` (`ν = 3/2`, the massless de Sitter mode `e^{−ix}(1 − i/x)` of `Inflation.lean`) are
`mode_half` and `mode_three_halves`.
-/

open Complex Finset

namespace FormalPhys.HankelModes

/-- The coefficients of the terminating series. -/
noncomputable def c (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => I * (((j : ℂ) * (j + 1)) - (n : ℂ) * (n + 1)) * c n j / (2 * (j + 1))

theorem c_succ (n j : ℕ) :
    (((j : ℂ) * (j + 1)) - (n : ℂ) * (n + 1)) * c n j = -(2 * I * (j + 1) * c n (j + 1)) := by
  simp only [c]
  have h : (2 : ℂ) * (j + 1) ≠ 0 := by
    have : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    exact mul_ne_zero two_ne_zero this
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- The series terminates: `c_{n+1} = 0`. -/
theorem c_succ_n (n : ℕ) : c n (n + 1) = 0 := by
  simp [c]

/-- The polynomial part `P(x) = Σ c_j x^{−j}`. -/
noncomputable def P (n : ℕ) (x : ℝ) : ℂ := ∑ j in range (n + 1), c n j * ((x⁻¹ ^ j : ℝ) : ℂ)
/-- `Q(x) = Σ j c_j x^{−(j+1)}`, so that `P' = −Q`. -/
noncomputable def Q (n : ℕ) (x : ℝ) : ℂ :=
  ∑ j in range (n + 1), (j : ℂ) * c n j * ((x⁻¹ ^ (j + 1) : ℝ) : ℂ)
/-- `R(x) = Σ j(j+1) c_j x^{−(j+2)}`, so that `Q' = −R`. -/
noncomputable def R (n : ℕ) (x : ℝ) : ℂ :=
  ∑ j in range (n + 1), (j : ℂ) * (j + 1) * c n j * ((x⁻¹ ^ (j + 2) : ℝ) : ℂ)

/-- The mode function. -/
noncomputable def w (n : ℕ) (x : ℝ) : ℂ := exp (-(x * I)) * P n x

lemma hasDerivAt_inv_pow (j : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹ ^ j) (-(j * x⁻¹ ^ (j + 1))) x := by
  have := (hasDerivAt_inv hx).pow j
  convert this using 1
  rcases j with _ | j
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast
    rw [show (x ^ 2)⁻¹ = x⁻¹ ^ 2 by rw [inv_pow]]; ring

lemma hasDerivAt_term (a : ℂ) (j : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => a * ((x⁻¹ ^ j : ℝ) : ℂ)) (-(a * j * ((x⁻¹ ^ (j + 1) : ℝ) : ℂ))) x := by
  have := ((hasDerivAt_inv_pow j x hx).ofReal_comp).const_mul a
  convert this using 1
  push_cast; ring

theorem hasDerivAt_P (n : ℕ) (x : ℝ) (hx : x ≠ 0) : HasDerivAt (P n) (-Q n x) x := by
  have := HasDerivAt.sum (u := range (n + 1)) (fun j _ => hasDerivAt_term (c n j) j x hx)
  unfold P Q
  convert this using 1
  rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; ring

theorem hasDerivAt_Q (n : ℕ) (x : ℝ) (hx : x ≠ 0) : HasDerivAt (Q n) (-R n x) x := by
  have := HasDerivAt.sum (u := range (n + 1))
    (fun j _ => hasDerivAt_term ((j : ℂ) * c n j) (j + 1) x hx)
  unfold Q R
  convert this using 1
  rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; push_cast; ring

lemma hasDerivAt_e (x : ℝ) : HasDerivAt (fun x : ℝ => exp (-(x * I))) (exp (-(x * I)) * (-I)) x := by
  have h : HasDerivAt (fun x : ℝ => -((x : ℂ) * I)) (-I) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).comp_ofReal.mul_const I).neg
  exact h.cexp

/-- The telescoping identity behind the recursion. -/
theorem key_sum (n : ℕ) (z : ℝ) :
    ∑ j in range (n + 1), (2 * I * j * c n j * ((z ^ (j + 1) : ℝ) : ℂ)
      + (((j : ℂ) * (j + 1)) - (n : ℂ) * (n + 1)) * c n j * ((z ^ (j + 2) : ℝ) : ℂ)) = 0 := by
  set a : ℕ → ℂ := fun j => 2 * I * j * c n j * ((z ^ (j + 1) : ℝ) : ℂ)
  have hterm : ∀ j, 2 * I * j * c n j * ((z ^ (j + 1) : ℝ) : ℂ)
      + (((j : ℂ) * (j + 1)) - (n : ℂ) * (n + 1)) * c n j * ((z ^ (j + 2) : ℝ) : ℂ)
      = a j - a (j + 1) := by
    intro j
    simp only [a]
    rw [c_succ n j]
    push_cast; ring
  rw [sum_congr rfl (fun j _ => hterm j), sum_range_sub']
  simp [a, c_succ_n]

/-- **The half-integer mode equation:** `w'' + (1 − n(n+1)/x²) w = 0` for every `n`. -/
theorem mode_equation (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (w n) (exp (-(x * I)) * (-I * P n x - Q n x)) x ∧
    HasDerivAt (fun x : ℝ => exp (-(x * I)) * (-I * P n x - Q n x))
      (exp (-(x * I)) * (-P n x + 2 * I * Q n x + R n x)) x ∧
    exp (-(x * I)) * (-P n x + 2 * I * Q n x + R n x)
      + (1 - (n : ℂ) * (n + 1) / (x : ℂ) ^ 2) * w n x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · convert (hasDerivAt_e x).mul (hasDerivAt_P n x hx) using 1; ring
  · have := (hasDerivAt_e x).mul (((hasDerivAt_P n x hx).const_mul (-I)).sub (hasDerivAt_Q n x hx))
    convert this using 1
    linear_combination (-(exp (-(x * I)) * P n x)) * I_sq
  · have hk := key_sum n x⁻¹
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hsum : 2 * I * Q n x + R n x - (n : ℂ) * (n + 1) / (x : ℂ) ^ 2 * P n x = 0 := by
      rw [← hk]
      simp only [Q, R, P, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, div_eq_mul_inv]
      apply sum_congr rfl; intro j _
      push_cast
      field_simp
      ring
    simp only [w]
    linear_combination exp (-(x * I)) * hsum

/-- `ν = 1/2`: the conformally coupled mode is the plane wave `e^{−ix}`. -/
theorem mode_half (x : ℝ) : w 0 x = exp (-(x * I)) := by
  simp [w, P, c]

/-- `ν = 3/2`: the massless de Sitter mode `e^{−ix}(1 − i/x)`. -/
theorem mode_three_halves (x : ℝ) : w 1 x = exp (-(x * I)) * (1 - I / x) := by
  simp only [w, P, sum_range_succ, sum_range_zero, c]
  push_cast
  ring_nf

end FormalPhys.HankelModes
