import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Three-loop renormalization group: scheme dependence and the Banks–Zaks fixed point

Write the beta function of a coupling `a` (e.g. `a = g²/16π²`) through three loops as
`β a = -b₀ a² + b₁ a³ + b₂ a⁴`.

* `scheme_change`: under a coupling redefinition `a' = a + c a²` the flow
  `da'/dt = (1 + 2ca) β a` has the same `b₀, b₁` and a new
  `b₂' = b₂ - c b₁ + c² b₀`, exactly, up to terms of order `a⁵`. The one- and two-loop
  coefficients are universal; from three loops on they depend on the scheme.
* `fixed_point`: when `b₀, b₁ > 0` (asymptotic freedom with a positive two-loop term, the
  Banks–Zaks regime) and `D = b₁² + 4 b₀ b₂ > 0`, the coupling
  `a* = 2b₀/(b₁ + √D)` is a positive zero of `β` (`astar_pos`, `beta_astar`).
* `ir_attractive`: the slope there is `β'(a*) = a*² √D > 0`, so the fixed point attracts
  the flow in the infrared.
* `three_loop_shift`: `a* - b₀/b₁ = -b₂ a*²/b₁`; the three-loop term moves the two-loop
  fixed point by an amount of order `b₀²`, and `two_loop_limit` recovers `a* = b₀/b₁`
  when `b₂ = 0`.
-/

noncomputable section

namespace FormalPhys.RGThreeLoop

/-- The three-loop beta function. -/
def β (b₀ b₁ b₂ a : ℝ) : ℝ := -b₀ * a ^ 2 + b₁ * a ^ 3 + b₂ * a ^ 4

/-- The transformed three-loop coefficient under `a' = a + c a²`. -/
def b₂' (b₀ b₁ b₂ c : ℝ) : ℝ := b₂ - c * b₁ + c ^ 2 * b₀

/-- Scheme change: the flow of `a' = a + c a²` agrees with the three-loop beta function
with coefficients `b₀, b₁, b₂'` up to an explicit remainder of order `a⁵`. -/
theorem scheme_change (b₀ b₁ b₂ c a : ℝ) :
    (1 + 2 * c * a) * β b₀ b₁ b₂ a - β b₀ b₁ (b₂' b₀ b₁ b₂ c) (a + c * a ^ 2) =
      a ^ 5 * (-a ^ 3 * b₀ * c ^ 6 + a ^ 3 * b₁ * c ^ 5 - a ^ 3 * b₂ * c ^ 4
        - 4 * a ^ 2 * b₀ * c ^ 5 + 4 * a ^ 2 * b₁ * c ^ 4 - 4 * a ^ 2 * b₂ * c ^ 3
        - 6 * a * b₀ * c ^ 4 + 5 * a * b₁ * c ^ 3 - 6 * a * b₂ * c ^ 2
        - 4 * b₀ * c ^ 3 + b₁ * c ^ 2 - 2 * b₂ * c) := by
  unfold β b₂'; ring

/-- Completing the square: for `b₀ ≠ 0`, `b₂' = b₀ (c - b₁/(2b₀))² + b₂ - b₁²/(4b₀)`.
So for `b₀ > 0` no redefinition `a' = a + c a²` pushes the three-loop coefficient below
`b₂ - b₁²/(4b₀)`, attained at `c = b₁/(2b₀)`. -/
theorem scheme_invariant (b₀ b₁ b₂ c : ℝ) (h : b₀ ≠ 0) :
    b₂' b₀ b₁ b₂ c = b₀ * (c - b₁ / (2 * b₀)) ^ 2 - (b₁ ^ 2 - 4 * b₀ * b₂) / (4 * b₀) := by
  unfold b₂'; field_simp; ring

/-- The discriminant `D = b₁² + 4 b₀ b₂`. -/
def D (b₀ b₁ b₂ : ℝ) : ℝ := b₁ ^ 2 + 4 * b₀ * b₂

/-- The three-loop Banks–Zaks fixed point. -/
def astar (b₀ b₁ b₂ : ℝ) : ℝ := 2 * b₀ / (b₁ + Real.sqrt (D b₀ b₁ b₂))

section

variable {b₀ b₁ b₂ : ℝ}

lemma denom_pos (h₁ : 0 < b₁) : 0 < b₁ + Real.sqrt (D b₀ b₁ b₂) :=
  add_pos_of_pos_of_nonneg h₁ (Real.sqrt_nonneg _)

lemma astar_mul (h₁ : 0 < b₁) :
    astar b₀ b₁ b₂ * (b₁ + Real.sqrt (D b₀ b₁ b₂)) = 2 * b₀ := by
  unfold astar; field_simp [(denom_pos (b₀ := b₀) (b₂ := b₂) h₁).ne']

theorem astar_pos (h₀ : 0 < b₀) (h₁ : 0 < b₁) : 0 < astar b₀ b₁ b₂ :=
  div_pos (by linarith) (denom_pos h₁)

/-- `a*` solves the fixed-point quadratic `b₂ a² + b₁ a - b₀ = 0`. -/
theorem quadratic (h₁ : 0 < b₁) (hD : 0 ≤ D b₀ b₁ b₂) :
    b₂ * astar b₀ b₁ b₂ ^ 2 + b₁ * astar b₀ b₁ b₂ - b₀ = 0 := by
  have ha := astar_mul (b₀ := b₀) (b₂ := b₂) h₁
  have hs := Real.mul_self_sqrt hD
  have hpos := denom_pos (b₀ := b₀) (b₂ := b₂) h₁
  set s := Real.sqrt (D b₀ b₁ b₂)
  set a := astar b₀ b₁ b₂
  have key : (b₂ * a ^ 2 + b₁ * a - b₀) * (b₁ + s) ^ 2 = 0 := by
    unfold D at hs
    linear_combination (b₂ * (a * (b₁ + s) + 2 * b₀) + b₁ * (b₁ + s)) * ha + (-b₀) * hs
  rcases mul_eq_zero.1 key with h | h
  · exact h
  · exact absurd h (pow_ne_zero 2 hpos.ne')

/-- `a*` is a zero of the beta function. -/
theorem beta_astar (h₁ : 0 < b₁) (hD : 0 ≤ D b₀ b₁ b₂) : β b₀ b₁ b₂ (astar b₀ b₁ b₂) = 0 := by
  have hq := quadratic h₁ hD
  unfold β
  linear_combination (astar b₀ b₁ b₂ ^ 2) * hq

/-- The derivative of the three-loop beta function. -/
theorem hasDerivAt_β (b₀ b₁ b₂ a : ℝ) :
    HasDerivAt (β b₀ b₁ b₂) (-2 * b₀ * a + 3 * b₁ * a ^ 2 + 4 * b₂ * a ^ 3) a := by
  unfold β
  have h2 := (hasDerivAt_pow 2 a).const_mul (-b₀)
  have h3 := (hasDerivAt_pow 3 a).const_mul b₁
  have h4 := (hasDerivAt_pow 4 a).const_mul b₂
  convert (h2.add h3).add h4 using 1
  push_cast; ring

/-- Infrared attraction: `β'(a*) = a*² √D`, positive when `D > 0`. -/
theorem ir_attractive (h₀ : 0 < b₀) (h₁ : 0 < b₁) (hD : 0 < D b₀ b₁ b₂) :
    HasDerivAt (β b₀ b₁ b₂)
      (astar b₀ b₁ b₂ ^ 2 * Real.sqrt (D b₀ b₁ b₂)) (astar b₀ b₁ b₂) ∧
      0 < astar b₀ b₁ b₂ ^ 2 * Real.sqrt (D b₀ b₁ b₂) := by
  have hq := quadratic h₁ hD.le
  have ha := astar_mul (b₀ := b₀) (b₂ := b₂) h₁
  refine ⟨?_, by have := astar_pos (b₂ := b₂) h₀ h₁; positivity⟩
  convert hasDerivAt_β b₀ b₁ b₂ (astar b₀ b₁ b₂) using 1
  linear_combination (-4 * astar b₀ b₁ b₂) * hq + (astar b₀ b₁ b₂) * ha

/-- The three-loop shift of the two-loop fixed point. -/
theorem three_loop_shift (h₁ : 0 < b₁) (hD : 0 ≤ D b₀ b₁ b₂) :
    astar b₀ b₁ b₂ - b₀ / b₁ = -b₂ * astar b₀ b₁ b₂ ^ 2 / b₁ := by
  have hq := quadratic h₁ hD
  field_simp
  linear_combination hq

/-- With no three-loop term the fixed point is the two-loop value `b₀ / b₁`. -/
theorem two_loop_limit (h₁ : 0 < b₁) (hD : 0 ≤ D b₀ b₁ 0) :
    astar b₀ b₁ 0 = b₀ / b₁ := by
  have := three_loop_shift h₁ hD
  simp at this
  linarith

end

end FormalPhys.RGThreeLoop
