import Mathlib

/-!
# Electrostatics: the Coulomb potential is harmonic

`φ(x, y, z) = 1/√(x² + y² + z²)` satisfies Laplace's equation
`∂²φ/∂x² + ∂²φ/∂y² + ∂²φ/∂z² = 0` at every point other than the origin, with the second
partial derivatives taken as genuine iterated `deriv`s. This is Gauss's law in vacuum
(`∇·E = 0` with `E = −∇φ`), and the starting point of the multipole expansion.
-/

open Real Filter Topology

noncomputable section

namespace FormalPhys.Coulomb

theorem d1 (c x : ℝ) (h : 0 < x ^ 2 + c) :
    HasDerivAt (fun x => 1 / √(x ^ 2 + c)) (-x / √(x ^ 2 + c) ^ 3) x := by
  have hs : √(x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have := (((hasDerivAt_pow 2 x).add_const c).sqrt h.ne').inv hs
  have hr2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt h.le
  simp only [one_div]
  convert this using 1
  field_simp
  linear_combination (-2 * x * √(x ^ 2 + c)) * hr2

theorem d2 (c x : ℝ) (h : 0 < x ^ 2 + c) :
    HasDerivAt (fun x => -x / √(x ^ 2 + c) ^ 3)
      (-1 / √(x ^ 2 + c) ^ 3 + 3 * x ^ 2 / √(x ^ 2 + c) ^ 5) x := by
  have hs : √(x ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have := (hasDerivAt_id x).neg.div ((((hasDerivAt_pow 2 x).add_const c).sqrt h.ne').pow 3)
    (pow_ne_zero 3 hs)
  have hr2 : √(x ^ 2 + c) ^ 2 = x ^ 2 + c := Real.sq_sqrt h.le
  convert this using 1
  field_simp
  linear_combination (6 * x ^ 2 * √(x ^ 2 + c) ^ 8) * hr2

/-- Second derivative of `1/√(x² + c)`, as an iterated `deriv`. -/
theorem second_partial (c x : ℝ) (h : 0 < x ^ 2 + c) :
    deriv (deriv (fun x => 1 / √(x ^ 2 + c))) x =
      -1 / √(x ^ 2 + c) ^ 3 + 3 * x ^ 2 / √(x ^ 2 + c) ^ 5 := by
  have ev : ∀ᶠ x' in 𝓝 x, 0 < x' ^ 2 + c :=
    continuousAt_const.eventually_lt ((continuous_pow 2).add continuous_const).continuousAt h
  have heq : deriv (fun x => 1 / √(x ^ 2 + c)) =ᶠ[𝓝 x] fun x => -x / √(x ^ 2 + c) ^ 3 := by
    filter_upwards [ev] with x' hx' using (d1 c x' hx').deriv
  rw [heq.deriv_eq, (d2 c x h).deriv]

def φ (x y z : ℝ) : ℝ := 1 / √(x ^ 2 + y ^ 2 + z ^ 2)

/-- **Laplace's equation** `Δ(1/r) = 0` away from the origin. -/
theorem coulomb_harmonic (x y z : ℝ) (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    deriv (deriv (fun x' => φ x' y z)) x + deriv (deriv (fun y' => φ x y' z)) y +
      deriv (deriv (fun z' => φ x y z')) z = 0 := by
  set S := x ^ 2 + y ^ 2 + z ^ 2 with hSdef
  have ex : (fun x' => φ x' y z) = fun x' => 1 / √(x' ^ 2 + (y ^ 2 + z ^ 2)) := by
    funext x'; simp only [φ]; ring_nf
  have ey : (fun y' => φ x y' z) = fun y' => 1 / √(y' ^ 2 + (x ^ 2 + z ^ 2)) := by
    funext y'; simp only [φ]; ring_nf
  have ez : (fun z' => φ x y z') = fun z' => 1 / √(z' ^ 2 + (x ^ 2 + y ^ 2)) := by
    funext z'; simp only [φ]; ring_nf
  have sx : x ^ 2 + (y ^ 2 + z ^ 2) = S := by rw [hSdef]; ring
  have sy : y ^ 2 + (x ^ 2 + z ^ 2) = S := by rw [hSdef]; ring
  have sz : z ^ 2 + (x ^ 2 + y ^ 2) = S := by rw [hSdef]; ring
  rw [ex, ey, ez, second_partial _ _ (by rw [sx]; exact h), second_partial _ _ (by rw [sy]; exact h),
    second_partial _ _ (by rw [sz]; exact h), sx, sy, sz]
  have hr2 : √S ^ 2 = S := Real.sq_sqrt h.le
  field_simp
  linear_combination (-3 * √S ^ 3) * hr2

end FormalPhys.Coulomb
