import Mathlib

/-!
# Two-loop running of a gauge coupling

At two loops, `g' = β(g) = −g³(b₀ + b₁g²)` (`t = log μ`). For `g > 0`, `b₀ > 0`, `b₀ + b₁g² > 0`:

* `invariant`: the function
  `T(g) = 1/(2b₀g²) + (b₁/b₀²) log g − (b₁/(2b₀²)) log(b₀ + b₁g²)`
  has `T'(g) = 1/β(g)`, so along every solution `T(g(t)) − t` is constant
  (`two_loop_lambda`): this is the two-loop `Λ` parameter, the exact implicit solution;
* `one_loop_limit`: for `b₁ = 0` it reduces to the one-loop `1/(2b₀g²)`;
* `decreasing`: `g' < 0`, so the coupling decreases towards the ultraviolet (asymptotic freedom
  persists at two loops when `b₀ + b₁g² > 0`).
-/

open Real

namespace FormalPhys.RGTwoLoop

noncomputable def β (b₀ b₁ g : ℝ) : ℝ := -g ^ 3 * (b₀ + b₁ * g ^ 2)

noncomputable def T (b₀ b₁ g : ℝ) : ℝ :=
  1 / (2 * b₀ * g ^ 2) + b₁ / b₀ ^ 2 * log g - b₁ / (2 * b₀ ^ 2) * log (b₀ + b₁ * g ^ 2)

/-- `T'(g) = 1/β(g)`. -/
theorem invariant (b₀ b₁ g : ℝ) (hb : 0 < b₀) (hg : 0 < g) (hD : 0 < b₀ + b₁ * g ^ 2) :
    HasDerivAt (T b₀ b₁) (1 / β b₀ b₁ g) g := by
  have h1 : HasDerivAt (fun g : ℝ => 1 / (2 * b₀ * g ^ 2)) (-(2 * b₀ * (2 * g)) / (2 * b₀ * g ^ 2) ^ 2) g := by
    have := ((hasDerivAt_pow 2 g).const_mul (2 * b₀)).inv (by positivity)
    simpa [one_div] using this
  have h2 : HasDerivAt (fun g : ℝ => b₁ / b₀ ^ 2 * log g) (b₁ / b₀ ^ 2 * g⁻¹) g :=
    (hasDerivAt_log hg.ne').const_mul _
  have h3 : HasDerivAt (fun g : ℝ => b₁ / (2 * b₀ ^ 2) * log (b₀ + b₁ * g ^ 2))
      (b₁ / (2 * b₀ ^ 2) * ((b₁ * (2 * g)) / (b₀ + b₁ * g ^ 2))) g := by
    have hin : HasDerivAt (fun g : ℝ => b₀ + b₁ * g ^ 2) (b₁ * (2 * g)) g := by
      simpa using ((hasDerivAt_pow 2 g).const_mul b₁).const_add b₀
    exact (hin.log hD.ne').const_mul _
  convert (h1.add h2).sub h3 using 1
  simp only [β]
  field_simp
  ring

/-- **The two-loop `Λ` parameter:** along a solution `g' = β(g)`, `T(g(t)) − t` is constant. -/
theorem two_loop_lambda (b₀ b₁ : ℝ) (hb : 0 < b₀) (g : ℝ → ℝ)
    (hgd : ∀ t, HasDerivAt g (β b₀ b₁ (g t)) t) (hpos : ∀ t, 0 < g t)
    (hD : ∀ t, 0 < b₀ + b₁ * g t ^ 2) (s t : ℝ) :
    T b₀ b₁ (g t) - t = T b₀ b₁ (g s) - s := by
  have hd : ∀ t, HasDerivAt (fun t => T b₀ b₁ (g t) - t) 0 t := by
    intro t
    have hβ : β b₀ b₁ (g t) ≠ 0 := by
      simp only [β]
      have := pow_pos (hpos t) 3
      have := hD t
      intro h; nlinarith [mul_pos (pow_pos (hpos t) 3) (hD t)]
    have := ((invariant b₀ b₁ (g t) hb (hpos t) (hD t)).comp t (hgd t)).sub (hasDerivAt_id t)
    convert this using 1
    field_simp
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-- **One-loop limit.** -/
theorem one_loop_limit (b₀ g : ℝ) : T b₀ 0 g = 1 / (2 * b₀ * g ^ 2) := by
  simp [T]

/-- **Asymptotic freedom at two loops:** the coupling strictly decreases. -/
theorem decreasing (b₀ b₁ g : ℝ) (hg : 0 < g) (hD : 0 < b₀ + b₁ * g ^ 2) : β b₀ b₁ g < 0 := by
  simp only [β]
  have := mul_pos (pow_pos hg 3) hD
  linarith

end FormalPhys.RGTwoLoop
