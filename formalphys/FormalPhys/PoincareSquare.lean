import Mathlib

/-!
# The Poincaré inequality on the unit square

The step from 1-D to higher-dimensional `H¹₀` theory rests on the Poincaré inequality, which
makes the Dirichlet energy `∫|∇u|²` a norm equivalent to the full `H¹` norm on functions
vanishing on the boundary. For `C¹` functions on `[0,1]²` vanishing on the edge `x = 0`:

* `cauchy_schwarz`: `(∫ₐᵇ f g)² ≤ ∫ₐᵇ f² · ∫ₐᵇ g²`, by the discriminant of `∫(f + t g)² ≥ 0`;
* `sq_le`: `u(x)² ≤ x ∫₀ˣ u'² ≤ ∫₀¹ u'²` for `u(0) = 0` (the 1-D Sobolev bound);
* `poincare_1d`: `∫₀¹ u² ≤ ∫₀¹ u'²`;
* `poincare_square`: **`∫₀¹∫₀¹ u² ≤ ∫₀¹∫₀¹ (∂ₓu)²`**, by the 1-D inequality on each
  horizontal line;
* `poincare_gradient`: `∫∫ u² ≤ ∫∫ |∇u|²`;
* `coercive`: **`∫∫ (u² + |∇u|²) ≤ 2 ∫∫ |∇u|²`**, the coercivity that lets the Lax–Milgram
  theorem (`LaxMilgram.lean`) solve `−Δu = f` weakly once `H¹₀` is built as a completion;
* `vanish_of_grad_zero`: if `∂ₓu ≡ 0` on the square then `u ≡ 0` there (uniqueness for the
  Dirichlet problem).
-/

open intervalIntegral

namespace FormalPhys.PoincareSquare

theorem cauchy_schwarz {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x in a..b, g x ^ 2) * t * t + (2 * ∫ x in a..b, f x * g x) * t
      + ∫ x in a..b, f x ^ 2 := by
    intro t
    have e : ∫ x in a..b, (f x + t * g x) ^ 2 = (∫ x in a..b, g x ^ 2) * t * t
        + (2 * ∫ x in a..b, f x * g x) * t + ∫ x in a..b, f x ^ 2 := by
      have e1 : ∀ x, (f x + t * g x) ^ 2 = (t * t * g x ^ 2 + 2 * t * (f x * g x)) + f x ^ 2 :=
        fun x => by ring
      simp_rw [e1]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
      · ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← e]
    exact integral_nonneg hab fun x _ => sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem sq_le {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (h0 : u 0 = 0) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    u x ^ 2 ≤ ∫ s in (0 : ℝ)..1, u' s ^ 2 := by
  have hftc : ∫ s in (0 : ℝ)..x, u' s = u x := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hu s) (hu'.intervalIntegrable _ _), h0,
      sub_zero]
  have hcs := cauchy_schwarz (f := fun _ => (1 : ℝ)) continuous_const hu' hx0
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, sub_zero] at hcs
  rw [hftc] at hcs
  have hmono : ∫ s in (0 : ℝ)..x, u' s ^ 2 ≤ ∫ s in (0 : ℝ)..1, u' s ^ 2 :=
    integral_mono_interval le_rfl hx0 hx1 (Filter.Eventually.of_forall fun s => sq_nonneg _)
      ((hu'.pow 2).intervalIntegrable _ _)
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, u' s ^ 2 := integral_nonneg hx0 fun s _ => sq_nonneg _
  nlinarith

theorem poincare_1d {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (h0 : u 0 = 0) : ∫ x in (0 : ℝ)..1, u x ^ 2 ≤ ∫ x in (0 : ℝ)..1, u' x ^ 2 := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  calc ∫ x in (0 : ℝ)..1, u x ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, u' s ^ 2) :=
        by
          apply integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
          intro x hx
          exact sq_le hu hu' h0 hx.1 hx.2
    _ = ∫ x in (0 : ℝ)..1, u' x ^ 2 := by simp

/-- **Poincaré inequality on the unit square.** -/
theorem poincare_square {u ux : ℝ → ℝ → ℝ} (hu : ∀ x y, HasDerivAt (fun x => u x y) (ux x y) x)
    (hcu : Continuous (Function.uncurry u)) (hcx : Continuous (Function.uncurry ux))
    (h0 : ∀ y, u 0 y = 0) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, u x y ^ 2 ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ux x y ^ 2 := by
  have c1 : Continuous fun y => ∫ x in (0 : ℝ)..1, u x y ^ 2 :=
    continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => u x y ^ 2)
      ((hcu.comp continuous_swap).pow 2) 0 1
  have c2 : Continuous fun y => ∫ x in (0 : ℝ)..1, ux x y ^ 2 :=
    continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => ux x y ^ 2)
      ((hcx.comp continuous_swap).pow 2) 0 1
  refine integral_mono_on zero_le_one (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    fun y _ => poincare_1d (hu · y) ?_ (h0 y)
  exact hcx.comp (continuous_id.prod_mk continuous_const)

lemma cont_sq_int {v : ℝ → ℝ → ℝ} (hv : Continuous (Function.uncurry v)) :
    Continuous fun y => ∫ x in (0 : ℝ)..1, v x y ^ 2 :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => v x y ^ 2)
    ((hv.comp continuous_swap).pow 2) 0 1

theorem poincare_gradient {u ux uy : ℝ → ℝ → ℝ}
    (hu : ∀ x y, HasDerivAt (fun x => u x y) (ux x y) x)
    (hcu : Continuous (Function.uncurry u)) (hcx : Continuous (Function.uncurry ux))
    (hcy : Continuous (Function.uncurry uy)) (h0 : ∀ y, u 0 y = 0) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, u x y ^ 2 ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (ux x y ^ 2 + uy x y ^ 2) := by
  refine (poincare_square hu hcu hcx h0).trans ?_
  have c3 : Continuous fun y => ∫ x in (0 : ℝ)..1, (ux x y ^ 2 + uy x y ^ 2) :=
    continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => ux x y ^ 2 + uy x y ^ 2)
      (((hcx.comp continuous_swap).pow 2).add ((hcy.comp continuous_swap).pow 2)) 0 1
  refine integral_mono_on zero_le_one ((cont_sq_int hcx).intervalIntegrable _ _)
    (c3.intervalIntegrable _ _) fun y _ => ?_
  have hx : Continuous fun x => ux x y := hcx.comp (continuous_id.prod_mk continuous_const)
  have hy : Continuous fun x => uy x y := hcy.comp (continuous_id.prod_mk continuous_const)
  exact integral_mono_on zero_le_one ((hx.pow 2).intervalIntegrable _ _)
    (((hx.pow 2).add (hy.pow 2)).intervalIntegrable _ _)
    fun x _ => le_add_of_nonneg_right (sq_nonneg _)

/-- **Coercivity of the Dirichlet energy**: the `H¹` norm is at most twice the energy. -/
theorem coercive {u ux uy : ℝ → ℝ → ℝ}
    (hu : ∀ x y, HasDerivAt (fun x => u x y) (ux x y) x)
    (hcu : Continuous (Function.uncurry u)) (hcx : Continuous (Function.uncurry ux))
    (hcy : Continuous (Function.uncurry uy)) (h0 : ∀ y, u 0 y = 0) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (u x y ^ 2 + (ux x y ^ 2 + uy x y ^ 2)) ≤
      2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (ux x y ^ 2 + uy x y ^ 2) := by
  have hP := poincare_gradient hu hcu hcx hcy h0
  have hsplit : ∀ y, ∫ x in (0 : ℝ)..1, (u x y ^ 2 + (ux x y ^ 2 + uy x y ^ 2)) =
      (∫ x in (0 : ℝ)..1, u x y ^ 2) + ∫ x in (0 : ℝ)..1, (ux x y ^ 2 + uy x y ^ 2) := by
    intro y
    have h1 : Continuous fun x => u x y := hcu.comp (continuous_id.prod_mk continuous_const)
    have hx : Continuous fun x => ux x y := hcx.comp (continuous_id.prod_mk continuous_const)
    have hy : Continuous fun x => uy x y := hcy.comp (continuous_id.prod_mk continuous_const)
    exact integral_add ((h1.pow 2).intervalIntegrable _ _)
      (((hx.pow 2).add (hy.pow 2)).intervalIntegrable _ _)
  have c3 : Continuous fun y => ∫ x in (0 : ℝ)..1, (ux x y ^ 2 + uy x y ^ 2) :=
    continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => ux x y ^ 2 + uy x y ^ 2)
      (((hcx.comp continuous_swap).pow 2).add ((hcy.comp continuous_swap).pow 2)) 0 1
  simp_rw [hsplit]
  rw [integral_add ((cont_sq_int hcu).intervalIntegrable _ _) (c3.intervalIntegrable _ _)]
  linarith

/-- If `∂ₓu ≡ 0` on the square, `u` vanishes there. -/
theorem vanish_of_grad_zero {u ux : ℝ → ℝ → ℝ}
    (hu : ∀ x y, HasDerivAt (fun x => u x y) (ux x y) x)
    (hcx : Continuous (Function.uncurry ux)) (h0 : ∀ y, u 0 y = 0)
    (hz : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → ux x y = 0) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    u x y = 0 := by
  have hc : Continuous fun x => ux x y := hcx.comp (continuous_id.prod_mk continuous_const)
  have h := sq_le (hu · y) hc (h0 y) hx.1 hx.2
  have h2 : ∫ s in (0 : ℝ)..1, ux s y ^ 2 = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs; simp [hz s y hs]]
    simp
  rw [h2] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (sq_nonneg _))

end FormalPhys.PoincareSquare
