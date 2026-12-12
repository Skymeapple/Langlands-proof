import FormalPhys.DeficiencyRange

/-!
# Von Neumann's criterion: vanishing deficiency implies self-adjointness

For a symmetric operator `T`, a vector `y` is in the domain of the adjoint with `T* y = w` when
`⟨T z, y⟩ = ⟨z, w⟩` for every `z` in the domain of `T`. This module proves the basic criterion
of self-adjointness: **if `ran(T + i) = ran(T − i) = H` (both deficiency indices vanish), every
such `y` already lies in the domain of `T` with `T y = w`**, so `T* = T`. Combined with
`DeficiencyRange.lean` (the ranges are closed), it reduces self-adjointness to the vanishing of
the deficiency spaces `ker(T* ∓ i)`.

* `self_adjoint`: the criterion.
-/

open Complex

namespace FormalPhys.SelfAdjointCriterion

open FormalPhys.UnboundedCayley FormalPhys.DeficiencyRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

variable {T : H →ₗ.[ℂ] H}

/-- **Von Neumann's criterion.** -/
theorem self_adjoint (hT : Symmetric T) (hp : Function.Surjective (A T 1))
    (hm : Function.Surjective (A T (-1))) {y w : H}
    (hy : ∀ z : T.domain, ⟪T z, y⟫ = ⟪(z : H), w⟫) :
    ∃ x : T.domain, (x : H) = y ∧ T x = w := by
  -- solve `(T − i)x = w − i y`
  obtain ⟨x, hx⟩ := hm (w - I • y)
  simp only [A, ofReal_neg, ofReal_one, neg_mul, one_mul, neg_smul] at hx
  -- `y − x` is orthogonal to `ran(T + i) = H`
  have horth : ∀ z : T.domain, ⟪A T 1 z, y - x⟫ = 0 := by
    intro z
    have h1 : ⟪A T 1 z, y⟫ = ⟪(z : H), w - I • y⟫ := by
      simp only [A, ofReal_one, one_mul, inner_add_left, inner_smul_left, hy z, inner_sub_right,
        inner_smul_right, conj_I]
      ring
    have h2 : ⟪A T 1 z, (x : H)⟫ = ⟪(z : H), w - I • y⟫ := by
      rw [← hx]
      simp only [A, ofReal_one, one_mul, inner_add_left, inner_smul_left, conj_I,
        inner_add_right, inner_neg_right, inner_smul_right, hT z x]
      have := hT z z
      ring
    rw [inner_sub_right, h1, h2, sub_self]
  obtain ⟨z, hz⟩ := hp (y - x)
  have h0 := horth z
  rw [hz, inner_self_eq_zero, sub_eq_zero] at h0
  refine ⟨x, h0.symm, ?_⟩
  rw [h0] at hx
  have := congrArg (· + I • (x : H)) hx
  simpa using this

end FormalPhys.SelfAdjointCriterion
