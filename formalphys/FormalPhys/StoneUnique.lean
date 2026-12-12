import FormalPhys.StoneGenerator

/-!
# Stone's theorem: the generator determines the group

Two strongly continuous unitary groups with the same generator coincide.  More precisely,
if every vector `x` at which `t ↦ U(t)x` has derivative `v` at `0` is also one at which
`t ↦ V(t)x` has derivative `v`, then `U = V`.  The proof differentiates
`s ↦ V(t − s) U(s) x` (a product rule for strongly continuous isometric families) and finds
derivative `0`; density of the domain does the rest.

Together with `StoneGenerator` this gives the injectivity half of Stone's correspondence
between strongly continuous unitary groups and self-adjoint operators.
-/

open Complex Filter Topology Asymptotics

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalPhys.StoneUnique

open FormalPhys.StoneGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Product rule** for a strongly continuous family of contractions applied to a
differentiable curve. -/
theorem hasDerivAt_apply (W : ℝ → H →L[ℂ] H) (hW : ∀ r z, ‖W r z‖ ≤ ‖z‖)
    (hc : ∀ z, Continuous fun r => W r z) {y : ℝ → H} {y' w : H} {s : ℝ}
    (hy : HasDerivAt y y' s) (hw : HasDerivAt (fun r => W r (y s)) w s) :
    HasDerivAt (fun r => W r (y r)) (W s y' + w) s := by
  rw [hasDerivAt_iff_isLittleO] at hy hw ⊢
  -- split the remainder into three pieces
  have e : (fun r => W r (y r) - W s (y s) - (r - s) • (W s y' + w)) =
      fun r => W r (y r - y s - (r - s) • y') + (r - s) • (W r y' - W s y') +
        (W r (y s) - W s (y s) - (r - s) • w) := by
    funext r
    simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_add]
    abel
  rw [e]
  refine ((?_ : _ =o[𝓝 s] _).add ?_).add hw
  · refine IsBigO.trans_isLittleO ?_ hy
    exact IsBigO.of_bound 1 (Eventually.of_forall fun r => by rw [one_mul]; exact hW r _)
  · have ht : Tendsto (fun r => W r y' - W s y') (𝓝 s) (𝓝 0) := by
      have := ((hc y').tendsto s).sub_const (W s y')
      simpa using this
    have h1 : (fun r => W r y' - W s y') =o[𝓝 s] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr ht
    have := (isBigO_refl (fun r : ℝ => r - s) (𝓝 s)).smul_isLittleO h1
    simpa using this

variable (G G' : UGroup H)

/-- **Stone uniqueness.** If the generator of `G'` extends that of `G`, the groups agree. -/
theorem stone_unique
    (h : ∀ x v, HasDerivAt (fun t => G.U t x) v 0 → HasDerivAt (fun t => G'.U t x) v 0)
    (t : ℝ) : G.U t = G'.U t := by
  -- on the domain
  have hdom : ∀ x : dom G, G.U t x = G'.U t x := by
    intro x
    set φ : ℝ → H := fun s => G'.U (t - s) (G.U s x) with hφ
    have hd : ∀ s, HasDerivAt φ 0 s := by
      intro s
      set z : dom G := ⟨G.U s x, orbit_mem G x s⟩
      have hz : HasDerivAt (fun r => G'.U r (z : H)) (G.U s (vel G x)) 0 := by
        have := h _ _ (hasDerivAt_vel G z)
        rwa [vel_orbit] at this
      -- `r ↦ G'(t − r) z` at `r = s`
      have hz' : HasDerivAt (fun r => G'.U (s - r) (z : H)) (-(G.U s (vel G x))) s := by
        have h0 : HasDerivAt (fun r => G'.U r (z : H)) (G.U s (vel G x)) (s - s) := by
          simpa using hz
        have := h0.scomp s ((hasDerivAt_const s s).sub (hasDerivAt_id s))
        simpa [Function.comp_def] using this
      have hw : HasDerivAt (fun r => G'.U (t - r) (G.U s x))
          (G'.U (t - s) (-(G.U s (vel G x)))) s := by
        have := clm_deriv (G'.U (t - s)) hz'
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
        show G'.U (t - r) (G.U s x) = G'.U (t - s) (G'.U (s - r) (G.U s x))
        rw [← G'.add]; congr 2; ring
      have := hasDerivAt_apply (fun r => G'.U (t - r))
        (fun r z => (G'.norm_eq _ _).le) (fun z => (G'.cont z).comp (continuous_sub_left t))
        (hasDerivAt_orbit G x s) hw
      simpa using this
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) 0 t
    simp only [hφ, sub_zero, sub_self, G.zero, G'.zero] at hc
    exact hc.symm
  -- extend by density
  apply ContinuousLinearMap.coeFn_injective
  exact Continuous.ext_on (dense_domain G) (G.U t).continuous (G'.U t).continuous
    (fun x hx => hdom ⟨x, hx⟩)

/-- Two strongly continuous unitary groups with the same generator are equal. -/
theorem eq_of_gen
    (h : ∀ x v, HasDerivAt (fun t => G.U t x) v 0 ↔ HasDerivAt (fun t => G'.U t x) v 0) :
    G.U = G'.U :=
  funext fun t => stone_unique G G' (fun x v => (h x v).mp) t

end FormalPhys.StoneUnique
