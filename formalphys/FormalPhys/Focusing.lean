import Mathlib

/-!
# The focusing theorem (analytic core of the Penrose–Hawking singularity theorems)

For a hypersurface-orthogonal geodesic congruence (vorticity `0`) in an `n`-dimensional
spacetime obeying the null/strong energy condition, Raychaudhuri's equation gives

  `dθ/dλ ≤ −θ²/c`,  with `c = n − 2` (null) or `n − 1` (timelike).

**Focusing:** if the congruence is converging, `θ(0) = θ₀ < 0`, then `θ` cannot remain finite
on `[0, c/|θ₀|]`: there is no differentiable `θ < 0` obeying the inequality on that whole
interval (`focusing`). The proof is that `1/θ` grows at rate at least `1/c`
(`inv_growth`), so it would reach `0`. The expansion therefore diverges to `−∞` (a caustic,
i.e. conjugate points) within affine parameter `c/|θ₀|`. Penrose combines this with global
causal structure to prove geodesic incompleteness. That global part (Lorentzian causality
theory) stays in `FRONTIERS.md`.

`raychaudhuri_bound` shows that the inequality follows from Raychaudhuri's equation
`θ' = −θ²/c − σ² + ω² − Ric(k,k)` when `ω = 0` and `Ric(k,k) ≥ 0`.
-/

namespace FormalPhys.Focusing

/-- Raychaudhuri's equation with zero vorticity and the energy condition implies the
focusing inequality. -/
theorem raychaudhuri_bound (θ θ' σ2 ω2 ric c : ℝ)
    (hR : θ' = -θ ^ 2 / c - σ2 + ω2 - ric) (hσ : 0 ≤ σ2) (hω : ω2 = 0) (hric : 0 ≤ ric) :
    θ' ≤ -θ ^ 2 / c := by
  rw [hR, hω]; linarith

/-- `1/θ` grows at least linearly: `1/θ(λ) ≥ 1/θ(0) + λ/c`. -/
theorem inv_growth (c : ℝ) (hc : 0 < c) (θ θ' : ℝ → ℝ) (L : ℝ)
    (hθ : ∀ s ∈ Set.Icc 0 L, HasDerivAt θ (θ' s) s) (hneg : ∀ s ∈ Set.Icc 0 L, θ s < 0)
    (hray : ∀ s ∈ Set.Icc 0 L, θ' s ≤ -θ s ^ 2 / c) :
    ∀ s ∈ Set.Icc 0 L, 1 / θ 0 + s / c ≤ 1 / θ s := by
  set g := fun s => 1 / θ s - s / c
  have hg : ∀ s ∈ Set.Icc 0 L, HasDerivAt g (-θ' s / θ s ^ 2 - 1 / c) s := by
    intro s hs
    have h1 := (hθ s hs).inv (hneg s hs).ne
    have h2 : HasDerivAt (fun s : ℝ => s / c) (1 / c) s := by
      simpa using (hasDerivAt_id s).div_const c
    convert h1.sub h2 using 1
    funext x; simp [g, one_div]
  have hmono : MonotoneOn g (Set.Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hg s hs').deriv]
      have hθ2 : 0 < θ s ^ 2 := by have := hneg s hs'; nlinarith
      have : -θ' s / θ s ^ 2 ≥ 1 / c := by
        rw [ge_iff_le, div_le_div_iff hc hθ2]
        have := hray s hs'
        have h' : θ' s * c ≤ -θ s ^ 2 := by
          have := mul_le_mul_of_nonneg_right this hc.le
          rwa [div_mul_cancel₀ _ hc.ne'] at this
        linarith
      linarith
  intro s hs
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hs.1.trans hs.2⟩
  have := hmono h0 hs hs.1
  simp only [g, zero_div, sub_zero] at this
  linarith

/-- **Focusing theorem.** A converging congruence (`θ₀ < 0`) obeying `θ' ≤ −θ²/c` cannot stay
regular (`θ < 0`, differentiable) up to affine parameter `c/|θ₀|`. -/
theorem focusing (c : ℝ) (hc : 0 < c) (θ θ' : ℝ → ℝ) (hθ0 : θ 0 < 0)
    (hθ : ∀ s ∈ Set.Icc 0 (c / -θ 0), HasDerivAt θ (θ' s) s)
    (hneg : ∀ s ∈ Set.Icc 0 (c / -θ 0), θ s < 0)
    (hray : ∀ s ∈ Set.Icc 0 (c / -θ 0), θ' s ≤ -θ s ^ 2 / c) : False := by
  set L := c / -θ 0
  have hL : 0 ≤ L := div_nonneg hc.le (by linarith)
  have hmem : L ∈ Set.Icc 0 L := ⟨hL, le_rfl⟩
  have h := inv_growth c hc θ θ' L hθ hneg hray L hmem
  have : 1 / θ 0 + L / c = 0 := by
    simp only [L]
    have h0 : θ 0 ≠ 0 := hθ0.ne
    field_simp
    ring
  have hpos : 1 / θ L < 0 := by
    have := hneg L hmem
    exact one_div_neg.mpr this
  linarith

end FormalPhys.Focusing
