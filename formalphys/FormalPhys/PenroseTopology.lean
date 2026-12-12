import Mathlib

/-!
# The topological half of Penrose's singularity theorem

Penrose's argument has two halves. The focusing half (`Focusing.lean`) shows that if the
spacetime is null geodesically complete, every null generator of the boundary `∂J⁺(S)` of the
future of a trapped surface `S` leaves the boundary within affine parameter `L = 2/|θ₀|`.
This module proves the topological half from that conclusion:

* `boundary_compact`: the boundary is the image of the compact set `S × [0, L]` under the
  continuous null exponential map, hence **compact**;
* `open_closed_image`: a continuous open map from a nonempty compact space into a Hausdorff
  space has a nonempty image that is both open and closed;
* `surjective_of_connected`: into a connected Hausdorff space such a map is **onto**;
* `compact_of_compact_open`: so the target is compact;
* `penrose`: **a nonempty compact boundary mapped injectively and openly into a connected,
  non-compact Cauchy surface `Σ` is impossible.** In a globally hyperbolic spacetime the
  boundary is a topological 3-manifold without boundary and the projection along a timelike
  flow is continuous and injective, so invariance of domain makes it open. Hence, under the
  null energy condition, a trapped surface and a non-compact Cauchy surface,
  null geodesic completeness fails.

Invariance of domain and the manifold structure of achronal boundaries are taken as the
hypothesis that the projection is an open map (Mathlib does not yet have invariance of domain).
-/

namespace FormalPhys.PenroseTopology

/-- The boundary of the future of `S` is the continuous image of `S × [0, L]`. -/
theorem boundary_compact {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace M] (exp : S × ℝ → M) (hexp : Continuous exp) (L : ℝ) :
    IsCompact (exp '' (Set.univ ×ˢ Set.Icc 0 L)) :=
  (isCompact_univ.prod isCompact_Icc).image hexp

theorem open_closed_image {K C : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace C] [T2Space C] (f : K → C) (hf : Continuous f) (ho : IsOpenMap f) :
    IsOpen (Set.range f) ∧ IsClosed (Set.range f) :=
  ⟨ho.isOpen_range, (isCompact_range hf).isClosed⟩

theorem surjective_of_connected {K C : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [TopologicalSpace C] [T2Space C] [ConnectedSpace C] (f : K → C)
    (hf : Continuous f) (ho : IsOpenMap f) : Function.Surjective f := by
  obtain ⟨h1, h2⟩ := open_closed_image f hf ho
  have := isClopen_iff.1 ⟨h2, h1⟩
  rcases this with h | h
  · exact absurd h (Set.range_nonempty f).ne_empty
  · exact Set.range_iff_surjective.1 h

theorem compact_of_compact_open {K C : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [TopologicalSpace C] [T2Space C] [ConnectedSpace C] (f : K → C)
    (hf : Continuous f) (ho : IsOpenMap f) : CompactSpace C := by
  have hs := surjective_of_connected f hf ho
  exact ⟨by rw [← hs.range_eq]; exact isCompact_range hf⟩

/-- **Penrose's topological contradiction.** -/
theorem penrose {K C : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [TopologicalSpace C] [T2Space C] [ConnectedSpace C] (hnc : ¬ CompactSpace C)
    (f : K → C) (hf : Continuous f) (ho : IsOpenMap f) : False :=
  hnc (compact_of_compact_open f hf ho)

/-- Example target: `ℝ³` (the Cauchy surface of an asymptotically flat spacetime) is
connected, Hausdorff and not compact. -/
theorem euclidean_not_compact : ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) :=
  not_compactSpace_iff.2 inferInstance

end FormalPhys.PenroseTopology
