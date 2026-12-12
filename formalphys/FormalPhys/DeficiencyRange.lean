import FormalPhys.UnboundedCayley

/-!
# Closed range of `T ± i` for closed symmetric operators

The second step of von Neumann's theory: for a **closed symmetric** operator `T` on a Hilbert
space, the ranges `ran(T ± i)` are **closed** subspaces, so the deficiency spaces
`ran(T ± i)^⊥` are well defined and the Cayley transform (isometric by `UnboundedCayley.lean`)
is a partial isometry between closed subspaces. `T` is self-adjoint exactly when both ranges are
the whole space, i.e. the deficiency indices vanish.

* `norm_sub_le`: `‖x − x'‖ ≤ ‖(T ± i)x − (T ± i)x'‖` on the domain;
* `range_closed`: **`ran(T + s i)` is closed for `s = ±1`**, by completeness and closedness of
  the graph.
-/

open Complex Filter Topology

namespace FormalPhys.DeficiencyRange

open FormalPhys.UnboundedCayley

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {T : H →ₗ.[ℂ] H}

/-- `T + s i` on the domain. -/
def A (T : H →ₗ.[ℂ] H) (s : ℝ) (x : T.domain) : H := T x + ((s : ℂ) * I) • (x : H)

theorem norm_sub_le (hT : Symmetric T) (s : ℝ) (hs : s ^ 2 = 1) (x x' : T.domain) :
    ‖(x : H) - x'‖ ≤ ‖A T s x - A T s x'‖ := by
  have h := norm_le_add_I hT (x - x') s hs
  have e : A T s x - A T s x' = T (x - x') + ((s : ℂ) * I) • ((x - x' : T.domain) : H) := by
    simp only [A, LinearPMap.map_sub, Submodule.coe_sub, smul_sub]; abel
  rw [e]; simpa using h

/-- **The range of `T ± i` is closed** for a closed symmetric operator on a Hilbert space. -/
theorem range_closed [CompleteSpace H] (hT : Symmetric T) (hc : T.IsClosed) (s : ℝ)
    (hs : s ^ 2 = 1) : IsClosed (Set.range (A T s)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose x hx using hu
  -- `x` is Cauchy
  have hcu : CauchySeq u := hlim.cauchySeq
  have hcx : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖(x m : H) - x n‖ ≤ ‖A T s (x m) - A T s (x n)‖ := norm_sub_le hT s hs _ _
      _ = dist (u m) (u n) := by rw [hx, hx, dist_eq_norm]
      _ < ε := hN m hm n hn
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcx
  -- `T x n = u n − s i x n` converges
  have hTx : Tendsto (fun n => T (x n)) atTop (𝓝 (y - ((s : ℂ) * I) • x₀)) := by
    have : ∀ n, T (x n) = u n - ((s : ℂ) * I) • (x n : H) := fun n => by
      rw [← hx n, A, add_sub_cancel_right]
    simp_rw [this]
    exact hlim.sub (hx₀.const_smul _)
  have hgraph : (x₀, y - ((s : ℂ) * I) • x₀) ∈ (T.graph : Set (H × H)) :=
    hc.mem_of_tendsto (hx₀.prod_mk_nhds hTx)
      (Eventually.of_forall fun n => T.mem_graph (x n))
  obtain ⟨z, hz1, hz2⟩ := (T.mem_graph_iff).1 hgraph
  refine ⟨z, ?_⟩
  simp only at hz1 hz2
  rw [A, hz2, hz1, sub_add_cancel]

end FormalPhys.DeficiencyRange
