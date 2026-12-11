import FormalPhys.EvenGraphCycle

/-!
# Veblen's theorem: even graphs are edge-disjoint unions of cycles

Completing the combinatorial side of the Peierls contour lemma (`PeierlsEven.lean`: the
boundary is even at every dual vertex; `EvenGraphCycle.lean`: an even graph with an edge has a
cycle):

* `degree_delete_cycle`: deleting the edges of a cycle keeps every degree even
  (`G'.degree v + #(cycle edges at v) = G.degree v`, and a cycle meets each vertex in an even
  number of edges);
* `veblen`: **the edge set of every finite graph with all degrees even is covered by the edge
  sets of finitely many cycles**, built by repeatedly extracting a cycle (strong induction on
  the number of edges), and the cycles are pairwise edge-disjoint.
-/

namespace FormalPhys.Veblen

open SimpleGraph Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph with the edges of a cycle removed. -/
noncomputable abbrev deleteWalk (G : SimpleGraph V) {u : V} (c : G.Walk u u) : SimpleGraph V :=
  G.deleteEdges {e | e ∈ c.edges}

theorem degree_add (G : SimpleGraph V) {u : V} (c : G.Walk u u) (hc : c.IsTrail) (v : V) :
    (deleteWalk G c).degree v + c.edges.countP (fun e => v ∈ e) = G.degree v := by
  rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree]
  have h1 : (deleteWalk G c).incidenceFinset v =
      (G.incidenceFinset v).filter (fun e => e ∉ c.edges) := by
    ext e
    simp only [mem_incidenceFinset, Finset.mem_filter, incidenceSet, Set.mem_setOf_eq,
      edgeSet_deleteEdges, Set.mem_diff]
    tauto
  have h2 : c.edges.countP (fun e => v ∈ e) =
      ((G.incidenceFinset v).filter (fun e => e ∈ c.edges)).card := by
    rw [List.countP_eq_length_filter]
    have hnd : (c.edges.filter (fun e => v ∈ e)).Nodup := hc.edges_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      mem_incidenceFinset, incidenceSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨he, hv⟩; exact ⟨⟨c.edges_subset_edgeSet he, hv⟩, he⟩
    · rintro ⟨⟨_, hv⟩, he⟩; exact ⟨he, hv⟩
  rw [h1, h2, add_comm, Finset.filter_card_add_filter_neg_card_eq_card]

theorem degree_delete_cycle (G : SimpleGraph V) (heven : ∀ v, Even (G.degree v)) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (v : V) : Even ((deleteWalk G c).degree v) := by
  have h := degree_add G c hc.isTrail v
  have hc2 : Even (c.edges.countP (fun e => v ∈ e)) :=
    (hc.isTrail.even_countP_edges_iff v).2 (fun h => absurd rfl h)
  have := heven v
  rw [← h] at this
  exact (Nat.even_add.1 this).2 hc2

omit [Fintype V] [DecidableEq V] in
theorem edges_mapLe {G G' : SimpleGraph V} (h : G ≤ G') {u v : V} (p : G.Walk u v) :
    (p.mapLe h).edges = p.edges := by
  rw [Walk.mapLe, Walk.edges_map]
  have : (⇑(Hom.mapSpanningSubgraphs h) : V → V) = id := rfl
  rw [this, Sym2.map_id, List.map_id]

/-- The number of edges of `G`. -/
noncomputable def nEdges (G : SimpleGraph V) : ℕ := G.edgeFinset.card

omit [DecidableEq V] in
theorem nEdges_lt (G : SimpleGraph V) {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    nEdges (deleteWalk G c) < nEdges G := by
  unfold nEdges
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨e, he⟩ : ∃ e, e ∈ c.edges := by
      cases c with
      | nil => exact hc.not_of_nil.elim
      | cons h p => exact ⟨_, List.mem_cons_self _ _⟩
    refine ⟨e, ?_, ?_⟩
    · rw [mem_edgeFinset]; exact c.edges_subset_edgeSet he
    · rw [mem_edgeFinset, edgeSet_deleteEdges]; simp [he]
  · intro e
    simp only [mem_edgeFinset, edgeSet_deleteEdges]
    exact fun h => h.1

/-- **Veblen's theorem.** Every edge of a finite even graph lies on one of finitely many
pairwise edge-disjoint cycles. -/
theorem veblen : ∀ (n : ℕ) (G : SimpleGraph V), nEdges G = n → (∀ v, Even (G.degree v)) →
    ∃ cs : List (Σ u : V, G.Walk u u),
      (∀ c ∈ cs, c.2.IsCycle) ∧
      (cs.map (fun c => c.2.edges)).join.Nodup ∧
      ∀ e ∈ G.edgeSet, ∃ c ∈ cs, e ∈ c.2.edges := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn heven
  by_cases hE : ∃ a b, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hE
    obtain ⟨u, c, hc⟩ := FormalPhys.EvenGraphCycle.exists_cycle_of_even heven hab
    have hlt := nEdges_lt G c hc
    obtain ⟨cs, hcyc, hnd, hcov⟩ :=
      ih _ (hn ▸ hlt) (deleteWalk G c) rfl (degree_delete_cycle G heven hc)
    have hle : deleteWalk G c ≤ G := G.deleteEdges_le _
    refine ⟨⟨u, c⟩ :: cs.map (fun d => ⟨d.1, d.2.mapLe hle⟩), ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | ⟨d', hd', rfl⟩
      · exact hc
      · exact (Walk.mapLe_isCycle hle).2 (hcyc d' hd')
    · simp only [List.map_cons, List.join_cons, List.map_map]
      have hedges : ∀ d : Σ u : V, (deleteWalk G c).Walk u u,
          ((fun d : Σ u : V, G.Walk u u => d.2.edges) ∘
            (fun d : Σ u : V, (deleteWalk G c).Walk u u => (⟨d.1, d.2.mapLe hle⟩ :
              Σ u : V, G.Walk u u))) d = d.2.edges := by
        intro d; exact edges_mapLe hle d.2
      rw [List.map_congr_left (fun d _ => hedges d)]
      rw [List.nodup_append]
      refine ⟨hc.isTrail.edges_nodup, hnd, ?_⟩
      intro e he he'
      simp only [List.mem_join, List.mem_map] at he'
      obtain ⟨l, ⟨d, _, rfl⟩, hed⟩ := he'
      have := (d.2.edges_subset_edgeSet hed)
      rw [edgeSet_deleteEdges] at this
      exact this.2 he
    · intro e he
      by_cases hec : e ∈ c.edges
      · exact ⟨⟨u, c⟩, List.mem_cons_self _ _, hec⟩
      · have he' : e ∈ (deleteWalk G c).edgeSet := by
          rw [edgeSet_deleteEdges]; exact ⟨he, hec⟩
        obtain ⟨d, hd, hed⟩ := hcov e he'
        refine ⟨⟨d.1, d.2.mapLe hle⟩, List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, hd, rfl⟩), ?_⟩
        rw [edges_mapLe]; exact hed
  · push_neg at hE
    refine ⟨[], by simp, by simp, fun e he => ?_⟩
    induction e using Sym2.ind with
    | h a b => exact absurd he (hE a b)

end FormalPhys.Veblen
