import Mathlib

/-!
# Even graphs contain cycles (the contour-extraction step of Peierls)

`PeierlsEven.lean` shows that the Peierls boundary of a finite set of spins has even degree at
every dual vertex. The decomposition of the boundary into closed contours (Veblen's theorem)
proceeds by repeatedly extracting a cycle; this module proves the extraction step for any finite
simple graph:

* `max_path`: there is a path of maximal length;
* `not_acyclic_of_even`: **a finite graph in which every vertex has even degree and which has
  at least one edge is not acyclic**, i.e. it contains a cycle (longest-path argument: the
  first vertex of a longest path has a second neighbour, which must lie on the path, and path
  uniqueness in a forest forces it to be the path's second vertex — a contradiction);
* `exists_cycle_of_even`: hence some closed walk is a cycle.
-/

namespace FormalPhys.EvenGraphCycle

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The predicate "there is a path of length `n`". -/
def HasPath (G : SimpleGraph V) (n : ℕ) : Prop := ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ p.length = n

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem max_path {a b : V} (hab : G.Adj a b) :
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ 1 ≤ p.length ∧
      ∀ u' v', ∀ q : G.Walk u' v', q.IsPath → q.length ≤ p.length := by
  classical
  let N := Nat.findGreatest (HasPath G) (Fintype.card V)
  have h1 : HasPath G 1 :=
    ⟨a, b, Walk.cons hab Walk.nil, by simp [Walk.isPath_def, hab.ne], rfl⟩
  have hcard : 1 ≤ Fintype.card V := by
    have := (Walk.cons hab Walk.nil).length
    exact Fintype.card_pos_iff.2 ⟨a⟩
  have hN1 : 1 ≤ N := Nat.le_findGreatest hcard h1
  have hN : HasPath G N := Nat.findGreatest_spec hcard h1
  obtain ⟨u, v, p, hp, hpl⟩ := hN
  refine ⟨u, v, p, hp, hpl ▸ hN1, fun u' v' q hq => ?_⟩
  rw [hpl]
  by_contra hlt
  push_neg at hlt
  have hle : q.length ≤ Fintype.card V := (hq.length_lt).le
  exact Nat.findGreatest_is_greatest hlt hle ⟨u', v', q, hq, rfl⟩

/-- **Even graphs with an edge are not acyclic.** -/
theorem not_acyclic_of_even (heven : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ¬ G.IsAcyclic := by
  intro hac
  obtain ⟨u, v, p, hp, hl, hmax⟩ := max_path hab
  -- the second vertex of the longest path
  set x := p.getVert 1 with hx
  have hux : G.Adj u x := by
    have := p.adj_getVert_succ (i := 0) (by omega)
    simpa [Walk.getVert_zero] using this
  -- `u` has a second neighbour `w ≠ x`
  have hdeg : 2 ≤ G.degree u := by
    have hpos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨x, hux⟩
    obtain ⟨k, hk⟩ := heven u
    omega
  obtain ⟨w, hw, hwx⟩ := Finset.exists_ne_of_one_lt_card (s := G.neighborFinset u)
    (by rw [card_neighborFinset_eq_degree]; omega) x
  rw [mem_neighborFinset] at hw
  by_cases hws : w ∈ p.support
  · -- path uniqueness forces `p.takeUntil w` to be the single edge `u – w`
    have hq : (p.takeUntil w hws).IsPath := hp.takeUntil hws
    have hedge : (Walk.cons hw Walk.nil : G.Walk u w).IsPath := by
      simp [Walk.isPath_def, hw.ne]
    have heq := hac.path_unique ⟨_, hq⟩ ⟨_, hedge⟩
    have heq' : p.takeUntil w hws = Walk.cons hw Walk.nil := congrArg Subtype.val heq
    have hsplit := p.take_spec hws
    rw [heq'] at hsplit
    have : p.getVert 1 = w := by
      rw [← hsplit]; simp [Walk.getVert_cons_succ]
    exact hwx (hx ▸ this).symm
  · -- otherwise the path extends, contradicting maximality
    have hp' : (Walk.cons hw.symm p).IsPath := hp.cons hws
    have := hmax _ _ _ hp'
    simp at this

theorem exists_cycle_of_even (heven : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle := by
  by_contra h
  push_neg at h
  exact not_acyclic_of_even heven hab fun v c hc => h v c hc

end FormalPhys.EvenGraphCycle
