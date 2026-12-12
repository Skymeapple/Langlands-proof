import FormalPhys.PeierlsFlip

/-!
# The Peierls energy identity for the Ising model

The Ising energy of a plus-set `S` in the box `[-R, R]²` is, up to a constant, twice the number
of boundary dual edges. Collect those edges as a finite set `bdEdges S R` of unordered pairs.
For a contour `γ` (a closed trail of dual edges lying in the box) contained in the boundary:

* `mem_bdEdges`: `{p, q} ∈ bdEdges S R` iff `p, q` lie in the box and `{p, q}` crosses the
  boundary of `S`;
* `bdEdges_flip`: **the flipped configuration has boundary `∂S ∖ γ`**;
* `card_bdEdges_flip`: **`|∂S'| = |∂S| − |γ|`**, so the Ising energy drops by exactly
  `2|γ|`: this is the hypothesis `hE` of `PeierlsEnergy.peierls_assembled`, while
  `PeierlsFlip.flipSet_injective` gives its hypothesis `hT`.
-/

namespace FormalPhys.PeierlsIsing

open SimpleGraph FormalPhys.GridCycles FormalPhys.PeierlsContours FormalPhys.PeierlsInterior
  FormalPhys.PeierlsFlip

open Classical in
/-- The boundary dual edges of `S` inside the box. -/
noncomputable def bdEdges (S : Finset (ℤ × ℤ)) (R : ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  ((box R ×ˢ box R).filter (fun pq => bd S pq.1 pq.2)).image (fun pq => s(pq.1, pq.2))

theorem mem_bdEdges (S : Finset (ℤ × ℤ)) (R : ℤ) (p q : ℤ × ℤ) :
    s(p, q) ∈ bdEdges S R ↔ p ∈ box R ∧ q ∈ box R ∧ bd S p q := by
  simp only [bdEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, h⟩, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, h⟩
    · exact ⟨hb, ha, bd_symm S h⟩
  · rintro ⟨hp, hq, h⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, h⟩, rfl⟩

theorem adj_of_bd {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (h : bd S p q) : grid.Adj p q := by
  show |p.1 - q.1| + |p.2 - q.2| = 1
  rcases bd_cases h with rfl | rfl | rfl | rfl <;> simp

/-- **Flipping inside a contour `γ ⊆ ∂S` removes exactly `γ`:** `∂S' = ∂S ∖ γ`. -/
theorem bdEdges_flip {o : ℤ × ℤ} (γ : grid.Walk o o) (hγ : γ.IsTrail) {R : ℤ}
    (hbox : ∀ v ∈ γ.support, v ∈ box R) (S : Finset (ℤ × ℤ))
    (hsub : ∀ e ∈ γ.edges, e ∈ bdEdges S R) :
    bdEdges (flipSet γ R S) R = bdEdges S R \ γ.edges.toFinset := by
  have hsub' : ∀ p q, s(p, q) ∈ γ.edges → bd S p q := fun p q h =>
    ((mem_bdEdges S R p q).1 (hsub _ h)).2.2
  ext e
  induction e using Sym2.ind with
  | h p q =>
    rw [Finset.mem_sdiff, mem_bdEdges, mem_bdEdges, List.mem_toFinset]
    constructor
    · rintro ⟨hp, hq, h⟩
      have hadj := adj_of_bd h
      have := (flip_removes γ hγ S _ (mem_flipSet γ hbox S) hsub' hadj).1 h
      exact ⟨⟨hp, hq, this.1⟩, this.2⟩
    · rintro ⟨⟨hp, hq, h⟩, hm⟩
      have hadj := adj_of_bd h
      exact ⟨hp, hq, (flip_removes γ hγ S _ (mem_flipSet γ hbox S) hsub' hadj).2 ⟨h, hm⟩⟩

/-- **The energy identity:** `|∂S'| = |∂S| − |γ|`. -/
theorem card_bdEdges_flip {o : ℤ × ℤ} (γ : grid.Walk o o) (hγ : γ.IsTrail) {R : ℤ}
    (hbox : ∀ v ∈ γ.support, v ∈ box R) (S : Finset (ℤ × ℤ))
    (hsub : ∀ e ∈ γ.edges, e ∈ bdEdges S R) :
    ((bdEdges (flipSet γ R S) R).card : ℤ) = (bdEdges S R).card - γ.length := by
  rw [bdEdges_flip γ hγ hbox S hsub, Finset.card_sdiff (fun e he => hsub e (List.mem_toFinset.1 he)),
    List.toFinset_card_of_nodup hγ.edges_nodup, SimpleGraph.Walk.length_edges]
  have : γ.length ≤ (bdEdges S R).card := by
    rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hγ.edges_nodup]
    exact Finset.card_le_card (fun e he => hsub e (List.mem_toFinset.1 he))
  omega

end FormalPhys.PeierlsIsing
