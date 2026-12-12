import FormalPhys.PeierlsEven
import FormalPhys.VeblenDecomposition

/-!
# The Peierls contour decomposition

For a finite set `S ⊂ ℤ²` of plus-spins, the **boundary graph** has the dual-lattice vertices
(`(i, j)` stands for `(i + ½, j + ½)`) and an edge for every dual edge crossing a primal edge
that joins a site of `S` to a site outside `S`. Inside a box containing `S` with margin `2`:

* `bd_symm`: the boundary relation is symmetric, so it defines a simple graph `boundary`;
* `degree_eq`: **the degree of every dual vertex equals the change count around its
  plaquette**, `dual_degree S i j` of `PeierlsEven.lean`, hence is even (`degree_even`);
* `contours`: **the boundary of `S` is a union of pairwise edge-disjoint closed contours**
  (cycles), by Veblen's theorem (`VeblenDecomposition.lean`); each has length `≥ 4` by
  `GridCycles.lean`.
-/

namespace FormalPhys.PeierlsContours

open SimpleGraph FormalPhys.PeierlsEven

variable (S : Finset (ℤ × ℤ))

/-- The dual edge `p → q` crosses a boundary edge of `S`. -/
def bd (p q : ℤ × ℤ) : Prop :=
  (q = (p.1 + 1, p.2) ∧ ((p.1 + 1, p.2) ∈ S ↔ (p.1 + 1, p.2 + 1) ∉ S)) ∨
  (q = (p.1 - 1, p.2) ∧ ((p.1, p.2) ∈ S ↔ (p.1, p.2 + 1) ∉ S)) ∨
  (q = (p.1, p.2 + 1) ∧ ((p.1, p.2 + 1) ∈ S ↔ (p.1 + 1, p.2 + 1) ∉ S)) ∨
  (q = (p.1, p.2 - 1) ∧ ((p.1, p.2) ∈ S ↔ (p.1 + 1, p.2) ∉ S))

theorem bd_symm {p q : ℤ × ℤ} (h : bd S p q) : bd S q p := by
  obtain ⟨p1, p2⟩ := p
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · right; left; refine ⟨by simp, by simpa using h⟩
  · left; refine ⟨by simp, by simpa [sub_add_cancel] using h⟩
  · right; right; right; refine ⟨by simp, by simpa using h⟩
  · right; right; left; refine ⟨by simp, by simpa [sub_add_cancel] using h⟩

theorem bd_irrefl (p : ℤ × ℤ) : ¬ bd S p p := by
  obtain ⟨p1, p2⟩ := p
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [Prod.ext_iff] at h <;> omega

instance (p : ℤ × ℤ) : DecidablePred (bd S p) := fun q => by unfold bd; infer_instance

/-- The box `[-R, R]²`. -/
def box (R : ℤ) : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R

/-- The boundary graph inside the box. -/
def boundary (R : ℤ) : SimpleGraph (box R) where
  Adj p q := bd S p.1 q.1
  symm _ _ h := bd_symm S h
  loopless p h := bd_irrefl S p.1 h

instance (R : ℤ) : DecidableRel (boundary S R).Adj := fun p q => by
  unfold boundary bd; infer_instance


section evaluation

variable {S}

theorem bd_right (p : ℤ × ℤ) :
    bd S p (p.1 + 1, p.2) ↔ ((p.1 + 1, p.2) ∈ S ↔ (p.1 + 1, p.2 + 1) ∉ S) := by
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    all_goals (simp only [Prod.ext_iff] at h; omega)
  · intro h; exact Or.inl ⟨rfl, h⟩

theorem bd_left (p : ℤ × ℤ) :
    bd S p (p.1 - 1, p.2) ↔ ((p.1, p.2) ∈ S ↔ (p.1, p.2 + 1) ∉ S) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · simp only [Prod.ext_iff] at h; omega
    · exact h
    all_goals (simp only [Prod.ext_iff] at h; omega)
  · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)

theorem bd_up (p : ℤ × ℤ) :
    bd S p (p.1, p.2 + 1) ↔ ((p.1, p.2 + 1) ∈ S ↔ (p.1 + 1, p.2 + 1) ∉ S) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
    · simp only [Prod.ext_iff] at h; omega
    · simp only [Prod.ext_iff] at h; omega
    · exact h
    · simp only [Prod.ext_iff] at h; omega
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))

theorem bd_down (p : ℤ × ℤ) :
    bd S p (p.1, p.2 - 1) ↔ ((p.1, p.2) ∈ S ↔ (p.1 + 1, p.2) ∉ S) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · simp only [Prod.ext_iff] at h; omega
    · simp only [Prod.ext_iff] at h; omega
    · simp only [Prod.ext_iff] at h; omega
    · exact h
  · intro h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

theorem bd_cases {p q : ℤ × ℤ} (h : bd S p q) :
    q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

/-- The four dual neighbours. -/
def nbrs (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

theorem ite_iff (a b : Prop) [Decidable a] [Decidable b] :
    (if (a ↔ ¬b) then 1 else 0 : ℕ) = if decide a ≠ decide b then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

theorem ite_iff' (a b : Prop) [Decidable a] [Decidable b] :
    (if (a ↔ ¬b) then 1 else 0 : ℕ) = if decide b ≠ decide a then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- The number of boundary edges at `p` is the plaquette change count. -/
theorem card_nbrs (p : ℤ × ℤ) :
    ((nbrs p).filter (bd S p)).card = dual_degree S p.1 p.2 := by
  rw [Finset.card_filter, nbrs]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega),
    Finset.sum_singleton]
  simp only [bd_right, bd_left, bd_up, bd_down, dual_degree, changes]
  rw [ite_iff, ite_iff, ite_iff, ite_iff]
  generalize decide ((p.1, p.2) ∈ S) = a
  generalize decide ((p.1 + 1, p.2) ∈ S) = b
  generalize decide ((p.1 + 1, p.2 + 1) ∈ S) = c
  generalize decide ((p.1, p.2 + 1) ∈ S) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end evaluation

/-- `S` lies in the box with margin `2`. -/
def Inside (S : Finset (ℤ × ℤ)) (R : ℤ) : Prop :=
  ∀ s ∈ S, -R + 2 ≤ s.1 ∧ s.1 ≤ R - 2 ∧ -R + 2 ≤ s.2 ∧ s.2 ≤ R - 2

variable {S}

theorem mem_box_of_bd {R : ℤ} (hS : Inside S R) {p q : ℤ × ℤ} (h : bd S p q) : q ∈ box R := by
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  have key : ∀ a b : ℤ × ℤ, (a ∈ S ↔ b ∉ S) → a ∈ S ∨ b ∈ S := by
    intro a b hab; by_cases ha : a ∈ S
    · exact Or.inl ha
    · exact Or.inr (by by_contra hb; exact ha (hab.2 hb))
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  rcases key _ _ h with h' | h' <;> have := hS _ h' <;> simp only at this <;> omega

theorem degree_eq {R : ℤ} (hS : Inside S R) (v : box R) :
    (boundary S R).degree v = dual_degree S v.1.1 v.1.2 := by
  rw [← card_nbrs, ← card_neighborFinset_eq_degree]
  have hmap : ((boundary S R).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (nbrs v.1).filter (bd S v.1) := by
    ext q
    simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coeFn_mk,
      Finset.mem_filter, nbrs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨bd_cases hw, hw⟩
    · rintro ⟨_, hq⟩
      exact ⟨⟨q, mem_box_of_bd hS hq⟩, hq, rfl⟩
  rw [← hmap, Finset.card_map]

theorem degree_even {R : ℤ} (hS : Inside S R) (v : box R) : Even ((boundary S R).degree v) := by
  rw [degree_eq hS]; exact dual_degree_even S _ _

/-- **The Peierls contour decomposition**: the boundary of `S` is a union of pairwise
edge-disjoint cycles (closed contours). -/
theorem contours {R : ℤ} (hS : Inside S R) :
    ∃ cs : List (Σ u : box R, (boundary S R).Walk u u),
      (∀ c ∈ cs, c.2.IsCycle) ∧
      (cs.map (fun c => c.2.edges)).join.Nodup ∧
      ∀ e ∈ (boundary S R).edgeSet, ∃ c ∈ cs, e ∈ c.2.edges := by
  classical
  have := FormalPhys.Veblen.veblen _ (boundary S R) rfl (fun v => by
    convert degree_even hS v)
  exact this

end FormalPhys.PeierlsContours
