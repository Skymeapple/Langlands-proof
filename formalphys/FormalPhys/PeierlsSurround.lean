import FormalPhys.PeierlsContours

/-!
# Every site of `S` is surrounded by a Peierls contour (parity form)

The planar input of the Peierls argument says a minus-spin site is enclosed by a contour. In
the discrete parity form proved here: for `x ∈ S`, consider the horizontal ray of primal edges
`(x₁ + k, x₂) — (x₁ + k + 1, x₂)`, `k ≥ 0`, and the dual edges crossing them.

* `odd_changes`: along any finite row starting in `S` and ending outside, membership changes
  an odd number of times;
* `odd_ray_crossings`: **the number of boundary edges crossing the ray from `x` is odd**;
* `surrounding_contour`: **in the contour decomposition of `∂S` (`PeierlsContours.lean`) some
  contour crosses the ray an odd number of times** (the edge sets of the contours partition the
  boundary, so their crossing numbers add up to an odd total) — the discrete Jordan property
  "some contour separates `x` from infinity".
-/

namespace FormalPhys.PeierlsSurround

open SimpleGraph FormalPhys.PeierlsContours

/-- Parity of membership changes along a row. -/
theorem odd_changes (f : ℕ → Bool) (N : ℕ) (h0 : f 0 = true) (hN : f N = false) :
    Odd ((Finset.range N).filter (fun k => f k ≠ f (k + 1))).card := by
  have key : ∀ n, ((Finset.range n).filter (fun k => f k ≠ f (k + 1))).card % 2 =
      if f n = f 0 then 0 else 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_succ, Finset.filter_insert]
      split_ifs with h1 h2 h3
      · rw [Finset.card_insert_of_not_mem (by simp)]
        revert ih h1 h2; cases f n <;> cases f (n + 1) <;> cases f 0 <;> simp <;> omega
      · rw [Finset.card_insert_of_not_mem (by simp)]
        revert ih h1 h2; cases f n <;> cases f (n + 1) <;> cases f 0 <;> simp <;> omega
      · revert ih h1 h3; cases f n <;> cases f (n + 1) <;> cases f 0 <;> simp
      · revert ih h1 h3; cases f n <;> cases f (n + 1) <;> cases f 0 <;> simp
  have := key N
  rw [hN, h0] at this
  simp at this
  exact Nat.odd_iff.2 this

variable {S : Finset (ℤ × ℤ)} {R : ℤ}

/-- Membership along the ray. -/
def row (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (k : ℕ) : Bool := decide ((x.1 + k, x.2) ∈ S)

/-- The ray crossings: indices `k < N` whose crossing dual edge is a boundary edge. -/
def crossings (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun k => row S x k ≠ row S x (k + 1))

theorem crossing_is_boundary (x : ℤ × ℤ) (k : ℕ) (hk : row S x k ≠ row S x (k + 1)) :
    bd S (x.1 + k, x.2) (x.1 + k, x.2 - 1) := by
  rw [bd_down]
  simp only [row, ne_eq, decide_eq_decide] at hk
  push_cast at hk
  rw [show x.1 + (k : ℤ) + 1 = x.1 + ((k : ℤ) + 1) by ring]
  tauto

/-- **Odd number of boundary crossings on the ray from a site of `S`.** -/
theorem odd_ray_crossings (hS : Inside S R) {x : ℤ × ℤ} (hx : x ∈ S) :
    Odd (crossings S x (R - x.1).toNat).card := by
  apply odd_changes
  · simp [row, hx]
  · have := hS x hx
    simp only [row, decide_eq_false_iff_not]
    intro hm
    have h2 := hS _ hm
    simp only at h2
    have := Int.toNat_of_nonneg (by omega : 0 ≤ R - x.1)
    omega


theorem exists_odd_of_sum_odd {α : Type*} (l : List α) (f : α → ℕ) (h : Odd (l.map f).sum) :
    ∃ a ∈ l, Odd (f a) := by
  induction l with
  | nil => simp [Nat.odd_iff] at h
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : Odd (f a)
    · exact ⟨a, List.mem_cons_self _ _, ha⟩
    · have : Odd (l.map f).sum := by
        rw [Nat.odd_add'] at h; exact h.2 (Nat.not_odd_iff_even.1 ha)
      obtain ⟨b, hb, hb'⟩ := ih this
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

theorem sum_filter_join {γ α β : Type*} (cs : List γ) (E : γ → List α) (g : α → β)
    (p : β → Bool) :
    (cs.map (fun c => (((E c).map g).filter p).length)).sum =
      ((((cs.map E).join).map g).filter p).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.join_cons, List.map_append,
      List.filter_append, List.length_append, ih]

/-- The crossing dual edges, as unordered pairs of lattice points. -/
def rayEdges (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (N : ℕ) : Finset (Sym2 (ℤ × ℤ)) :=
  (crossings S x N).image (fun k : ℕ => s((x.1 + (k : ℤ), x.2), (x.1 + (k : ℤ), x.2 - 1)))

theorem card_rayEdges (x : ℤ × ℤ) (N : ℕ) :
    (rayEdges S x N).card = (crossings S x N).card := by
  apply Finset.card_image_of_injective
  intro a b hab
  simp only [Sym2.eq_iff, Prod.mk.injEq] at hab
  omega

/-- The number of crossings of the ray made by a closed walk of the boundary graph. -/
def cross (S : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (N : ℕ) (e : List (Sym2 (box R))) : ℕ :=
  ((e.map (Sym2.map Subtype.val)).filter (fun f => f ∈ rayEdges S x N)).length

/-- **A contour surrounding every site of `S`** (discrete Jordan property, parity form). -/
theorem surrounding_contour (hS : Inside S R) {x : ℤ × ℤ} (hx : x ∈ S) :
    ∃ cs : List (Σ u : box R, (boundary S R).Walk u u),
      (∀ c ∈ cs, c.2.IsCycle) ∧
      (cs.map (fun c => c.2.edges)).join.Nodup ∧
      (∀ e ∈ (boundary S R).edgeSet, ∃ c ∈ cs, e ∈ c.2.edges) ∧
      ∃ c ∈ cs, Odd (cross (R := R) S x (R - x.1).toNat c.2.edges) := by
  obtain ⟨cs, hcyc, hnd, hcov⟩ := contours hS
  refine ⟨cs, hcyc, hnd, hcov, ?_⟩
  set N := (R - x.1).toNat
  have hxb := hS x hx
  have hNv : (N : ℤ) = R - x.1 := Int.toNat_of_nonneg (by omega)
  set L := ((cs.map (fun c => c.2.edges)).join).map (Sym2.map Subtype.val) with hL
  have hinj : Function.Injective (Sym2.map (Subtype.val : box R → ℤ × ℤ)) :=
    Sym2.map.injective Subtype.val_injective
  have hLnd : L.Nodup := hnd.map hinj
  -- every crossing edge occurs in `L`
  have hcovT : ∀ f ∈ rayEdges S x N, f ∈ L := by
    intro f hf
    simp only [rayEdges, Finset.mem_image, crossings, Finset.mem_filter, Finset.mem_range] at hf
    obtain ⟨k, ⟨hk, hkc⟩, rfl⟩ := hf
    have hu : ((x.1 + k, x.2) : ℤ × ℤ) ∈ box R := by
      simp only [box, Finset.mem_product, Finset.mem_Icc]; omega
    have hw : ((x.1 + k, x.2 - 1) : ℤ × ℤ) ∈ box R := by
      simp only [box, Finset.mem_product, Finset.mem_Icc]; omega
    have hadj : (boundary S R).Adj ⟨_, hu⟩ ⟨_, hw⟩ := crossing_is_boundary x k hkc
    obtain ⟨c, hc, hec⟩ := hcov s(⟨_, hu⟩, ⟨_, hw⟩) hadj
    rw [hL, List.mem_map]
    refine ⟨s(⟨_, hu⟩, ⟨_, hw⟩), List.mem_join.2 ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hec⟩, rfl⟩
  -- the total number of crossings is `|rayEdges|`, which is odd
  have hsum : (cs.map (fun c => cross (R := R) S x N c.2.edges)).sum =
      (L.filter (fun f => f ∈ rayEdges S x N)).length := by
    rw [hL]; exact sum_filter_join cs (fun c => c.2.edges) _ _
  have hlen : (L.filter (fun f => f ∈ rayEdges S x N)).length = (rayEdges S x N).card := by
    rw [← List.toFinset_card_of_nodup (hLnd.filter _)]
    congr 1
    ext f
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hcovT f h, h⟩⟩
  have hodd : Odd (cs.map (fun c => cross (R := R) S x N c.2.edges)).sum := by
    rw [hsum, hlen, card_rayEdges]; exact odd_ray_crossings hS hx
  exact exists_odd_of_sum_odd cs _ hodd

end FormalPhys.PeierlsSurround
