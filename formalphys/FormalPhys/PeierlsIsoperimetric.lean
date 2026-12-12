import Mathlib

/-!
# The droplet (isoperimetric) bound behind Peierls' argument

For a finite set `S ⊂ ℤ²` of minus spins, the Ising energy cost is `2J` times the number of
boundary bonds `|∂S|`, the nearest-neighbour bonds with exactly one end in `S`. Each such bond
is counted exactly once from its endpoint inside `S` together with its direction, so
`|∂S| = #right + #left + #up + #down` (`boundary`).

* `exists_top`, `exists_bot`: a nonempty finite set of integers has a point whose successor
  (predecessor) is outside it;
* `rows_le_right`, `rows_le_left`, `cols_le_up`, `cols_le_down`: every occupied row carries a
  right and a left boundary bond, every occupied column an upper and a lower one, so
  `|∂S| ≥ 2(R + C)` (`boundary_ge`);
* `card_le_rows_cols`: `|S| ≤ R·C`;
* `isoperimetric`: **`16 |S| ≤ |∂S|²`**, i.e. `|∂S| ≥ 4√|S|`: a droplet of `n` flipped spins
  costs energy at least `8J√n`, the bound that makes large droplets exponentially suppressed;
* `boundary_ge_four`: every nonempty droplet has at least 4 boundary bonds (so every contour
  has length `≥ 4`, the first term of the Peierls contour sum in `Peierls.lean`).
-/

open Finset

namespace FormalPhys.PeierlsIsoperimetric

/-- Sites of `S` whose right neighbour is outside `S`. -/
def right (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.filter fun p => (p.1 + 1, p.2) ∉ S
/-- Sites of `S` whose left neighbour is outside `S`. -/
def left (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.filter fun p => (p.1 - 1, p.2) ∉ S
/-- Sites of `S` whose upper neighbour is outside `S`. -/
def up (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.filter fun p => (p.1, p.2 + 1) ∉ S
/-- Sites of `S` whose lower neighbour is outside `S`. -/
def down (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S.filter fun p => (p.1, p.2 - 1) ∉ S

/-- The number of boundary bonds `|∂S|`. -/
def boundary (S : Finset (ℤ × ℤ)) : ℕ :=
  (right S).card + (left S).card + (up S).card + (down S).card

/-- Occupied rows and columns. -/
def rows (S : Finset (ℤ × ℤ)) : Finset ℤ := S.image Prod.snd
def cols (S : Finset (ℤ × ℤ)) : Finset ℤ := S.image Prod.fst

theorem exists_top {T : Finset ℤ} (h : T.Nonempty) : ∃ x ∈ T, x + 1 ∉ T :=
  ⟨T.max' h, T.max'_mem h, fun hm => by have := T.le_max' _ hm; omega⟩

theorem exists_bot {T : Finset ℤ} (h : T.Nonempty) : ∃ x ∈ T, x - 1 ∉ T :=
  ⟨T.min' h, T.min'_mem h, fun hm => by have := T.min'_le _ hm; omega⟩

theorem rows_le_right (S : Finset (ℤ × ℤ)) : (rows S).card ≤ (right S).card := by
  refine le_trans (card_le_card (t := (right S).image Prod.snd) ?_) card_image_le
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
  have hne : ((S.filter fun q => q.2 = p.2).image Prod.fst).Nonempty :=
    ⟨p.1, mem_image.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩, rfl⟩⟩
  obtain ⟨x, hx, hx1⟩ := exists_top hne
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
  obtain ⟨hqS, hqy⟩ := mem_filter.1 hq
  refine mem_image.2 ⟨q, mem_filter.2 ⟨hqS, fun h => hx1 ?_⟩, hqy⟩
  exact mem_image.2 ⟨(q.1 + 1, q.2), mem_filter.2 ⟨h, hqy⟩, rfl⟩

theorem rows_le_left (S : Finset (ℤ × ℤ)) : (rows S).card ≤ (left S).card := by
  refine le_trans (card_le_card (t := (left S).image Prod.snd) ?_) card_image_le
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
  have hne : ((S.filter fun q => q.2 = p.2).image Prod.fst).Nonempty :=
    ⟨p.1, mem_image.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩, rfl⟩⟩
  obtain ⟨x, hx, hx1⟩ := exists_bot hne
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
  obtain ⟨hqS, hqy⟩ := mem_filter.1 hq
  refine mem_image.2 ⟨q, mem_filter.2 ⟨hqS, fun h => hx1 ?_⟩, hqy⟩
  exact mem_image.2 ⟨(q.1 - 1, q.2), mem_filter.2 ⟨h, hqy⟩, rfl⟩

theorem cols_le_up (S : Finset (ℤ × ℤ)) : (cols S).card ≤ (up S).card := by
  refine le_trans (card_le_card (t := (up S).image Prod.fst) ?_) card_image_le
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  have hne : ((S.filter fun q => q.1 = p.1).image Prod.snd).Nonempty :=
    ⟨p.2, mem_image.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩, rfl⟩⟩
  obtain ⟨y, hy, hy1⟩ := exists_top hne
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
  obtain ⟨hqS, hqx⟩ := mem_filter.1 hq
  refine mem_image.2 ⟨q, mem_filter.2 ⟨hqS, fun h => hy1 ?_⟩, hqx⟩
  exact mem_image.2 ⟨(q.1, q.2 + 1), mem_filter.2 ⟨h, hqx⟩, rfl⟩

theorem cols_le_down (S : Finset (ℤ × ℤ)) : (cols S).card ≤ (down S).card := by
  refine le_trans (card_le_card (t := (down S).image Prod.fst) ?_) card_image_le
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  have hne : ((S.filter fun q => q.1 = p.1).image Prod.snd).Nonempty :=
    ⟨p.2, mem_image.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩, rfl⟩⟩
  obtain ⟨y, hy, hy1⟩ := exists_bot hne
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
  obtain ⟨hqS, hqx⟩ := mem_filter.1 hq
  refine mem_image.2 ⟨q, mem_filter.2 ⟨hqS, fun h => hy1 ?_⟩, hqx⟩
  exact mem_image.2 ⟨(q.1, q.2 - 1), mem_filter.2 ⟨h, hqx⟩, rfl⟩

theorem boundary_ge (S : Finset (ℤ × ℤ)) :
    2 * ((rows S).card + (cols S).card) ≤ boundary S := by
  have := rows_le_right S; have := rows_le_left S; have := cols_le_up S
  have := cols_le_down S; unfold boundary; omega

theorem card_le_rows_cols (S : Finset (ℤ × ℤ)) : S.card ≤ (cols S).card * (rows S).card := by
  rw [← card_product]
  exact card_le_card fun p hp => mem_product.2
    ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩

/-- **Discrete isoperimetric inequality** `16 |S| ≤ |∂S|²`. -/
theorem isoperimetric (S : Finset (ℤ × ℤ)) : 16 * S.card ≤ boundary S ^ 2 := by
  have h1 := boundary_ge S
  have h2 := card_le_rows_cols S
  set R := (rows S).card; set C := (cols S).card
  have h3 : 16 * (C * R) ≤ (2 * (R + C)) ^ 2 := by
    have : 4 * (C * R) ≤ (R + C) ^ 2 := by
      zify; nlinarith [sq_nonneg ((R : ℤ) - C)]
    nlinarith
  calc 16 * S.card ≤ 16 * (C * R) := by omega
    _ ≤ (2 * (R + C)) ^ 2 := h3
    _ ≤ boundary S ^ 2 := Nat.pow_le_pow_left h1 2

/-- Every nonempty droplet has at least four boundary bonds. -/
theorem boundary_ge_four {S : Finset (ℤ × ℤ)} (h : S.Nonempty) : 4 ≤ boundary S := by
  have h1 := boundary_ge S
  obtain ⟨p, hp⟩ := h
  have hr : 1 ≤ (rows S).card := card_pos.2 ⟨p.2, mem_image_of_mem _ hp⟩
  have hc : 1 ≤ (cols S).card := card_pos.2 ⟨p.1, mem_image_of_mem _ hp⟩
  omega

/-- The bound is sharp: an `n × n` square has `|∂S| = 4n`, `|S| = n²`. -/
theorem square_example : boundary ((Finset.range 3 ×ˢ Finset.range 3).image
    fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) = 12 := by decide

end FormalPhys.PeierlsIsoperimetric
