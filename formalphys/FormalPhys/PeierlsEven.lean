import Mathlib

/-!
# Evenness of the Peierls boundary at every dual vertex

The contour lemma of the Peierls argument decomposes the boundary `∂S` of a finite set of
plus-spins `S ⊂ ℤ²` (the edges of the dual lattice separating `S` from its complement) into
closed contours. The combinatorial input is that **every vertex of the dual lattice meets an
even number of boundary edges** (so, by Euler/Veblen, the boundary is an edge-disjoint union of
cycles). This module proves that input:

* `even_changes`: around any 4-cycle of booleans the number of changes is even (0, 2 or 4);
* `dual_degree`: the number of boundary edges at the dual vertex `(i+½, j+½)`, i.e. of the
  four primal edges of the plaquette with corners `(i,j)`, `(i+1,j)`, `(i+1,j+1)`, `(i,j+1)`
  joining a site of `S` to one outside;
* `dual_degree_even`: **`dual_degree S i j` is even for every `S` and every dual vertex**;
* `dual_degree_le`: it is at most `4`, and it is `0` far from `S`
  (`dual_degree_eq_zero_of_far`).
-/

namespace FormalPhys.PeierlsEven

/-- The number of value changes around a 4-cycle. -/
def changes (a b c d : Bool) : ℕ :=
  (if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) + (if c ≠ d then 1 else 0) +
    (if d ≠ a then 1 else 0)

theorem even_changes (a b c d : Bool) : Even (changes a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem changes_le (a b c d : Bool) : changes a b c d ≤ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The degree of the dual vertex `(i+½, j+½)` in the boundary of `S`. -/
def dual_degree (S : Finset (ℤ × ℤ)) (i j : ℤ) : ℕ :=
  changes (decide ((i, j) ∈ S)) (decide ((i + 1, j) ∈ S)) (decide ((i + 1, j + 1) ∈ S))
    (decide ((i, j + 1) ∈ S))

/-- **Every dual vertex has even degree in the Peierls boundary.** -/
theorem dual_degree_even (S : Finset (ℤ × ℤ)) (i j : ℤ) : Even (dual_degree S i j) :=
  even_changes _ _ _ _

theorem dual_degree_le (S : Finset (ℤ × ℤ)) (i j : ℤ) : dual_degree S i j ≤ 4 :=
  changes_le _ _ _ _

/-- Dual vertices whose plaquette misses `S` are not on the boundary. -/
theorem dual_degree_eq_zero_of_far (S : Finset (ℤ × ℤ)) (i j : ℤ)
    (h1 : (i, j) ∉ S) (h2 : (i + 1, j) ∉ S) (h3 : (i + 1, j + 1) ∉ S) (h4 : (i, j + 1) ∉ S) :
    dual_degree S i j = 0 := by
  simp [dual_degree, changes, h1, h2, h3, h4]

/-- Inside `S` (all four corners in `S`) there are no boundary edges either. -/
theorem dual_degree_eq_zero_of_inside (S : Finset (ℤ × ℤ)) (i j : ℤ)
    (h1 : (i, j) ∈ S) (h2 : (i + 1, j) ∈ S) (h3 : (i + 1, j + 1) ∈ S) (h4 : (i, j + 1) ∈ S) :
    dual_degree S i j = 0 := by
  simp [dual_degree, changes, h1, h2, h3, h4]

/-- Example: a single site has a boundary square, each of its four corners of degree `2`. -/
example : dual_degree {(0, 0)} 0 0 = 2 ∧ dual_degree {(0, 0)} (-1) (-1) = 2 := by decide

end FormalPhys.PeierlsEven
