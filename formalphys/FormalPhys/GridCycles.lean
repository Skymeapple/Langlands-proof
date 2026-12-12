import Mathlib

/-!
# Cycles of the square lattice have even length `≥ 4`

The Peierls bound counts contours by length. On the (dual) square lattice `ℤ²` with
nearest-neighbour adjacency:

* `grid`: the lattice graph, `p ~ q ⇔ |p₁ − q₁| + |p₂ − q₂| = 1`;
* `parity_step`: each step flips the parity of `p₁ + p₂`;
* `walk_length_parity`: a walk from `p` to `q` has length `≡ (p₁ + p₂) − (q₁ + q₂) (mod 2)`;
* `closed_walk_even`: **every closed walk has even length** (the lattice is bipartite);
* `cycle_length_ge_four`: **every cycle (in particular every Peierls contour) has length
  `≥ 4`**, with equality for the boundary of a single plaquette (`plaquette`).
-/

namespace FormalPhys.GridCycles

open SimpleGraph

/-- The square lattice. -/
def grid : SimpleGraph (ℤ × ℤ) where
  Adj p q := |p.1 - q.1| + |p.2 - q.2| = 1
  symm p q h := by simpa [abs_sub_comm] using h
  loopless p h := by simp at h

theorem parity_step {p q : ℤ × ℤ} (h : grid.Adj p q) : (p.1 + p.2) % 2 ≠ (q.1 + q.2) % 2 := by
  have h' : |p.1 - q.1| + |p.2 - q.2| = 1 := h
  rcases abs_cases (p.1 - q.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (p.2 - q.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

theorem walk_length_parity {p q : ℤ × ℤ} (w : grid.Walk p q) :
    ((p.1 + p.2) - (q.1 + q.2) + w.length) % 2 = 0 := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have := parity_step h
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    omega

/-- **Closed walks on the lattice have even length.** -/
theorem closed_walk_even {p : ℤ × ℤ} (w : grid.Walk p p) : Even w.length := by
  have := walk_length_parity w
  simp only [sub_self, zero_add] at this
  exact Nat.even_iff.2 (by omega)

/-- **Lattice cycles (Peierls contours) have length at least `4`.** -/
theorem cycle_length_ge_four {p : ℤ × ℤ} {c : grid.Walk p p} (hc : c.IsCycle) :
    4 ≤ c.length := by
  have h3 := hc.three_le_length
  obtain ⟨k, hk⟩ := closed_walk_even c
  omega

/-- The boundary of a plaquette is a cycle of length `4`. -/
theorem plaquette :
    ∃ c : grid.Walk (0, 0) (0, 0), c.IsCycle ∧ c.length = 4 := by
  have a1 : grid.Adj (0, 0) (1, 0) := by show |(0:ℤ) - 1| + |(0:ℤ) - 0| = 1; norm_num
  have a2 : grid.Adj (1, 0) (1, 1) := by show |(1:ℤ) - 1| + |(0:ℤ) - 1| = 1; norm_num
  have a3 : grid.Adj (1, 1) (0, 1) := by show |(1:ℤ) - 0| + |(1:ℤ) - 1| = 1; norm_num
  have a4 : grid.Adj (0, 1) (0, 0) := by show |(0:ℤ) - 0| + |(1:ℤ) - 0| = 1; norm_num
  refine ⟨.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · simp [Walk.isPath_def, Walk.support_cons, Prod.ext_iff]
  · simp [Walk.edges_cons]

end FormalPhys.GridCycles
