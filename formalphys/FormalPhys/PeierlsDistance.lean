import FormalPhys.GridCycles

/-!
# A contour enclosing `x` and crossing its ray at distance `k` has length `> 2k`

The geometric estimate of the Peierls argument: a contour around the site `x` of length `n`
meets the horizontal ray from `x` within distance `< n/2`, so there are at most `n/2` choices
for its crossing point. For closed walks in the square lattice (`GridCycles.grid`):

* `line_parity`: crossings of the full horizontal line between rows `x₂ − 1` and `x₂` change
  the side of the line, so **a closed walk crosses the line an even number of times**
  (`closed_line_even`);
* `ray_eq_line`: a walk staying in columns `≥ x₁` crosses the ray from `x` exactly as often as
  the line;
* `exists_left`: hence **a closed walk crossing the ray an odd number of times visits a column
  `< x₁`**;
* `length_ge_dist`: a walk changes the column by at most one per step;
* `closed_length_ge`: a closed walk through `u` and `v` has length `≥ 2|u₁ − v₁|`;
* `crossing_distance`: **if a closed walk crosses the ray an odd number of times and visits
  the crossing column `x₁ + k`, its length is at least `2(k + 1)`**.
-/

namespace FormalPhys.PeierlsDistance

open SimpleGraph FormalPhys.GridCycles

variable (x : ℤ × ℤ)

/-- Indicator of an edge crossing the horizontal line between rows `x₂ − 1` and `x₂`. -/
def lineE (u v : ℤ × ℤ) : Bool := decide (u.1 = v.1 ∧ min u.2 v.2 = x.2 - 1 ∧ max u.2 v.2 = x.2)

/-- Indicator of an edge crossing the ray from `x` (column `≥ x₁`). -/
def rayE (u v : ℤ × ℤ) : Bool :=
  decide (u.1 = v.1 ∧ min u.2 v.2 = x.2 - 1 ∧ max u.2 v.2 = x.2 ∧ x.1 ≤ u.1)

def lineS : Sym2 (ℤ × ℤ) → Bool :=
  Sym2.lift ⟨lineE x, fun u v => by simp only [lineE, min_comm, max_comm, eq_comm (a := u.1)]⟩

def rayS : Sym2 (ℤ × ℤ) → Bool :=
  Sym2.lift ⟨rayE x, fun u v => by
    simp only [rayE, decide_eq_decide, min_comm, max_comm]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1.symm, h2, h3, by omega⟩⟩

/-- Side of the line. -/
def side (u : ℤ × ℤ) : ℕ := if x.2 ≤ u.2 then 1 else 0

theorem step (u v : ℤ × ℤ) (h : grid.Adj u v) :
    (if lineE x u v then 1 else 0) % 2 = (side x u + side x v) % 2 := by
  have h' : |u.1 - v.1| + |u.2 - v.2| = 1 := h
  simp only [lineE, side]
  rcases abs_cases (u.1 - v.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (u.2 - v.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  · split_ifs <;> simp_all <;> omega

theorem line_parity {p q : ℤ × ℤ} (w : grid.Walk p q) :
    (w.edges.countP (lineS x)) % 2 = (side x p + side x q) % 2 := by
  induction w with
  | nil => simp; omega
  | @cons a b c h w ih =>
    rw [Walk.edges_cons, List.countP_cons]
    have hs := step x a b h
    have hhead : lineS x s(a, b) = lineE x a b := rfl
    rw [hhead]
    split_ifs at hs ⊢ <;> simp at hs <;> omega

theorem closed_line_even {p : ℤ × ℤ} (w : grid.Walk p p) : Even (w.edges.countP (lineS x)) := by
  have := line_parity x w
  exact Nat.even_iff.2 (by omega)

theorem ray_eq_line {p q : ℤ × ℤ} (w : grid.Walk p q) (hw : ∀ v ∈ w.support, x.1 ≤ v.1) :
    w.edges.countP (rayS x) = w.edges.countP (lineS x) := by
  apply List.countP_congr
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hu := hw u (w.fst_mem_support_of_mem_edges he)
    simp only [rayS, lineS, Sym2.lift_mk, rayE, lineE, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hu⟩

/-- **A closed walk crossing the ray an odd number of times visits a column `< x₁`.** -/
theorem exists_left {p : ℤ × ℤ} (w : grid.Walk p p) (hodd : Odd (w.edges.countP (rayS x))) :
    ∃ v ∈ w.support, v.1 < x.1 := by
  by_contra h
  push_neg at h
  rw [ray_eq_line x w h] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) (closed_line_even x w)

theorem length_ge_dist {p q : ℤ × ℤ} (w : grid.Walk p q) : |p.1 - q.1| ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have h' : |a.1 - b.1| + |a.2 - b.2| = 1 := h
    rw [Walk.length_cons]; push_cast
    have := abs_sub_le a.1 b.1 c.1
    have := abs_nonneg (a.2 - b.2)
    linarith

theorem closed_length_ge {p u v : ℤ × ℤ} (w : grid.Walk p p) (hu : u ∈ w.support)
    (hv : v ∈ w.support) : 2 * |u.1 - v.1| ≤ w.length := by
  obtain ⟨A, B, rfl⟩ := Walk.mem_support_iff_exists_append.1 hu
  rw [Walk.mem_support_append_iff] at hv
  rw [Walk.length_append]; push_cast
  have hB := length_ge_dist B
  have hA := length_ge_dist A
  rcases hv with hv | hv
  · obtain ⟨A1, A2, rfl⟩ := Walk.mem_support_iff_exists_append.1 hv
    rw [Walk.length_append] at hA ⊢; push_cast at hA ⊢
    have h1 := length_ge_dist A1
    have h2 := length_ge_dist A2
    have t1 := abs_sub_le u.1 p.1 v.1
    have t3 := abs_sub_comm v.1 u.1
    linarith
  · obtain ⟨B1, B2, rfl⟩ := Walk.mem_support_iff_exists_append.1 hv
    rw [Walk.length_append] at hB ⊢; push_cast at hB ⊢
    have h1 := length_ge_dist B1
    have h2 := length_ge_dist B2
    have t1 := abs_sub_le u.1 p.1 v.1
    have t2 := abs_sub_comm v.1 p.1
    have t3 := abs_sub_comm u.1 p.1
    linarith

/-- **The distance bound.** -/
theorem crossing_distance {p : ℤ × ℤ} (w : grid.Walk p p)
    (hodd : Odd (w.edges.countP (rayS x))) {k : ℤ} (hk : 0 ≤ k)
    (hc : (x.1 + k, x.2) ∈ w.support) : 2 * (k + 1) ≤ w.length := by
  obtain ⟨v, hv, hlt⟩ := exists_left x w hodd
  have := closed_length_ge w hc hv
  have habs : k + 1 ≤ |(x.1 + k, x.2).1 - v.1| := by
    simp only; rw [abs_of_pos (by omega)]; omega
  linarith

end FormalPhys.PeierlsDistance
