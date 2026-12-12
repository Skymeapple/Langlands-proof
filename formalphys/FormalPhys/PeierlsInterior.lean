import FormalPhys.PeierlsDistance

/-!
# The parity interior of a contour and its boundary

For a closed walk `γ` of the (dual) square lattice, call the site `y` **inside** `γ` when `γ`
crosses the horizontal ray from `y` an odd number of times (`PeierlsDistance.rayS`). This
module proves that the boundary of the interior is `γ` itself (mod 2), the fact behind the
Peierls flip map (`PeierlsEnergy.lean`): flipping the spins inside `γ` changes the boundary
exactly by `γ`.

* `boundary_parity`: in any graph, a closed walk crosses the edge boundary of any vertex set an
  even number of times;
* `ray_horizontal`: `ray(y) = ray(y + e₁) + #(γ-edges separating y from y + e₁)`;
* `ray_vertical`: `ray(y) + ray(y + e₂) + #(γ-edges separating y from y + e₂)` is even;
* `inside_change_horizontal`, `inside_change_vertical`: **two neighbouring sites have
  different inside status iff `γ` uses the dual edge separating them an odd number of times**.
-/

namespace FormalPhys.PeierlsInterior

open SimpleGraph FormalPhys.GridCycles FormalPhys.PeierlsDistance

/-- Edges crossing the boundary of the vertex set `M`. -/
def crossS {V : Type*} (M : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => M u != M v, fun u v => by
    show (M u != M v) = (M v != M u); cases M u <;> cases M v <;> rfl⟩

theorem walk_parity {V : Type*} {G : SimpleGraph V} (M : V → Bool) {p q : V} (w : G.Walk p q) :
    (w.edges.countP (crossS M)) % 2 = ((if M p then 1 else 0) + (if M q then 1 else 0)) % 2 := by
  induction w with
  | nil => split_ifs <;> simp
  | @cons a b c h w ih =>
    rw [Walk.edges_cons, List.countP_cons]
    have hh : crossS M s(a, b) = (M a != M b) := rfl
    rw [hh]
    revert ih; cases M a <;> cases M b <;> cases M c <;> simp <;> omega

/-- **Boundary parity.** -/
theorem boundary_parity {V : Type*} {G : SimpleGraph V} (M : V → Bool) {p : V}
    (w : G.Walk p p) : Even (w.edges.countP (crossS M)) := by
  have := walk_parity M w
  exact Nat.even_iff.2 (by split_ifs at this <;> omega)

theorem countP_or {α : Type*} (l : List α) (a b : α → Bool) (h : ∀ e ∈ l, ¬(a e ∧ b e)) :
    l.countP (fun e => a e || b e) = l.countP a + l.countP b := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.countP_cons]
    rw [ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have := h e (List.mem_cons_self _ _)
    revert this; cases a e <;> cases b e <;> simp <;> omega

/-- The dual edge separating `y` from `y + e₁`. -/
def sepH (y : ℤ × ℤ) : Sym2 (ℤ × ℤ) → Bool := fun e => decide (e = s((y.1, y.2 - 1), (y.1, y.2)))

/-- The dual edge separating `y` from `y + e₂`. -/
def sepV (y : ℤ × ℤ) : Sym2 (ℤ × ℤ) → Bool := fun e => decide (e = s((y.1 - 1, y.2), (y.1, y.2)))

theorem ray_horizontal {p : ℤ × ℤ} (γ : grid.Walk p p) (y : ℤ × ℤ) :
    γ.edges.countP (rayS y) = γ.edges.countP (rayS (y.1 + 1, y.2)) + γ.edges.countP (sepH y) := by
  rw [← countP_or]
  · apply List.countP_congr
    intro e _
    induction e using Sym2.ind with
    | h u v =>
      simp only [rayS, Sym2.lift_mk, rayE, sepH, Bool.or_eq_true, decide_eq_true_eq, Sym2.eq_iff,
        Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hc : u.1 = y.1
        · right
          rcases le_total u.2 v.2 with h | h
          · rw [min_eq_left h] at h2; rw [max_eq_right h] at h3
            left; omega
          · rw [min_eq_right h] at h2; rw [max_eq_left h] at h3
            right; omega
        · left; exact ⟨h1, h2, h3, by omega⟩
      · rintro (⟨h1, h2, h3, h4⟩ | (h | h))
        · exact ⟨h1, h2, h3, by omega⟩
        · refine ⟨by omega, ?_, ?_, by omega⟩ <;> omega
        · refine ⟨by omega, ?_, ?_, by omega⟩ <;> omega
  · intro e _ ⟨h1, h2⟩
    induction e using Sym2.ind with
    | h u v =>
      simp only [rayS, Sym2.lift_mk, rayE, sepH, decide_eq_true_eq, Sym2.eq_iff,
        Prod.ext_iff] at h1 h2
      omega


/-- The half-row `{(a, y₂) : a ≥ y₁}` of dual vertices. -/
def halfRow (y : ℤ × ℤ) : ℤ × ℤ → Bool := fun a => decide (a.2 = y.2 ∧ y.1 ≤ a.1)

theorem grid_adj_cases {u v : ℤ × ℤ} (h : grid.Adj u v) :
    v = (u.1 + 1, u.2) ∨ v = (u.1 - 1, u.2) ∨ v = (u.1, u.2 + 1) ∨ v = (u.1, u.2 - 1) := by
  have h' : |u.1 - v.1| + |u.2 - v.2| = 1 := h
  obtain ⟨v1, v2⟩ := v
  simp only [Prod.ext_iff] at h' ⊢
  rcases abs_cases (u.1 - v1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (u.2 - v2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

theorem cross_halfRow (y u v : ℤ × ℤ) (h : grid.Adj u v) :
    crossS (halfRow y) s(u, v) =
      ((rayS y s(u, v) || rayS (y.1, y.2 + 1) s(u, v)) || sepV y s(u, v)) := by
  show (halfRow y u != halfRow y v) = _
  obtain ⟨u1, u2⟩ := u
  obtain ⟨y1, y2⟩ := y
  rcases grid_adj_cases h with rfl | rfl | rfl | rfl <;>
  · simp only [halfRow, rayS, Sym2.lift_mk, rayE, sepV, Sym2.eq_iff, Prod.ext_iff]
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_decide, Bool.or_eq_true, decide_eq_true_eq,
      iff_iff_implies_and_implies]
    by_cases hy : y1 ≤ u1 <;> simp [hy] <;> omega

theorem ray_vertical {p : ℤ × ℤ} (γ : grid.Walk p p) (y : ℤ × ℤ) :
    Even (γ.edges.countP (rayS y) + γ.edges.countP (rayS (y.1, y.2 + 1)) +
      γ.edges.countP (sepV y)) := by
  have hb := boundary_parity (halfRow y) γ
  have hc : γ.edges.countP (crossS (halfRow y)) =
      γ.edges.countP (fun e => (rayS y e || rayS (y.1, y.2 + 1) e) || sepV y e) := by
    apply List.countP_congr
    intro e he
    induction e using Sym2.ind with
    | h u v => rw [cross_halfRow y u v (γ.adj_of_mem_edges he)]
  rw [hc, countP_or, countP_or] at hb
  · exact hb
  · intro e he ⟨h1, h2⟩
    induction e using Sym2.ind with
    | h u v =>
      simp only [rayS, Sym2.lift_mk, rayE, decide_eq_true_eq] at h1 h2
      omega
  · intro e he ⟨h1, h2⟩
    induction e using Sym2.ind with
    | h u v =>
      simp only [rayS, Sym2.lift_mk, rayE, sepV, Bool.or_eq_true, decide_eq_true_eq,
        Sym2.eq_iff, Prod.ext_iff] at h1 h2
      omega

/-- Inside: odd number of ray crossings. -/
def Inside {p : ℤ × ℤ} (γ : grid.Walk p p) (y : ℤ × ℤ) : Prop := Odd (γ.edges.countP (rayS y))

/-- **Interior changes across a horizontal bond iff `γ` uses the separating edge oddly.** -/
theorem inside_change_horizontal {p : ℤ × ℤ} (γ : grid.Walk p p) (y : ℤ × ℤ) :
    (Inside γ y ↔ ¬ Inside γ (y.1 + 1, y.2)) ↔ Odd (γ.edges.countP (sepH y)) := by
  unfold Inside
  rw [ray_horizontal γ y]
  simp only [Nat.odd_iff, ← Nat.not_even_iff_odd, Nat.even_iff]
  omega

/-- **Interior changes across a vertical bond iff `γ` uses the separating edge oddly.** -/
theorem inside_change_vertical {p : ℤ × ℤ} (γ : grid.Walk p p) (y : ℤ × ℤ) :
    (Inside γ y ↔ ¬ Inside γ (y.1, y.2 + 1)) ↔ Odd (γ.edges.countP (sepV y)) := by
  unfold Inside
  have hv := ray_vertical γ y
  rw [Nat.even_iff] at hv
  simp only [Nat.odd_iff, ← Nat.not_even_iff_odd, Nat.even_iff]
  omega

theorem odd_countP_eq_iff {p : ℤ × ℤ} (γ : grid.Walk p p) (h : γ.IsTrail) (e : Sym2 (ℤ × ℤ)) :
    Odd (γ.edges.countP (fun f => decide (f = e))) ↔ e ∈ γ.edges := by
  have hc : γ.edges.countP (fun f => decide (f = e)) = γ.edges.count e := by
    rw [List.count]
    apply List.countP_congr
    intro f _
    simp only [decide_eq_true_eq, beq_iff_eq]
  rw [hc]
  have hle : γ.edges.count e ≤ 1 := List.nodup_iff_count_le_one.mp h.edges_nodup e
  constructor
  · intro ho
    apply List.count_pos_iff_mem.mp
    rcases ho with ⟨k, hk⟩; omega
  · intro hm
    have := List.count_pos_iff_mem.mpr hm
    exact ⟨0, by omega⟩

/-- **Flip map, horizontal bonds.** For a contour (trail) `γ`, the parity-interior changes
across the bond `y — y + e₁` exactly when `γ` contains the separating lattice edge. -/
theorem flip_horizontal {p : ℤ × ℤ} (γ : grid.Walk p p) (h : γ.IsTrail) (y : ℤ × ℤ) :
    (Inside γ y ↔ ¬ Inside γ (y.1 + 1, y.2)) ↔ s((y.1, y.2 - 1), (y.1, y.2)) ∈ γ.edges := by
  rw [inside_change_horizontal]; exact odd_countP_eq_iff γ h _

/-- **Flip map, vertical bonds.** -/
theorem flip_vertical {p : ℤ × ℤ} (γ : grid.Walk p p) (h : γ.IsTrail) (y : ℤ × ℤ) :
    (Inside γ y ↔ ¬ Inside γ (y.1, y.2 + 1)) ↔ s((y.1 - 1, y.2), (y.1, y.2)) ∈ γ.edges := by
  rw [inside_change_vertical]; exact odd_countP_eq_iff γ h _

end FormalPhys.PeierlsInterior
