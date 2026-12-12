import FormalPhys.PeierlsInterior
import FormalPhys.PeierlsContours

/-!
# The Peierls flip map at the level of configurations

Let `γ` be a contour (a closed trail of the dual lattice) and let `S'` be the configuration
obtained from `S` by flipping every site inside `γ` in the parity sense
(`PeierlsInterior.Inside`). Then for every dual edge `{p, q}`:

* `flip_bd`: **`{p, q}` is a boundary edge of `S'` iff exactly one of "`{p, q}` is a boundary
  edge of `S`" and "`{p, q}` is an edge of `γ`" holds**, i.e. `∂S' = ∂S △ γ`;
* `flip_removes`: in particular, if `γ ⊆ ∂S` then **`∂S' = ∂S ∖ γ`**: flipping the interior
  removes exactly the contour `γ` from the boundary, which is the map `T_γ` consumed by
  `PeierlsEnergy.contour_removal`.

The dual vertex `(i, j)` stands for `(i + ½, j + ½)`, as in `PeierlsContours.lean`; the
separating-edge conventions there and in `PeierlsInterior.lean` agree.
-/

namespace FormalPhys.PeierlsFlip

open SimpleGraph FormalPhys.GridCycles FormalPhys.PeierlsContours FormalPhys.PeierlsInterior

theorem key {A B a b E : Prop} (hf : (a ↔ ¬ b) ↔ E) :
    (((A ↔ ¬ a) ↔ ¬ (B ↔ ¬ b)) ↔ ((A ↔ ¬ B) ↔ ¬ E)) := by
  rw [← hf]
  by_cases hA : A <;> by_cases hB : B <;> by_cases ha : a <;> by_cases hb : b <;> simp [*]

/-- **`∂S' = ∂S △ γ`** for the configuration `S'` flipped inside the contour `γ`. -/
theorem flip_bd {o : ℤ × ℤ} (γ : grid.Walk o o) (hγ : γ.IsTrail) (S S' : Finset (ℤ × ℤ))
    (hS' : ∀ y, y ∈ S' ↔ (y ∈ S ↔ ¬ Inside γ y)) {p q : ℤ × ℤ} (hpq : grid.Adj p q) :
    bd S' p q ↔ (bd S p q ↔ s(p, q) ∉ γ.edges) := by
  obtain ⟨p1, p2⟩ := p
  rcases grid_adj_cases hpq with rfl | rfl | rfl | rfl
  · have hf := flip_vertical γ hγ (p1 + 1, p2)
    simp only [add_sub_cancel_right] at hf
    rw [bd_right, bd_right, hS', hS']
    exact key hf
  · have hf := flip_vertical γ hγ (p1, p2)
    rw [Sym2.eq_swap] at hf
    rw [bd_left, bd_left, hS', hS']
    exact key hf
  · have hf := flip_horizontal γ hγ (p1, p2 + 1)
    simp only [add_sub_cancel_right] at hf
    rw [bd_up, bd_up, hS', hS']
    exact key hf
  · have hf := flip_horizontal γ hγ (p1, p2)
    rw [Sym2.eq_swap] at hf
    rw [bd_down, bd_down, hS', hS']
    exact key hf

/-- **The flip removes exactly `γ`:** if every edge of `γ` is a boundary edge of `S`, the
boundary edges of the flipped configuration are those of `S` not on `γ`. -/
theorem flip_removes {o : ℤ × ℤ} (γ : grid.Walk o o) (hγ : γ.IsTrail) (S S' : Finset (ℤ × ℤ))
    (hS' : ∀ y, y ∈ S' ↔ (y ∈ S ↔ ¬ Inside γ y))
    (hsub : ∀ p q, s(p, q) ∈ γ.edges → bd S p q) {p q : ℤ × ℤ} (hpq : grid.Adj p q) :
    bd S' p q ↔ (bd S p q ∧ s(p, q) ∉ γ.edges) := by
  rw [flip_bd γ hγ S S' hS' hpq]
  have h := hsub p q
  constructor
  · intro h'
    by_cases hm : s(p, q) ∈ γ.edges
    · exact absurd (h hm) (fun hb => (h'.mp hb) hm)
    · exact ⟨h'.mpr hm, hm⟩
  · rintro ⟨hb, hm⟩
    exact ⟨fun _ => hm, fun _ => hb⟩

/-- Applying the flip twice restores the boundary: `∂S'' = ∂S` (as `(∂S △ γ) △ γ = ∂S`). -/
theorem flip_involutive {o : ℤ × ℤ} (γ : grid.Walk o o)
    (S S' S'' : Finset (ℤ × ℤ)) (hS' : ∀ y, y ∈ S' ↔ (y ∈ S ↔ ¬ Inside γ y))
    (hS'' : ∀ y, y ∈ S'' ↔ (y ∈ S' ↔ ¬ Inside γ y)) (y : ℤ × ℤ) : y ∈ S'' ↔ y ∈ S := by
  rw [hS'', hS']; tauto

/-- **The interior of a contour lies in any box containing the contour.** -/
theorem inside_mem_box {o : ℤ × ℤ} (γ : grid.Walk o o) {R : ℤ} (hγ : ∀ v ∈ γ.support, v ∈ box R)
    {y : ℤ × ℤ} (hy : Inside γ y) : y ∈ box R := by
  have hbox : ∀ v ∈ γ.support, -R ≤ v.1 ∧ v.1 ≤ R ∧ -R ≤ v.2 ∧ v.2 ≤ R := by
    intro v hv
    have := hγ v hv
    simp only [box, Finset.mem_product, Finset.mem_Icc] at this
    omega
  obtain ⟨v, hv, hlt⟩ := FormalPhys.PeierlsDistance.exists_left y γ hy
  have hpos : 0 < γ.edges.countP (FormalPhys.PeierlsDistance.rayS y) := by
    rcases hy with ⟨k, hk⟩; omega
  obtain ⟨e, he, hr⟩ := (List.countP_pos _).mp hpos
  induction e using Sym2.ind with
  | h a b =>
    have ha := hbox a (γ.fst_mem_support_of_mem_edges he)
    have hb := hbox b (γ.snd_mem_support_of_mem_edges he)
    have hv' := hbox v hv
    simp only [FormalPhys.PeierlsDistance.rayS, Sym2.lift_mk, FormalPhys.PeierlsDistance.rayE,
      decide_eq_true_eq] at hr
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    omega

open Classical in
/-- The configuration flipped inside `γ`, within the box. -/
noncomputable def flipSet {o : ℤ × ℤ} (γ : grid.Walk o o) (R : ℤ) (S : Finset (ℤ × ℤ)) :
    Finset (ℤ × ℤ) :=
  symmDiff S ((box R).filter (fun y => Inside γ y))

theorem mem_flipSet {o : ℤ × ℤ} (γ : grid.Walk o o) {R : ℤ} (hγ : ∀ v ∈ γ.support, v ∈ box R)
    (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) : y ∈ flipSet γ R S ↔ (y ∈ S ↔ ¬ Inside γ y) := by
  have := @inside_mem_box _ γ R hγ y
  simp only [flipSet, Finset.mem_symmDiff, Finset.mem_filter]
  tauto

theorem flipSet_subset {o : ℤ × ℤ} (γ : grid.Walk o o) {R : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ box R) : flipSet γ R S ⊆ box R := by
  intro y hy
  simp only [flipSet, Finset.mem_symmDiff, Finset.mem_filter] at hy
  rcases hy with ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
  · exact hS h
  · exact h

/-- **The flip map is injective** (it is an involution). -/
theorem flipSet_injective {o : ℤ × ℤ} (γ : grid.Walk o o) {R : ℤ}
    (hγ : ∀ v ∈ γ.support, v ∈ box R) : Function.Injective (flipSet γ R) := by
  intro S T h
  ext y
  have h1 := mem_flipSet γ hγ S y
  have h2 := mem_flipSet γ hγ T y
  rw [h] at h1
  rw [h1] at h2
  tauto

end FormalPhys.PeierlsFlip
