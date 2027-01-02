import Mathlib

/-!
# The Peierls inequality for the Ising model on a finite connected graph

Edges are indexed by `ι`; edge `e` joins `u e` and `v e`. Spins on the boundary set `B` are fixed
to `+`. The probability that the spin at `o` is `-` is at most `Σ_A exp (-2β |∂A|)`, over the sets
`A ∋ o` that are connected and whose complement is connected to `B`. Such `A` have no holes, which
is what makes them countable by contours on the square lattice.
-/

namespace PhysChem.Peierls

open Finset Real Relation

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (u v : ι → V)

/-- `true` is spin `+1`, `false` is spin `-1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

def Adj (x y : V) : Prop := ∃ e, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)

/-- Boltzmann weight `exp (β Σ_e σ_{u e} σ_{v e})`. -/
noncomputable def weight (β : ℝ) (σ : V → Bool) : ℝ :=
  exp (β * ∑ e, spin (σ (u e)) * spin (σ (v e)))

/-- Configurations that are `+` on `B`. -/
def configs (B : Finset V) : Finset (V → Bool) := univ.filter fun σ => ∀ b ∈ B, σ b = true

/-- Edges with exactly one end in `A`. -/
def cut (A : Finset V) : Finset ι := univ.filter fun e => ¬ (u e ∈ A ↔ v e ∈ A)

/-- Connected set containing `o`, disjoint from `B`, with every outside vertex linked to `B`
outside the set. -/
structure IsContourSet (B : Finset V) (o : V) (A : Finset V) : Prop where
  mem : o ∈ A
  disj : ∀ b ∈ B, b ∉ A
  conn : ∀ x ∈ A, ReflTransGen (fun a b => Adj u v a b ∧ b ∈ A) x o
  compl : ∀ x, x ∉ A → ∃ b ∈ B, ReflTransGen (fun a b => Adj u v a b ∧ b ∉ A) x b

/-- Along the boundary of `A`, inner spins are `-` and outer spins are `+`. -/
def Surrounds (σ : V → Bool) (A : Finset V) : Prop :=
  ∀ x y, Adj u v x y → x ∈ A → y ∉ A → σ x = false ∧ σ y = true

variable {u v}

theorem Adj.symm {x y : V} (h : Adj u v x y) : Adj u v y x := by
  obtain ⟨e, h⟩ := h; exact ⟨e, h.symm⟩

/-- Every configuration with `-` at `o` has a contour set around `o`. -/
theorem exists_contourSet {B : Finset V} {o : V} (hG : ∀ x, ReflTransGen (Adj u v) x o)
    {σ : V → Bool} (hB : ∀ b ∈ B, σ b = true) (ho : σ o = false) :
    ∃ A, IsContourSet u v B o A ∧ Surrounds u v σ A := by
  classical
  let C : V → Prop := fun x => σ x = false ∧ ReflTransGen (fun a b => Adj u v a b ∧ σ b = false) x o
  let O : V → Prop := fun x => ¬ C x ∧ ∃ b ∈ B, ReflTransGen (fun a b => Adj u v a b ∧ ¬ C b) x b
  have hCstep : ∀ x y, Adj u v x y → σ x = false → C y → C x := fun x y h hx hy =>
    ⟨hx, .head ⟨h, hy.1⟩ hy.2⟩
  have hOstep : ∀ x y, Adj u v x y → ¬ C x → O y → O x := fun x y h hx ⟨hy, b, hb, p⟩ =>
    ⟨hx, b, hb, .head ⟨h, hy⟩ p⟩
  have hCO : ∀ x, C x → ¬ O x := fun x h h' => h'.1 h
  let A : Finset V := univ.filter fun x => ¬ O x
  have hA : ∀ x, x ∈ A ↔ ¬ O x := fun x => by simp [A]
  have hCpath : ∀ x, ReflTransGen (fun a b => Adj u v a b ∧ σ b = false) x o →
      ReflTransGen (fun a b => Adj u v a b ∧ b ∈ A) x o := by
    intro x h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h p ih => exact .head ⟨h.1, (hA _).mpr (hCO _ ⟨h.2, p⟩)⟩ ih
  refine ⟨A, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (hA o).mpr (hCO o ⟨ho, .refl⟩)
  · intro b hb h
    have hbC : ¬ C b := fun h => by
      have h1 := h.1
      rw [hB b hb] at h1
      exact Bool.noConfusion h1
    exact (hA b).mp h ⟨hbC, b, hb, .refl⟩
  · intro x hx
    have key : ∀ x, ReflTransGen (Adj u v) x o → x ∈ A →
        ReflTransGen (fun a b => Adj u v a b ∧ b ∈ A) x o := by
      intro x h
      induction h using ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | @head x y h p ih =>
        intro hx
        by_cases hC : C x
        · exact hCpath x hC.2
        · have hy : y ∈ A := (hA y).mpr fun hy => (hA x).mp hx (hOstep x y h hC hy)
          exact .head ⟨h, hy⟩ (ih hy)
    exact key x (hG x) hx
  · intro x hx
    have hxO : O x := by by_contra h; exact hx ((hA x).mpr h)
    obtain ⟨-, b, hb, p⟩ := hxO
    refine ⟨b, hb, ?_⟩
    clear hx
    induction p using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h p ih => exact .head ⟨h.1, fun hy => (hA _).mp hy ⟨h.2, b, hb, p⟩⟩ ih
  · intro x y h hx hy
    have hyO : O y := by by_contra h'; exact hy ((hA y).mpr h')
    have hxC : C x := by
      by_contra hC; exact (hA x).mp hx (hOstep x y h hC hyO)
    refine ⟨hxC.1, ?_⟩
    by_contra hσ
    exact hyO.1 (hCstep y x h.symm (by simpa using hσ) hxC)

/-- Reverse all spins in `A`. -/
def flip (A : Finset V) (σ : V → Bool) : V → Bool := fun x => if x ∈ A then !σ x else σ x

theorem flip_flip (A : Finset V) (σ : V → Bool) : flip A (flip A σ) = σ := by
  funext x; unfold flip; split_ifs <;> simp

theorem weight_flip (β : ℝ) {σ : V → Bool} {A : Finset V} (h : Surrounds u v σ A) :
    weight u v β (flip A σ) = exp (2 * β * (cut u v A).card) * weight u v β σ := by
  unfold weight
  rw [← exp_add]
  congr 1
  have key : ∀ e, spin (flip A σ (u e)) * spin (flip A σ (v e)) =
      spin (σ (u e)) * spin (σ (v e)) + if ¬ (u e ∈ A ↔ v e ∈ A) then 2 else 0 := by
    intro e
    by_cases h1 : u e ∈ A <;> by_cases h2 : v e ∈ A
    · simp only [flip, h1, h2, if_pos]
      cases σ (u e) <;> cases σ (v e) <;> simp [spin]
    · obtain ⟨a, b⟩ := h _ _ ⟨e, .inl ⟨rfl, rfl⟩⟩ h1 h2
      simp [flip, h1, h2, spin, a, b]; norm_num
    · obtain ⟨a, b⟩ := h _ _ ⟨e, .inr ⟨rfl, rfl⟩⟩ h2 h1
      simp [flip, h1, h2, spin, a, b]; norm_num
    · simp [flip, h1, h2]
  simp only [key, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold cut
  ring

open Classical in
/-- The weight of configurations surrounded by a given `A` is at most `exp (-2β|∂A|) Z`. -/
theorem sum_surrounds_le (β : ℝ) {B A : Finset V} (hA : ∀ b ∈ B, b ∉ A) :
    ∑ σ ∈ (configs B).filter (fun σ => Surrounds u v σ A), weight u v β σ ≤
      exp (-(2 * β * (cut u v A).card)) * ∑ σ ∈ configs B, weight u v β σ := by
  have h1 : ∀ σ ∈ (configs B).filter (fun σ => Surrounds u v σ A), weight u v β σ =
      exp (-(2 * β * (cut u v A).card)) * weight u v β (flip A σ) := fun σ hσ => by
    rw [weight_flip β (mem_filter.mp hσ).2, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
      one_mul]
  rw [sum_congr rfl h1, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [← sum_image (f := weight u v β) (g := flip A)
    (fun σ _ τ _ h => by rw [← flip_flip A σ, h, flip_flip])]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (exp_pos _).le
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hτ
  have := (mem_filter.mp (mem_filter.mp hσ).1).2
  refine mem_filter.mpr ⟨mem_univ _, fun b hb => ?_⟩
  rw [flip, if_neg (hA b hb)]; exact this b hb

variable (u v)

/-- Probability of `-` at `o` with `+` boundary condition on `B`. -/
noncomputable def probMinus (β : ℝ) (B : Finset V) (o : V) : ℝ :=
  (∑ σ ∈ (configs B).filter (fun σ => σ o = false), weight u v β σ) /
    ∑ σ ∈ configs B, weight u v β σ

variable {u v}

theorem sum_biUnion_le {α κ : Type*} [DecidableEq α] [DecidableEq κ] (I : Finset κ)
    (s : κ → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ I.biUnion s, f a ≤ ∑ i ∈ I, ∑ a ∈ s i, f a := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have := sum_union_inter (s₁ := s i) (s₂ := I.biUnion s) (f := f)
    have h0 : 0 ≤ ∑ a ∈ s i ∩ I.biUnion s, f a := sum_nonneg fun a _ => hf a
    linarith

open Classical in
/-- **Peierls inequality.** -/
theorem probMinus_le (β : ℝ) {B : Finset V} {o : V} (hG : ∀ x, ReflTransGen (Adj u v) x o) :
    probMinus u v β B o ≤
      ∑ A ∈ univ.filter (IsContourSet u v B o), exp (-(2 * β * (cut u v A).card)) := by
  have hZ : 0 < ∑ σ ∈ configs B, weight u v β σ :=
    sum_pos (fun _ _ => exp_pos _) ⟨fun _ => true, by simp [configs]⟩
  rw [probMinus, div_le_iff₀ hZ, sum_mul]
  calc _ ≤ ∑ σ ∈ (univ.filter (IsContourSet u v B o)).biUnion
        (fun A => (configs B).filter fun σ => Surrounds u v σ A), weight u v β σ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (exp_pos _).le
        intro σ hσ
        obtain ⟨hc, ho⟩ := mem_filter.mp hσ
        obtain ⟨A, hA, hs⟩ := exists_contourSet hG (mem_filter.mp hc).2 ho
        exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩, mem_filter.mpr ⟨hc, hs⟩⟩
    _ ≤ ∑ A ∈ univ.filter (IsContourSet u v B o),
        ∑ σ ∈ (configs B).filter (fun σ => Surrounds u v σ A), weight u v β σ :=
        sum_biUnion_le _ _ _ fun _ => (exp_pos _).le
    _ ≤ _ := sum_le_sum fun A hA => sum_surrounds_le β (mem_filter.mp hA).2.disj

end PhysChem.Peierls
