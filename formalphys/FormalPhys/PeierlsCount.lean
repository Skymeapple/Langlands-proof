import FormalPhys.PeierlsIsing
import FormalPhys.PeierlsSurround

/-!
# Counting Peierls contours: direction codes

A closed trail of the dual lattice is recorded by its starting point and its sequence of unit
steps. Since a trail never immediately retraces an edge, the step sequence is
non-backtracking. This module proves:

* `dec_dirs`: **the edges of any lattice walk are recovered from its start and its steps**;
* `dirs_nb`: **the step sequence of a trail is non-backtracking**;
* `card_NB`: **there are at most `4 · 3^{L−1}` non-backtracking sequences of `L ≥ 1` steps**.
-/

namespace FormalPhys.PeierlsCount

open SimpleGraph FormalPhys.GridCycles

/-- Unit steps: `0, 1, 2, 3` = E, N, W, S. -/
def step : Fin 4 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- The opposite direction. -/
def opp (d : Fin 4) : Fin 4 := d + 2

theorem step_opp (d : Fin 4) : step (opp d) = -step d := by
  fin_cases d <;> rfl

/-- The direction of a lattice step `u → v`. -/
def dirOf (u v : ℤ × ℤ) : Fin 4 :=
  if v = (u.1 + 1, u.2) then 0 else if v = (u.1, u.2 + 1) then 1
  else if v = (u.1 - 1, u.2) then 2 else 3

theorem add_dirOf {u v : ℤ × ℤ} (h : grid.Adj u v) : u + step (dirOf u v) = v := by
  obtain ⟨u1, u2⟩ := u
  have ne : ∀ a b c d : ℤ, a ≠ c → ((a, b) : ℤ × ℤ) ≠ (c, d) := fun a b c d h e =>
    h (congrArg Prod.fst e)
  have ne' : ∀ a b c d : ℤ, b ≠ d → ((a, b) : ℤ × ℤ) ≠ (c, d) := fun a b c d h e =>
    h (congrArg Prod.snd e)
  rcases FormalPhys.PeierlsInterior.grid_adj_cases h with rfl | rfl | rfl | rfl
  · rw [dirOf, if_pos rfl]; simp [step]
  · rw [dirOf, if_neg (ne _ _ _ _ (by omega)), if_neg (ne _ _ _ _ (by omega)), if_pos rfl]
    simp [step]; ring
  · rw [dirOf, if_neg (ne' _ _ _ _ (by omega)), if_pos rfl]; simp [step]
  · rw [dirOf, if_neg (ne' _ _ _ _ (by omega)), if_neg (ne' _ _ _ _ (by omega)),
      if_neg (ne' _ _ _ _ (by omega))]
    simp [step]; ring

/-- Edges traced from `p` by a step sequence. -/
def dec : ℤ × ℤ → List (Fin 4) → List (Sym2 (ℤ × ℤ))
  | _, [] => []
  | p, d :: ds => s(p, p + step d) :: dec (p + step d) ds

/-- The step sequence of a walk. -/
def dirs : {u v : ℤ × ℤ} → grid.Walk u v → List (Fin 4)
  | _, _, Walk.nil => []
  | u, _, Walk.cons (v := v) _ p => dirOf u v :: dirs p

theorem dec_dirs {u v : ℤ × ℤ} (w : grid.Walk u v) : dec u (dirs w) = w.edges := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    simp only [dirs, dec, Walk.edges_cons, add_dirOf h, ih]

theorem length_dirs {u v : ℤ × ℤ} (w : grid.Walk u v) : (dirs w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ p ih => simp [dirs, ih]

/-- Non-backtracking: no step is followed by its opposite. -/
def NBRel (a b : Fin 4) : Prop := b ≠ opp a

instance : DecidableRel NBRel := fun a b => inferInstanceAs (Decidable (b ≠ opp a))

theorem dirs_nb {u v : ℤ × ℤ} (w : grid.Walk u v) (hw : w.IsTrail) :
    (dirs w).Chain' NBRel := by
  induction w with
  | nil => exact List.chain'_nil
  | cons h p ih =>
    have hp := hw.of_cons
    cases p with
    | nil => exact List.chain'_singleton _
    | cons h' q =>
      rename_i a b c d
      refine List.Chain'.cons ?_ (ih hp)
      intro heq
      have e1 := add_dirOf h
      have e2 := add_dirOf h'
      rw [heq, step_opp] at e2
      generalize step (dirOf a b) = t at e1 e2
      have hd : d = a := by rw [← e2, ← e1]; abel
      subst hd
      have := hw.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at this
      exact this.1 (Or.inl (Sym2.eq_swap))

/-- Non-backtracking sequences of length `n`. -/
def NB : ℕ → Finset (List (Fin 4))
  | 0 => {[]}
  | n + 1 => (NB n).biUnion fun l =>
      (Finset.univ.filter fun d : Fin 4 => ∀ b ∈ l.take 1, NBRel d b).image (· :: l)

theorem mem_NB (n : ℕ) (l : List (Fin 4)) : l ∈ NB n ↔ l.length = n ∧ l.Chain' NBRel := by
  induction n generalizing l with
  | zero =>
    simp only [NB, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.chain'_nil⟩
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    simp only [NB, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨m, hm, d, hd, rfl⟩
      rw [ih] at hm
      refine ⟨by simp [hm.1], List.chain'_cons'.2 ⟨?_, hm.2⟩⟩
      cases m with
      | nil => simp
      | cons b m => simpa using hd
    · rintro ⟨hl, hc⟩
      cases l with
      | nil => simp at hl
      | cons d m =>
        rw [List.chain'_cons'] at hc
        refine ⟨m, (ih m).2 ⟨by simpa using hl, hc.2⟩, d, ?_, rfl⟩
        cases m with
        | nil => simp
        | cons b m => simpa using hc.1

theorem card_filter_ne (b : Fin 4) :
    (Finset.univ.filter fun d : Fin 4 => NBRel d b).card = 3 := by
  unfold NBRel opp; revert b; decide

/-- **At most `4 · 3^n` non-backtracking sequences of `n + 1` steps.** -/
theorem card_NB (n : ℕ) : (NB (n + 1)).card ≤ 4 * 3 ^ n := by
  induction n with
  | zero =>
    rw [NB, NB]
    refine (Finset.card_biUnion_le).trans ?_
    simp only [Finset.sum_singleton]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  | succ n ih =>
    rw [NB]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ l ∈ NB (n + 1), ((Finset.univ.filter fun d : Fin 4 => ∀ b ∈ l.take 1, NBRel d b).image
            (· :: l)).card
        ≤ ∑ _l ∈ NB (n + 1), 3 := by
          refine Finset.sum_le_sum fun l hl => ?_
          refine Finset.card_image_le.trans ?_
          rw [mem_NB] at hl
          cases l with
          | nil => simp at hl
          | cons b m =>
            simp only [List.take_succ_cons, List.take_zero, List.mem_singleton, forall_eq]
            rw [card_filter_ne]
      _ = 3 * (NB (n + 1)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * 3 ^ (n + 1) := by rw [pow_succ]; nlinarith

end FormalPhys.PeierlsCount
