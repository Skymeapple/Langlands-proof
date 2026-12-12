import Mathlib

/-!
# The reflection principle and the excursion-set factor of two

The Press–Schechter count of collapsed mass (`PressSchechter.lean`) misses exactly half of
the mass: a region of smoothed overdensity `δ_S` below the collapse barrier `δ_c` at the
current smoothing scale may already have crossed the barrier at a larger scale.  The
excursion-set theory of Bond, Cole, Efstathiou and Kaiser repairs this.  As the smoothing
scale shrinks, `δ_S` performs a random walk, and the collapsed fraction is the fraction of
walks that have **ever** crossed `δ_c`.  This is twice the naive fraction, by the reflection
principle.

This file proves the reflection principle exactly for the simple random walk with `±1` steps
(`step`), started at `0`, over `n` steps (`paths`):

* `refl` reflects a walk after its first visit to the barrier `m`; it is an involution
  (`refl_refl`) that preserves visits (`refl_hits`) and sends the endpoint `S` to `2m − S`
  (`refl_pos`);
* a walk ending at or above `m ≥ 0` must have visited `m` (`hits_of_le`, a discrete
  intermediate value theorem), and visiting `m` means reaching it at some time `k ≤ n`
  (`hits_iff`);
* **reflection principle**: `#{visit m, S_n < m} = #{S_n > m}` (`reflection`);
* **first passage**: `#{visit m} = #{S_n ≥ m} + #{S_n > m}` (`first_passage`), i.e.
  **`#{ever cross} = 2·#{S_n > m} + #{S_n = m}`** (`twice_naive`): in the diffusive limit the
  walks that ever cross the barrier are twice those found above it at the end, which is the
  excursion-set factor `2` of Press–Schechter.
-/

namespace FormalPhys.ExcursionReflection

/-- A step of the walk. -/
def step (b : Bool) : ℤ := if b then 1 else -1

theorem step_not (b : Bool) : step (!b) = -step b := by cases b <;> rfl

/-- Position after walking `l` from `s`. -/
def pos (s : ℤ) (l : List Bool) : ℤ := s + (l.map step).sum

theorem pos_nil (s : ℤ) : pos s [] = s := by simp [pos]

theorem pos_cons (s : ℤ) (b : Bool) (l : List Bool) : pos s (b :: l) = pos (s + step b) l := by
  simp [pos]; ring

theorem sum_map_not (l : List Bool) : ((l.map not).map step).sum = -(l.map step).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, step_not]; ring

theorem pos_map_not (s : ℤ) (l : List Bool) : pos s (l.map not) = 2 * s - pos s l := by
  unfold pos; rw [sum_map_not]; ring

/-- Does the walk from `s` along `l` visit `m` (including at time `0`)? -/
def hits (m : ℤ) : ℤ → List Bool → Bool
  | s, [] => decide (s = m)
  | s, b :: l => decide (s = m) || hits m (s + step b) l

/-- Reflection after the first visit to `m`. -/
def refl (m : ℤ) : ℤ → List Bool → List Bool
  | _, [] => []
  | s, b :: l => if s = m then (b :: l).map not else b :: refl m (s + step b) l

variable (m : ℤ)

theorem refl_length (s : ℤ) (l : List Bool) : (refl m s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [refl]
    split_ifs
    · simp
    · simp [ih]

theorem refl_refl (s : ℤ) (l : List Bool) : refl m s (refl m s l) = l := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    by_cases hs : s = m
    · simp [refl, hs, List.map_map, Function.comp_def]
    · simp [refl, hs, ih]

theorem refl_hits (s : ℤ) (l : List Bool) : hits m s (refl m s l) = hits m s l := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    by_cases hs : s = m
    · simp [refl, hits, hs]
    · simp [refl, hits, hs, ih]

theorem refl_pos (s : ℤ) (l : List Bool) (h : hits m s l = true) :
    pos s (refl m s l) = 2 * m - pos s l := by
  induction l generalizing s with
  | nil =>
    simp only [hits, decide_eq_true_eq] at h
    simp [refl, pos_nil, h]; ring
  | cons b l ih =>
    by_cases hs : s = m
    · simp only [refl, hs, if_true]
      rw [pos_map_not]
    · simp only [hits, hs, decide_False, Bool.false_or] at h
      simp only [refl, hs, if_false]
      rw [pos_cons, pos_cons, ih _ h]

/-- **Discrete intermediate value theorem**: a `±1` walk from `s ≤ m` ending at or above `m`
visits `m`. -/
theorem hits_of_le (s : ℤ) (l : List Bool) (hs : s ≤ m) (he : m ≤ pos s l) :
    hits m s l = true := by
  induction l generalizing s with
  | nil => simp [hits, pos_nil] at he ⊢; omega
  | cons b l ih =>
    by_cases hsm : s = m
    · simp [hits, hsm]
    · have hlt : s < m := lt_of_le_of_ne hs hsm
      rw [pos_cons] at he
      have h1 : s + step b ≤ m := by cases b <;> simp [step] <;> omega
      simp [hits, ih _ h1 he]

/-- Visiting `m` means reaching it at some time `k ≤ n`. -/
theorem hits_iff (s : ℤ) (l : List Bool) :
    hits m s l = true ↔ ∃ k ≤ l.length, pos s (l.take k) = m := by
  induction l generalizing s with
  | nil => simp [hits, pos_nil]
  | cons b l ih =>
    simp only [hits, Bool.or_eq_true, decide_eq_true_eq, ih, List.length_cons]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨0, Nat.zero_le _, by simp [pos_nil, h]⟩
      · exact ⟨k + 1, by omega, by rw [List.take_succ_cons, pos_cons]; exact h⟩
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => left; simpa [pos_nil] using h
      | succ k =>
        right
        exact ⟨k, by omega, by rw [List.take_succ_cons, pos_cons] at h; exact h⟩

/-! ### Counting walks -/

/-- All walks of `n` steps. -/
def paths (n : ℕ) : Finset (List Bool) := Finset.univ.image fun v : Fin n → Bool => List.ofFn v

theorem mem_paths {n : ℕ} {l : List Bool} : l ∈ paths n ↔ l.length = n := by
  constructor
  · intro h
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn v
  · rintro rfl
    exact Finset.mem_image.2 ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩

theorem card_paths (n : ℕ) : (paths n).card = 2 ^ n := by
  rw [paths, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

variable {m}

/-- **Reflection principle**: `#{visit m, S_n < m} = #{S_n > m}` for `m ≥ 0`. -/
theorem reflection (n : ℕ) (hm : 0 ≤ m) :
    ((paths n).filter fun l => hits m 0 l = true ∧ pos 0 l < m).card =
      ((paths n).filter fun l => m < pos 0 l).card := by
  refine Finset.card_nbij' (refl m 0) (refl m 0) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, mem_paths] at hl ⊢
    refine ⟨by rw [refl_length, hl.1], ?_⟩
    rw [refl_pos m 0 l hl.2.1]
    linarith [hl.2.2]
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, mem_paths] at hl ⊢
    have hh := hits_of_le m 0 l hm hl.2.le
    refine ⟨by rw [refl_length, hl.1], by rw [refl_hits, hh], ?_⟩
    rw [refl_pos m 0 l hh]
    linarith [hl.2]
  · intro l _; exact refl_refl m 0 l
  · intro l _; exact refl_refl m 0 l

/-- **First passage**: `#{visit m} = #{S_n ≥ m} + #{S_n > m}`. -/
theorem first_passage (n : ℕ) (hm : 0 ≤ m) :
    ((paths n).filter fun l => hits m 0 l = true).card =
      ((paths n).filter fun l => m ≤ pos 0 l).card +
        ((paths n).filter fun l => m < pos 0 l).card := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (paths n).filter fun l => hits m 0 l = true) (fun l => pos 0 l < m)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e : ((paths n).filter fun l => hits m 0 l = true ∧ ¬pos 0 l < m) =
      (paths n).filter fun l => m ≤ pos 0 l :=
    Finset.filter_congr fun l _ =>
      ⟨fun h => not_lt.1 h.2, fun h => ⟨hits_of_le m 0 l hm h, not_lt.2 h⟩⟩
  rw [e, reflection n hm] at h
  omega

/-- **The excursion-set factor of two**:
`#{ever reach m} = 2·#{S_n > m} + #{S_n = m}`. -/
theorem twice_naive (n : ℕ) (hm : 0 ≤ m) :
    ((paths n).filter fun l => hits m 0 l = true).card =
      2 * ((paths n).filter fun l => m < pos 0 l).card +
        ((paths n).filter fun l => pos 0 l = m).card := by
  rw [first_passage n hm]
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (paths n).filter fun l => m ≤ pos 0 l) (fun l => m < pos 0 l)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have e1 : ((paths n).filter fun l => m ≤ pos 0 l ∧ m < pos 0 l) =
      (paths n).filter fun l => m < pos 0 l :=
    Finset.filter_congr fun l _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have e2 : ((paths n).filter fun l => m ≤ pos 0 l ∧ ¬m < pos 0 l) =
      (paths n).filter fun l => pos 0 l = m :=
    Finset.filter_congr fun l _ => ⟨fun h => le_antisymm (not_lt.1 h.2) h.1, fun h => ⟨h.ge, by omega⟩⟩
  rw [e1, e2] at h
  omega

end FormalPhys.ExcursionReflection
