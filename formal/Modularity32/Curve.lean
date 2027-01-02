import Modularity32.Challenge
import Mathlib

/-!
# The curve side: point counts of `y² = x³ − x` over `𝔽_p`

* `pointCount p = p + 1 + S p`, where `S p = Σ_x ρ(x³ − x)` and `ρ` is the quadratic character.
* `S p = 0` for `p ≡ 3 mod 4`.
* For `p ≡ 1 mod 4`: `S p ^ 2 + D ^ 2 = 4 p` for some integer `D` (Jacobsthal's argument), and
  `S p ≡ p − 3 mod 8` (orbit count under `x ↦ −x`, `x ↦ x⁻¹`).
-/

namespace Modularity32

open Finset

/-- The character sum `Σ_x ρ(x³ − x)`. -/
noncomputable def S (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)

section

variable (p : ℕ) [Fact p.Prime]

local notation "ρ" => quadraticChar (ZMod p)

lemma ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

lemma rho_neg_one (h : p % 4 = 1) : ρ (-1) = 1 := by
  rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)]
  exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)

lemma card_sqrts (hp2 : p ≠ 2) (a : ZMod p) :
    ((univ.filter fun y : ZMod p => y ^ 2 = a).card : ℤ) = ρ a + 1 := by
  simpa using quadraticChar_card_sqrts (ringChar_ne_two p hp2) a

lemma sum_ite_ne_zero (G : ℤ) :
    ∑ t : ZMod p, (if t = 0 then 0 else G) = ((p : ℤ) - 1) * G := by
  have : ∀ t : ZMod p, (if t = 0 then 0 else G) = G - if t = 0 then G else 0 := by
    intro t; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  simp [ZMod.card]
  ring

end

theorem pointCount_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (pointCount p : ℤ) = p + 1 + S p := by
  have h := quadraticChar_card_sqrts_comp (ringChar_ne_two p hp2) (fun x : ZMod p => x ^ 3 - x)
  rw [ZMod.card] at h
  unfold pointCount S
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  have e : (univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 - P.1) =
      (univ.filter fun P : ZMod p × ZMod p => match P with | (x, y) => y ^ 2 = x ^ 3 - x) := by
    ext ⟨x, y⟩; simp
  rw [e, h]
  ring

theorem pointCount_two : pointCount 2 = 3 := by
  rw [pointCount, Nat.card_eq_fintype_card]
  decide +kernel

theorem S_eq_zero_of_three_mod_four (p : ℕ) [Fact p.Prime] (h : p % 4 = 3) : S p = 0 := by
  have hsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  exact quadraticChar_sum_comp_eq_zero_of_odd hsq (f := fun x => x ^ 3 - x) (fun x => by ring)

/-! ## Jacobsthal sums -/

section

variable (p : ℕ) [Fact p.Prime]

local notation "ρ" => quadraticChar (ZMod p)

/-- The Jacobsthal sum `φ(n) = Σ_x ρ(x) ρ(x² + n)`. -/
noncomputable def phi (n : ZMod p) : ℤ := ∑ x : ZMod p, ρ x * ρ (x ^ 2 + n)

lemma S_eq_phi : S p = phi p (-1) := by
  unfold S phi
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← map_mul]
  congr 1
  ring

lemma phi_zero (hp2 : p ≠ 2) : phi p 0 = 0 := by
  unfold phi
  rw [← quadraticChar_sum_zero (ringChar_ne_two p hp2)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  · rw [add_zero, quadraticChar_sq_one' hx, mul_one]

lemma phi_mul_sq (n t : ZMod p) (ht : t ≠ 0) : phi p (n * t ^ 2) = ρ t * phi p n := by
  unfold phi
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change ρ (t * y) * ρ ((t * y) ^ 2 + n * t ^ 2) = _
  have e : (t * y) ^ 2 + n * t ^ 2 = t ^ 2 * (y ^ 2 + n) := by ring
  rw [e, map_mul, map_mul, quadraticChar_sq_one' ht]
  ring

/-- `Σ_m ρ(m) ρ(m + c)` is `p − 1` for `c = 0` and `−1` otherwise. -/
lemma sum_rho_mul_shift (hp2 : p ≠ 2) (c : ZMod p) :
    ∑ m : ZMod p, ρ m * ρ (m + c) = if c = 0 then (p : ℤ) - 1 else -1 := by
  by_cases hc : c = 0
  · rw [if_pos hc, hc]
    have : ∀ m : ZMod p, ρ m * ρ (m + 0) = if m = 0 then 0 else 1 := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · rw [if_neg hm, add_zero, ← sq, quadraticChar_sq_one hm]
    simp_rw [this]
    rw [sum_ite_ne_zero, mul_one]
  · rw [if_neg hc]
    have h1 : ∀ m : ZMod p, ρ m * ρ (m + c) = if m = 0 then 0 else ρ (1 + c * m⁻¹) := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · rw [if_neg hm, ← map_mul]
        have e : m * (m + c) = m ^ 2 * (1 + c * m⁻¹) := by field_simp
        rw [e, map_mul, quadraticChar_sq_one' hm, one_mul]
    simp_rw [h1]
    have h2 : ∑ m : ZMod p, (if m = 0 then 0 else ρ (1 + c * m⁻¹)) =
        ∑ m : ZMod p, (if m = 0 then 0 else ρ (1 + c * m)) := by
      rw [← Equiv.sum_comp (Equiv.inv (ZMod p))
        (fun m : ZMod p => if m = 0 then 0 else ρ (1 + c * m))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Equiv.inv]
    rw [h2]
    have h3 : ∀ m : ZMod p, (if m = 0 then 0 else ρ (1 + c * m)) =
        ρ (1 + c * m) - if m = 0 then 1 else 0 := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm]
    simp_rw [h3]
    rw [Finset.sum_sub_distrib]
    have h4 : ∑ m : ZMod p, ρ (1 + c * m) = 0 := by
      rw [← quadraticChar_sum_zero (ringChar_ne_two p hp2)]
      exact Equiv.sum_comp ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft 1)) (fun u => ρ u)
    rw [h4]
    simp

lemma sum_rho_shift (hp2 : p ≠ 2) (a b : ZMod p) :
    ∑ n : ZMod p, ρ (a + n) * ρ (b + n) = if a = b then (p : ℤ) - 1 else -1 := by
  have h := sum_rho_mul_shift p hp2 (b - a)
  rw [← Equiv.sum_comp (Equiv.addLeft a)] at h
  have e : ∀ n : ZMod p, ρ ((Equiv.addLeft a) n) * ρ ((Equiv.addLeft a) n + (b - a)) =
      ρ (a + n) * ρ (b + n) := by
    intro n
    change ρ (a + n) * ρ (a + n + (b - a)) = _
    congr 2
    ring
  simp_rw [e] at h
  rw [h]
  by_cases hab : a = b
  · simp [hab]
  · rw [if_neg hab, if_neg (sub_ne_zero.mpr (Ne.symm hab))]

lemma inner_sum (h : p % 4 = 1) (x : ZMod p) :
    ∑ y : ZMod p, ρ x * ρ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) =
      if x = 0 then 0 else 2 * (p : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have key : ∀ y : ZMod p, ρ x * ρ y * (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) =
      (if y ^ 2 = x ^ 2 then (if x = 0 then 0 else (p : ℤ)) else 0) - ρ x * ρ y := by
    intro y
    by_cases hxy : x ^ 2 = y ^ 2
    · rw [if_pos hxy, if_pos hxy.symm]
      by_cases hx : x = 0
      · simp [hx]
      · have h1 : ρ x * ρ y = 1 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h1 | h1
          · rw [← h1, ← sq, quadraticChar_sq_one hx]
          · have hy : y ≠ 0 := by
              rintro rfl
              exact hx (by simpa using h1)
            rw [h1, ← neg_one_mul, map_mul, rho_neg_one p h, one_mul, ← sq,
              quadraticChar_sq_one hy]
        rw [if_neg hx]
        linear_combination (p : ℤ) * h1
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      ring
  simp_rw [key]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, quadraticChar_sum_zero (ringChar_ne_two p hp2),
    mul_zero, sub_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, card_sqrts p hp2]
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx, if_neg hx, quadraticChar_sq_one' hx]
    ring

lemma sum_phi_sq (h : p % 4 = 1) : ∑ n : ZMod p, phi p n ^ 2 = 2 * (p : ℤ) * ((p : ℤ) - 1) := by
  have hp2 : p ≠ 2 := by omega
  have e1 : ∀ n : ZMod p, phi p n ^ 2 =
      ∑ x : ZMod p, ∑ y : ZMod p, ρ x * ρ y * (ρ (x ^ 2 + n) * ρ (y ^ 2 + n)) := by
    intro n
    unfold phi
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ x : ZMod p,
      ∑ n : ZMod p, ∑ y : ZMod p, ρ x * ρ y * (ρ (x ^ 2 + n) * ρ (y ^ 2 + n)) =
        if x = 0 then 0 else 2 * (p : ℤ) := by
    intro x
    rw [Finset.sum_comm, ← inner_sum p h x]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, sum_rho_shift p hp2]
  simp_rw [e2]
  rw [sum_ite_ne_zero]
  ring

/-- `Σ_t h(t²) = Σ_n h(n) (1 + ρ(n))`. -/
lemma sum_sq_comp (hp2 : p ≠ 2) (g : ZMod p → ℤ) :
    ∑ t : ZMod p, g (t ^ 2) = ∑ n : ZMod p, g n * (1 + ρ n) := by
  calc ∑ t : ZMod p, g (t ^ 2)
      = ∑ t : ZMod p, ∑ n : ZMod p, if t ^ 2 = n then g n else 0 := by simp
    _ = ∑ n : ZMod p, ∑ t : ZMod p, if t ^ 2 = n then g n else 0 := Finset.sum_comm
    _ = ∑ n : ZMod p, g n * (1 + ρ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_sqrts p hp2]
        ring

lemma class_sum (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    ((p : ℤ) - 1) * phi p c ^ 2 = ∑ m : ZMod p, phi p m ^ 2 * (1 + ρ c * ρ m) := by
  have hcc : ρ c * ρ c = 1 := by rw [← sq, quadraticChar_sq_one hc]
  have e1 : ∀ t : ZMod p, phi p (c * t ^ 2) ^ 2 = if t = 0 then 0 else phi p c ^ 2 := by
    intro t
    by_cases ht : t = 0
    · simp [ht, phi_zero p hp2]
    · rw [if_neg ht, phi_mul_sq p c t ht, mul_pow, quadraticChar_sq_one ht, one_mul]
  rw [← sum_ite_ne_zero p (phi p c ^ 2), ← Finset.sum_congr rfl fun t _ => e1 t,
    sum_sq_comp p hp2 (fun n => phi p (c * n) ^ 2),
    ← Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun m => phi p m ^ 2 * (1 + ρ c * ρ m))]
  refine Finset.sum_congr rfl fun n _ => ?_
  change _ = phi p (c * n) ^ 2 * (1 + ρ c * ρ (c * n))
  rw [map_mul, ← mul_assoc, hcc, one_mul]

end

theorem S_sq_add_sq (p : ℕ) [Fact p.Prime] (h : p % 4 = 1) :
    ∃ D : ℤ, S p ^ 2 + D ^ 2 = 4 * p := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨s, hs⟩ := quadraticChar_exists_neg_one (ringChar_ne_two p hp2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  refine ⟨phi p s, ?_⟩
  have h1 := class_sum p hp2 (-1) (neg_ne_zero.mpr one_ne_zero)
  have h2 := class_sum p hp2 s hs0
  rw [rho_neg_one p h] at h1
  rw [hs] at h2
  have hR := sum_phi_sq p h
  have key : ((p : ℤ) - 1) * (phi p (-1) ^ 2 + phi p s ^ 2) = ((p : ℤ) - 1) * (4 * p) := by
    rw [mul_add, h1, h2, ← Finset.sum_add_distrib]
    have e : ∀ m : ZMod p,
        phi p m ^ 2 * (1 + 1 * quadraticChar (ZMod p) m) +
          phi p m ^ 2 * (1 + -1 * quadraticChar (ZMod p) m) = 2 * phi p m ^ 2 := by
      intro m; ring
    simp_rw [e]
    rw [← Finset.mul_sum, hR]
    ring
  have hp1 : ((p : ℤ) - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  rw [S_eq_phi]
  exact mul_left_cancel₀ hp1 key

/-! ## The congruence modulo 8 -/

theorem S_mod_eight (p : ℕ) [Fact p.Prime] (h : p % 4 = 1) :
    (8 : ℤ) ∣ S p - ((p : ℤ) - 3) := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hF := ringChar_ne_two p hp2
  have hneg := rho_neg_one p h
  have : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  set W : Finset (ZMod p) := univ.filter fun x => quadraticChar (ZMod p) (x ^ 3 - x) = -1 with hWdef
  set Z : Finset (ZMod p) := univ.filter fun x => x ^ 3 - x = 0 with hZdef
  have memW : ∀ x : ZMod p, x ∈ W ↔ quadraticChar (ZMod p) (x ^ 3 - x) = -1 := by
    intro x; simp [hWdef]
  have ne0 : ∀ x : ZMod p, x ∈ W → x ≠ 0 := by
    rintro x hx rfl
    rw [memW] at hx
    simp at hx
  -- S in terms of the two counts
  have hS : S p = ((p : ℤ) - Z.card) - 2 * W.card := by
    have key : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) =
        (1 - if x ^ 3 - x = 0 then 1 else 0) -
          2 * (if quadraticChar (ZMod p) (x ^ 3 - x) = -1 then 1 else 0) := by
      intro x
      by_cases hx : x ^ 3 - x = 0
      · simp [hx]
      · rcases quadraticChar_dichotomy hx with h1 | h1 <;> simp [hx, h1]
    unfold S
    rw [Finset.sum_congr rfl fun x _ => key x]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_boole]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rfl
  -- the zeros of x³ − x
  have hZ : Z.card = 3 := by
    have e : Z = {0, 1, -1} := by
      ext x
      have e3 : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
      simp only [hZdef, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [e3]
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
    rw [e, card_insert_of_notMem, card_pair]
    · exact (ZMod.neg_one_ne_one).symm
    · simp
  -- 4 divides the number of x with ρ(x³ − x) = −1
  have hW : 4 ∣ W.card := by
    have negW : ∀ x : ZMod p, x ∈ W → -x ∈ W := by
      intro x hx
      rw [memW] at hx ⊢
      have e : (-x) ^ 3 - -x = -1 * (x ^ 3 - x) := by ring
      rw [e, map_mul, hneg, one_mul, hx]
    have invW : ∀ x : ZMod p, x ∈ W → x⁻¹ ∈ W := by
      intro x hx
      have hx0 := ne0 x hx
      rw [memW] at hx ⊢
      have e : x⁻¹ ^ 3 - x⁻¹ = -1 * (x ^ 3 - x) * (x⁻¹ ^ 2) ^ 2 := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hneg, one_mul, hx,
        quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hx0)), mul_one]
    have hcard : W.card = 2 * (W.image fun x => x ^ 2).card := by
      rw [Finset.card_eq_sum_card_image (fun x : ZMod p => x ^ 2) W]
      rw [Finset.sum_congr rfl (g := fun _ => 2)]
      · simp [mul_comm]
      · intro b hb
        obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
        have e : (W.filter fun a => a ^ 2 = x0 ^ 2) = {x0, -x0} := by
          ext a
          simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, ha⟩
            exact sq_eq_sq_iff_eq_or_eq_neg.mp ha
          · rintro (rfl | rfl)
            · exact ⟨hx0, rfl⟩
            · exact ⟨negW x0 hx0, by ring⟩
        rw [e, card_pair]
        intro hc
        have : 2 * x0 = 0 := by linear_combination hc
        rcases mul_eq_zero.mp this with h' | h'
        · exact h2 h'
        · exact ne0 x0 hx0 h'
    have heven : 2 ∣ (W.image fun x => x ^ 2).card := by
      have hsum : ∑ _u ∈ W.image (fun x : ZMod p => x ^ 2), (1 : ZMod 2) = 0 := by
        refine Finset.sum_involution (fun u _ => u⁻¹) (fun _ _ => by decide) ?_ ?_
          (fun u _ => inv_inv u)
        · intro u hu _ hfix
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          have hx0 := ne0 x hx
          have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
          rw [memW] at hx
          have h4 : x ^ 2 * x ^ 2 = 1 := by
            have := mul_inv_cancel₀ hx2
            rwa [hfix] at this
          have h5 : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by linear_combination h4
          rcases mul_eq_zero.mp h5 with h6 | h6
          · have e : x ^ 3 - x = 0 := by linear_combination x * h6
            rw [e] at hx
            simp at hx
          · have e : x ^ 3 - x = (1 - x) ^ 2 := by linear_combination (x - 1) * h6
            rw [e, map_pow] at hx
            have := sq_nonneg (quadraticChar (ZMod p) (1 - x))
            omega
        · intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_image.mpr ⟨x⁻¹, invW x hx, by rw [inv_pow]⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      exact (ZMod.natCast_eq_zero_iff _ 2).mp hsum
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by rw [hcard, hk]; ring⟩
  obtain ⟨k, hk⟩ := hW
  rw [hS, hZ, hk]
  exact ⟨-k, by push_cast; ring⟩

end Modularity32
