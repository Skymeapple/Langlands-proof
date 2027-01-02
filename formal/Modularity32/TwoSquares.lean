import Modularity32.Defs
import Mathlib

/-!
# Arithmetic of the theta coefficient

For a prime `p = 4M + 1`, the number `A n M` (the coefficient of `q^M` in a product of two theta
series) satisfies `A² + B² = 4p` for some `B`, and `A ≡ 3 − p (mod 8)`.  These two properties
determine it.
-/

namespace Modularity32

/-! ## Triangular numbers -/

theorem two_mul_tri (m : ℕ) : 2 * tri m = m * (m + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

theorem tri_spec (m : ℕ) : 8 * tri m + 1 = (2 * m + 1) ^ 2 := by
  rw [show 8 * tri m = 4 * (2 * tri m) by ring, two_mul_tri]
  ring

theorem le_tri (m : ℕ) : m ≤ tri m := by
  have h := two_mul_tri m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · nlinarith

/-! ## Uniqueness of a representation as a sum of two squares -/

/-- If a prime is a sum of two squares in two ways, the squares agree up to order. -/
theorem sq_eq_of_sq_add_sq {p : ℕ} (hp : p.Prime) {x y z w : ℤ}
    (h1 : x ^ 2 + y ^ 2 = p) (h2 : z ^ 2 + w ^ 2 = p) : x ^ 2 = z ^ 2 ∨ x ^ 2 = w ^ 2 := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hp'.ne_zero
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hdvd : (p : ℤ) ∣ (x * w - y * z) * (x * w + y * z) :=
    ⟨x ^ 2 - z ^ 2, by linear_combination x ^ 2 * h2 - z ^ 2 * h1⟩
  have hb1 : (x * z + y * w) ^ 2 + (x * w - y * z) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (z ^ 2 + w ^ 2) * h1 + (p : ℤ) * h2
  have hb2 : (x * z - y * w) ^ 2 + (x * w + y * z) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination (z ^ 2 + w ^ 2) * h1 + (p : ℤ) * h2
  -- a multiple of `p` whose square is at most `p²` is `0` or has square `p²`
  have key : ∀ e f : ℤ, (p : ℤ) ∣ e → f ^ 2 + e ^ 2 = (p : ℤ) ^ 2 → e = 0 ∨ f = 0 := by
    intro e f ⟨k, hk⟩ hfe
    subst hk
    have hk2 : k ^ 2 ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have : (p : ℤ) ^ 2 * 2 ≤ (p : ℤ) ^ 2 * k ^ 2 :=
        mul_le_mul_of_nonneg_left (by omega) (sq_nonneg _)
      nlinarith [sq_nonneg f, pow_pos hppos 2]
    have hk1 : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
    obtain ⟨hl, hu⟩ := hk1
    interval_cases k
    · right
      have : f ^ 2 = 0 := by linear_combination hfe
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · left; simp
    · right
      have : f ^ 2 = 0 := by linear_combination hfe
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have fin1 : (p : ℤ) * (x ^ 2 - z ^ 2) = 0 → x ^ 2 = z ^ 2 := fun h => by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp0
    · linarith
  have fin2 : (p : ℤ) * (x ^ 2 - w ^ 2) = 0 → x ^ 2 = w ^ 2 := fun h => by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp0
    · linarith
  rcases hp'.dvd_or_dvd hdvd with hd | hd
  · rcases key _ _ hd hb1 with he | hf
    · left; apply fin1
      linear_combination (x * w + y * z) * he - x ^ 2 * h2 + z ^ 2 * h1
    · right; apply fin2
      linear_combination (x * z - y * w) * hf - x ^ 2 * h2 + w ^ 2 * h1
  · rcases key _ _ hd hb2 with he | hf
    · left; apply fin1
      linear_combination (x * w - y * z) * he - x ^ 2 * h2 + z ^ 2 * h1
    · right; apply fin2
      linear_combination (x * z + y * w) * hf - x ^ 2 * h2 + w ^ 2 * h1

/-- `t² + D² = 4p` together with `t ≡ 3 − p (mod 8)` determines `t`. -/
theorem eq_of_sq_add_sq {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) {t D a B : ℤ}
    (h1 : t ^ 2 + D ^ 2 = 4 * p) (h2 : a ^ 2 + B ^ 2 = 4 * p)
    (h3 : (8 : ℤ) ∣ t - (3 - (p : ℤ))) (h4 : (8 : ℤ) ∣ a - (3 - (p : ℤ))) : t = a := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (p : ℤ) = 4 * M + 1 := ⟨(p / 4 : ℕ), by omega⟩
  obtain ⟨k, hk⟩ := h3
  obtain ⟨k', hk'⟩ := h4
  -- `t = 2c`, `a = 2c'` with `c`, `c'` odd
  obtain ⟨c, hc⟩ : ∃ c : ℤ, t = 2 * c := ⟨1 - 2 * M + 4 * k, by omega⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℤ, a = 2 * c := ⟨1 - 2 * M + 4 * k', by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : ℤ, c = 2 * i + 1 := ⟨-M + 2 * k, by omega⟩
  obtain ⟨i', hi'⟩ : ∃ i : ℤ, c' = 2 * i + 1 := ⟨-M + 2 * k', by omega⟩
  have evD : Even D := by
    have : Even (D ^ 2) := ⟨2 * p - 2 * c ^ 2, by rw [hc] at h1; linear_combination h1⟩
    exact (Int.even_pow' two_ne_zero).mp this
  have evB : Even B := by
    have : Even (B ^ 2) := ⟨2 * p - 2 * c' ^ 2, by rw [hc'] at h2; linear_combination h2⟩
    exact (Int.even_pow' two_ne_zero).mp this
  obtain ⟨d, hd⟩ := evD
  obtain ⟨b, hb⟩ := evB
  have e1 : c ^ 2 + d ^ 2 = p := by
    have : 4 * (c ^ 2 + d ^ 2) = 4 * (p : ℤ) := by rw [hc, hd] at h1; linear_combination h1
    linarith
  have e2 : c' ^ 2 + b ^ 2 = p := by
    have : 4 * (c' ^ 2 + b ^ 2) = 4 * (p : ℤ) := by rw [hc', hb] at h2; linear_combination h2
    linarith
  -- `b` is even, because `c'` and `p` are odd
  have evb : Even b := by
    rcases Int.even_or_odd b with h | ⟨j, hj⟩
    · exact h
    · exfalso
      have : 4 * (i' ^ 2 + i' + j ^ 2 + j - M) = -1 := by
        rw [hi', hj] at e2; linear_combination e2 + hM
      generalize i' ^ 2 + i' + j ^ 2 + j - M = q at this
      omega
  obtain ⟨j, hj⟩ := evb
  rcases sq_eq_of_sq_add_sq hp e1 e2 with h | h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · rw [hc, hc', h]
    · exfalso; omega
  · exfalso
    have : 4 * (i ^ 2 + i - j ^ 2) = -1 := by
      rw [hi, hj] at h; linear_combination h
    generalize i ^ 2 + i - j ^ 2 = q at this
    omega

/-! ## The solutions of `(2x+1)² + (2y+1)² = 2p` -/

/-- A prime `p ≡ 1 (mod 4)` gives two different odd numbers whose squares add to `2p`. -/
theorem exists_sol {p M : ℕ} (hp : p.Prime) (hM : p = 4 * M + 1) :
    ∃ k k' : ℕ, k ≠ k' ∧ (2 * k + 1) ^ 2 + (2 * k' + 1) ^ 2 = 2 * p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  -- neither is zero
  have nz : ∀ a b : ℕ, a ^ 2 + b ^ 2 = p → b ≠ 0 := by
    intro a b h hb
    subst hb
    have hdv : a ∣ p := ⟨a, by rw [← h]; ring⟩
    rcases (Nat.dvd_prime hp).mp hdv with h1 | h1
    · subst h1; simp at h; exact hp.ne_one h.symm
    · subst h1
      have := hp.two_le
      nlinarith
  -- `a + b` is odd
  have hodd : ¬ Even (a + b) := by
    intro he
    have : Even (a ^ 2 + b ^ 2) := by
      rw [Nat.even_add] at he ⊢
      rw [Nat.even_pow' two_ne_zero, Nat.even_pow' two_ne_zero]
      exact he
    rw [hab, hM] at this
    exact (Nat.not_even_iff_odd.mpr ⟨2 * M, by ring⟩) this
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  have hb0 := nz a b hab
  have ha0 := nz b a (by rw [← hab]; ring)
  rcases Nat.lt_or_ge b a with hlt | hge
  · obtain ⟨k', hk'⟩ : ∃ k' : ℕ, a = b + (2 * k' + 1) := ⟨k - b, by omega⟩
    refine ⟨k, k', by omega, ?_⟩
    rw [← hk, ← hab, hk']
    ring
  · obtain ⟨k', hk'⟩ : ∃ k' : ℕ, b = a + (2 * k' + 1) := ⟨k - a, by omega⟩
    refine ⟨k, k', by omega, ?_⟩
    rw [← hk, ← hab, hk']
    ring

/-- Any two solutions agree up to order. -/
theorem sol_unique {p : ℕ} (hp : p.Prime) {x y k k' : ℕ}
    (h1 : (2 * x + 1) ^ 2 + (2 * y + 1) ^ 2 = 2 * p)
    (h2 : (2 * k + 1) ^ 2 + (2 * k' + 1) ^ 2 = 2 * p) :
    (x = k ∧ y = k') ∨ (x = k' ∧ y = k) := by
  have h1' : (2 * (x : ℤ) + 1) ^ 2 + (2 * (y : ℤ) + 1) ^ 2 = 2 * (p : ℤ) := by exact_mod_cast h1
  have h2' : (2 * (k : ℤ) + 1) ^ 2 + (2 * (k' : ℤ) + 1) ^ 2 = 2 * (p : ℤ) := by exact_mod_cast h2
  have e1 : ((x : ℤ) + y + 1) ^ 2 + ((x : ℤ) - y) ^ 2 = p := by
    have : 2 * (((x : ℤ) + y + 1) ^ 2 + ((x : ℤ) - y) ^ 2) = 2 * (p : ℤ) := by
      linear_combination h1'
    linarith
  have e2 : ((k : ℤ) + k' + 1) ^ 2 + ((k : ℤ) - k') ^ 2 = p := by
    have : 2 * (((k : ℤ) + k' + 1) ^ 2 + ((k : ℤ) - k') ^ 2) = 2 * (p : ℤ) := by
      linear_combination h2'
    linarith
  rcases sq_eq_of_sq_add_sq hp e1 e2 with h | h
  · have h' : ((x : ℤ) - y) ^ 2 = ((k : ℤ) - k') ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with ha | ha <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with hb | hb <;> omega
  · have h' : ((x : ℤ) - y) ^ 2 = ((k : ℤ) + k' + 1) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with ha | ha <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with hb | hb <;> omega

/-! ## The value of `A` -/

/-- The signed odd number `(−1)^m (2m+1)`; it is always `≡ 1 (mod 4)`. -/
theorem signed_odd_mod_four (m : ℕ) : ∃ j : ℤ, (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) = 4 * j + 1 := by
  rcases Nat.even_or_odd m with h | h
  · obtain ⟨j, hj⟩ := h
    refine ⟨j, ?_⟩
    rw [Even.neg_one_pow ⟨j, hj⟩, hj]
    push_cast; ring
  · obtain ⟨j, hj⟩ := h
    refine ⟨-j - 1, ?_⟩
    rw [Odd.neg_one_pow ⟨j, hj⟩, hj]
    push_cast; ring

theorem signed_odd_sq (m : ℕ) :
    ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) ^ 2 = (2 * (m : ℤ) + 1) ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  simp

/-- `A` is the sum of the two signed odd numbers coming from the two solutions. -/
theorem A_eq {p M n : ℕ} (hp : p.Prime) (hM : p = 4 * M + 1) (hn : M ≤ n) :
    ∃ k k' : ℕ, (2 * k + 1) ^ 2 + (2 * k' + 1) ^ 2 = 2 * p ∧
      A n M = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) + (-1 : ℤ) ^ k' * (2 * (k' : ℤ) + 1) := by
  obtain ⟨k, k', hne, hsol⟩ := exists_sol hp hM
  refine ⟨k, k', hsol, ?_⟩
  have hset : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun x => tri x.1 + tri x.2 = M) = {(k, k'), (k', k)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hxy⟩
      have hx := tri_spec x
      have hy := tri_spec y
      exact sol_unique hp (by rw [← hx, ← hy]; omega) hsol
    · have hk := tri_spec k
      have hk' := tri_spec k'
      have hl := le_tri k
      have hl' := le_tri k'
      rw [← hk, ← hk'] at hsol
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  unfold A
  rw [hset, Finset.sum_pair (by
    intro h
    rw [Prod.mk.injEq] at h
    exact hne h.1)]

theorem A_sq_add_sq {p M n : ℕ} (hp : p.Prime) (hM : p = 4 * M + 1) (hn : M ≤ n) :
    ∃ B : ℤ, A n M ^ 2 + B ^ 2 = 4 * p := by
  obtain ⟨k, k', hsol, hA⟩ := A_eq hp hM hn
  have hsol' : (2 * (k : ℤ) + 1) ^ 2 + (2 * (k' : ℤ) + 1) ^ 2 = 2 * (p : ℤ) := by
    exact_mod_cast hsol
  refine ⟨(-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) - (-1 : ℤ) ^ k' * (2 * (k' : ℤ) + 1), ?_⟩
  rw [hA]
  have s1 := signed_odd_sq k
  have s2 := signed_odd_sq k'
  linear_combination 2 * s1 + 2 * s2 + 2 * hsol'

theorem A_mod_eight {p M n : ℕ} (hp : p.Prime) (hM : p = 4 * M + 1) (hn : M ≤ n) :
    (8 : ℤ) ∣ A n M - (3 - (p : ℤ)) := by
  obtain ⟨k, k', hsol, hA⟩ := A_eq hp hM hn
  have hsol' : (2 * (k : ℤ) + 1) ^ 2 + (2 * (k' : ℤ) + 1) ^ 2 = 2 * (p : ℤ) := by
    exact_mod_cast hsol
  have s1 := signed_odd_sq k
  have s2 := signed_odd_sq k'
  obtain ⟨j, hj⟩ := signed_odd_mod_four k
  obtain ⟨j', hj'⟩ := signed_odd_mod_four k'
  rw [hj] at s1
  rw [hj'] at s2
  rw [hA, hj, hj']
  have hp2 : 2 * (p : ℤ) = (4 * j + 1) ^ 2 + (4 * j' + 1) ^ 2 := by
    linear_combination -s1 - s2 - hsol'
  have hpv : (p : ℤ) = 8 * j ^ 2 + 4 * j + 8 * j' ^ 2 + 4 * j' + 1 := by
    have : 2 * (p : ℤ) = 2 * (8 * j ^ 2 + 4 * j + 8 * j' ^ 2 + 4 * j' + 1) := by
      linear_combination hp2
    linarith
  exact ⟨j ^ 2 + j + j' ^ 2 + j', by rw [hpv]; ring⟩

end Modularity32
