import Mathlib

/-!
# Floating-point arithmetic: rounding error and Sterbenz's lemma

The numerical schemes of `FormalPhys` run in floating point. This module models a
binary format with a `p`-bit significand and unbounded exponent range (no overflow or
underflow), i.e. the numbers `m · 2^k` with `|m| < 2^p`.

* `rnd_error`: round-to-nearest has absolute error at most half an ulp;
* `rnd_relative`, `standard_model`: the relative error is at most `u = 2^(-p)`, i.e.
  `fl(x) = x(1+δ)` with `|δ| ≤ u` — the "standard model" of numerical analysis;
* `rnd_repr`: the rounded value is itself representable;
* `sterbenz`: if `y/2 ≤ x ≤ 2y` for representable `x, y`, then `x - y` is representable,
  so floating-point subtraction of nearby numbers is exact.
-/

namespace FormalPhys.FloatRound

open Real

/-- `x` is representable with a `p`-bit significand. -/
def Repr (p : ℕ) (x : ℝ) : Prop := ∃ m k : ℤ, |m| < 2 ^ p ∧ x = m * (2 : ℝ) ^ k

lemma zpow_split (k1 k : ℤ) (h : k ≤ k1) :
    (2 : ℝ) ^ k1 = (2 : ℝ) ^ ((k1 - k).toNat) * (2 : ℝ) ^ k := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
  ring_nf

lemma repr_of_le (p : ℕ) (z : ℝ) (m M k : ℤ) (hm : |m| < 2 ^ p)
    (hz : z = M * (2 : ℝ) ^ k) (hle : |z| ≤ |(m : ℝ)| * (2 : ℝ) ^ k) : Repr p z := by
  refine ⟨M, k, ?_, hz⟩
  have hpos : (0 : ℝ) < 2 ^ k := zpow_pos_of_pos two_pos k
  rw [hz, abs_mul, abs_of_pos hpos] at hle
  have h1 : |(M : ℝ)| ≤ |(m : ℝ)| := le_of_mul_le_mul_right hle hpos
  have h2 : |M| ≤ |m| := by exact_mod_cast h1
  exact lt_of_le_of_lt h2 hm

/-- **Sterbenz's lemma**: subtraction of representable numbers within a factor of two
of each other is exact. -/
theorem sterbenz (p : ℕ) (x y : ℝ) (hx : Repr p x) (hy : Repr p y)
    (h1 : y / 2 ≤ x) (h2 : x ≤ 2 * y) : Repr p (x - y) := by
  obtain ⟨m1, k1, hm1, rfl⟩ := hx
  obtain ⟨m2, k2, hm2, rfl⟩ := hy
  have hp1 : (0 : ℝ) < 2 ^ k1 := zpow_pos_of_pos two_pos k1
  have hp2 : (0 : ℝ) < 2 ^ k2 := zpow_pos_of_pos two_pos k2
  set k := min k1 k2
  set M : ℤ := m1 * 2 ^ ((k1 - k).toNat) - m2 * 2 ^ ((k2 - k).toNat)
  have hz : (m1 : ℝ) * 2 ^ k1 - m2 * 2 ^ k2 = M * (2 : ℝ) ^ k := by
    rw [zpow_split k1 k (min_le_left _ _), zpow_split k2 k (min_le_right _ _)]
    simp only [M]; push_cast; ring
  -- `y ≥ 0`, and `|x - y| ≤ x`, `|x - y| ≤ y`
  have hy0 : 0 ≤ (m2 : ℝ) * 2 ^ k2 := by linarith
  have hx0 : 0 ≤ (m1 : ℝ) * 2 ^ k1 := by linarith
  have hb1 : |(m1 : ℝ) * 2 ^ k1 - m2 * 2 ^ k2| ≤ |(m1 : ℝ)| * 2 ^ k1 := by
    have e : |((m1 : ℤ) : ℝ)| * (2 : ℝ) ^ k1 = m1 * 2 ^ k1 := by
      rw [← abs_of_pos hp1, ← abs_mul, abs_of_nonneg hx0, abs_of_pos hp1]
    rw [e, abs_le]; constructor <;> linarith
  have hb2 : |(m1 : ℝ) * 2 ^ k1 - m2 * 2 ^ k2| ≤ |(m2 : ℝ)| * 2 ^ k2 := by
    have e : |((m2 : ℤ) : ℝ)| * (2 : ℝ) ^ k2 = m2 * 2 ^ k2 := by
      rw [← abs_of_pos hp2, ← abs_mul, abs_of_nonneg hy0, abs_of_pos hp2]
    rw [e, abs_le]; constructor <;> linarith
  rcases le_total k1 k2 with h | h
  · have hk : k = k1 := min_eq_left h
    rw [hk] at hz
    exact repr_of_le p _ m1 M k1 hm1 hz hb1
  · have hk : k = k2 := min_eq_right h
    rw [hk] at hz
    exact repr_of_le p _ m2 M k2 hm2 hz hb2

/-- The exponent of `x > 0`: `2^e ≤ x < 2^(e+1)`. -/
noncomputable def expo (x : ℝ) : ℤ := Int.log 2 x

/-- The unit in the last place for a `p`-bit significand. -/
noncomputable def ulp (p : ℕ) (x : ℝ) : ℝ := (2 : ℝ) ^ (expo x - p + 1)

/-- Round to nearest. -/
noncomputable def rnd (p : ℕ) (x : ℝ) : ℝ := round (x / ulp p x) * ulp p x

lemma ulp_pos (p : ℕ) (x : ℝ) : 0 < ulp p x := zpow_pos_of_pos two_pos _

lemma expo_le (x : ℝ) (hx : 0 < x) : (2 : ℝ) ^ expo x ≤ x :=
  Int.zpow_log_le_self (by norm_num) hx

lemma lt_expo (x : ℝ) (hx : 0 < x) : x < (2 : ℝ) ^ (expo x + 1) :=
  Int.lt_zpow_succ_log_self (by norm_num) x

/-- Round-to-nearest errs by at most half an ulp. -/
theorem rnd_error (p : ℕ) (x : ℝ) : |rnd p x - x| ≤ ulp p x / 2 := by
  have hu := ulp_pos p x
  have h : rnd p x - x = (round (x / ulp p x) - x / ulp p x) * ulp p x := by
    unfold rnd; field_simp
  rw [h, abs_mul, abs_of_pos hu]
  have := abs_sub_round (x / ulp p x)
  rw [abs_sub_comm] at this
  nlinarith

/-- Unit roundoff: the relative error of rounding is at most `2^(-p)`. -/
theorem rnd_relative (p : ℕ) (x : ℝ) (hx : 0 < x) :
    |rnd p x - x| ≤ (2 : ℝ) ^ (-(p : ℤ)) * x := by
  refine (rnd_error p x).trans ?_
  have : ulp p x / 2 = (2 : ℝ) ^ (-(p : ℤ)) * 2 ^ expo x := by
    unfold ulp
    rw [show expo x - (p : ℤ) + 1 = (-(p : ℤ) + expo x) + 1 by ring,
      zpow_add_one₀ two_ne_zero, zpow_add₀ two_ne_zero]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (expo_le x hx) (zpow_nonneg (by norm_num) _)

/-- **The standard model**: `fl(x) = x (1 + δ)` with `|δ| ≤ u = 2^(-p)`. -/
theorem standard_model (p : ℕ) (x : ℝ) (hx : 0 < x) :
    ∃ δ : ℝ, |δ| ≤ (2 : ℝ) ^ (-(p : ℤ)) ∧ rnd p x = x * (1 + δ) := by
  refine ⟨(rnd p x - x) / x, ?_, by field_simp⟩
  rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]
  exact rnd_relative p x hx

/-- The rounded value is representable with a `p`-bit significand. -/
theorem rnd_repr (p : ℕ) (hp : 1 ≤ p) (x : ℝ) (hx : 0 < x) : Repr p (rnd p x) := by
  have hu := ulp_pos p x
  -- `2^(p-1) ≤ x / ulp < 2^p`
  have hulp : ulp p x * 2 ^ (p : ℤ) = 2 ^ (expo x + 1) := by
    unfold ulp; rw [← zpow_add₀ two_ne_zero]; ring_nf
  have hlo : (2 : ℝ) ^ ((p : ℤ) - 1) ≤ x / ulp p x := by
    rw [le_div_iff₀ hu]
    have : (2 : ℝ) ^ ((p : ℤ) - 1) * ulp p x = 2 ^ expo x := by
      unfold ulp; rw [← zpow_add₀ two_ne_zero]; ring_nf
    rw [this]; exact expo_le x hx
  have hhi : x / ulp p x < (2 : ℝ) ^ (p : ℤ) := by
    rw [div_lt_iff hu, mul_comm, hulp]; exact lt_expo x hx
  set z := x / ulp p x
  set m := round z
  have hz0 : 0 ≤ z := le_trans (zpow_nonneg (by norm_num) _) hlo
  have hm0 : 0 ≤ m := by
    have := abs_sub_round z
    have : (0 : ℝ) ≤ m := by
      have h12 : (1 : ℝ) / 2 ≤ z := by
        refine le_trans ?_ hlo
        calc (1 : ℝ) / 2 ≤ 1 := by norm_num
          _ = 2 ^ (0 : ℤ) := by norm_num
          _ ≤ 2 ^ ((p : ℤ) - 1) := zpow_le_of_le (by norm_num) (by omega)
      rw [abs_le] at this; linarith
    exact_mod_cast this
  have hmle : m ≤ 2 ^ p := by
    have h := abs_sub_round z
    rw [abs_le] at h
    have h2 : (m : ℝ) < 2 ^ p + 1 := by
      have : (2 : ℝ) ^ (p : ℤ) = 2 ^ p := zpow_natCast 2 p
      linarith
    have : m < 2 ^ p + 1 := by exact_mod_cast h2
    omega
  have hval : rnd p x = m * (2 : ℝ) ^ (expo x - p + 1) := rfl
  rcases lt_or_eq_of_le hmle with hlt | heq
  · exact ⟨m, expo x - p + 1, by rwa [abs_of_nonneg hm0], hval⟩
  · refine ⟨2 ^ (p - 1), expo x - p + 2, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      exact pow_lt_pow_right (by norm_num) (by omega)
    · rw [hval, heq]; push_cast
      rw [show expo x - p + 2 = (expo x - p + 1) + 1 by ring, zpow_add₀ two_ne_zero]
      rw [show (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 by
        rw [← pow_succ]; congr 1; omega]
      simp only [zpow_add_one₀ (two_ne_zero (α := ℝ))]; ring

end FormalPhys.FloatRound
