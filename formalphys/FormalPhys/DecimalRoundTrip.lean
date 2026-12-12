import FormalPhys.IEEERound

/-!
# Binary → decimal → binary round trip (Matula's theorem)

Printing a binary floating-point number with enough decimal digits and reading it back
must return the same number. With round-to-nearest on both grids:

* `fl_of_close`: a real within less than half a spacing of a grid point rounds to it;
* `roundtrip`: if the decimal spacing `u_d` is smaller than the binary spacing `u_b`,
  then `fl_b(fl_d(x)) = x` for every binary grid point `x`;
* `spacing`: in floating point, a number `x` in the binade `[2^e, 2^{e+1})` and the
  decade `[10^d, 10^{d+1})` has binary spacing `2^{e−p+1}` (`p` bits) and decimal spacing
  `10^{d−q+1}` (`q` digits); **if `10^{q−1} > 2^p` then `10^{d−q+1} < 2^{e−p+1}`**;
* `binary64_17`, `binary32_9`: `10^16 > 2^53` and `10^8 > 2^24`, so **17 significant
  digits round-trip every binary64 number and 9 every binary32 number**, while
  `binary64_16_insufficient` (`10^15 < 2^53`) shows the criterion fails at 16 digits.
-/

noncomputable section

namespace FormalPhys.DecimalRoundTrip

open FormalPhys.IEEERound

/-- A real strictly within half a spacing of a grid point rounds to that point. -/
theorem fl_of_close {u : ℝ} (hu : 0 < u) {x : ℝ} (n : ℤ) (h : |x - u * n| < u / 2) :
    fl u x = u * n := by
  have h1 : |x / u - n| < 1 / 2 := by
    have : x / u - n = (x - u * n) / u := by field_simp
    rw [this, abs_div, abs_of_pos hu, div_lt_iff hu]; linarith
  have h2 := (rne_nearest (x / u) n).trans_lt h1
  have h3 : |((rne (x / u) : ℤ) : ℝ) - n| < 1 := by
    calc |((rne (x / u) : ℤ) : ℝ) - n| = |(x / u - n) - (x / u - rne (x / u))| := by ring_nf
      _ ≤ |x / u - n| + |x / u - rne (x / u)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have h4 : rne (x / u) = n := by
    have : |rne (x / u) - n| < 1 := by exact_mod_cast h3
    rw [abs_lt] at this
    omega
  unfold fl; rw [h4]

/-- **Round trip** through a finer decimal grid. -/
theorem roundtrip {ub ud : ℝ} (hb : 0 < ub) (hd : 0 < ud) (hfine : ud < ub) (n : ℤ) :
    fl ub (fl ud (ub * n)) = ub * n := by
  apply fl_of_close hb
  have := fl_error hd (ub * n)
  rw [abs_sub_comm]
  linarith

/-- **Spacing comparison** in floating point. -/
theorem spacing {x : ℝ} {d e : ℤ} {p q : ℕ} (hd : (10 : ℝ) ^ d ≤ x) (he : x < 2 ^ (e + 1))
    (hpq : (2 : ℝ) ^ p < 10 ^ ((q : ℤ) - 1)) :
    (10 : ℝ) ^ (d - q + 1) < 2 ^ (e - p + 1) := by
  have h10 : (10 : ℝ) ^ (d - q + 1) = 10 ^ d / 10 ^ ((q : ℤ) - 1) := by
    rw [← zpow_sub₀ (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ^ (e - p + 1) = 2 ^ (e + 1) / 2 ^ p := by
    rw [← zpow_natCast, ← zpow_sub₀ (by norm_num)]; ring_nf
  rw [h10, h2]
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have hq : (0 : ℝ) < 10 ^ ((q : ℤ) - 1) := by positivity
  rw [div_lt_div_iff hq hp]
  have hpos : (0 : ℝ) < 10 ^ d := by positivity
  calc (10 : ℝ) ^ d * 2 ^ p < 10 ^ d * 10 ^ ((q : ℤ) - 1) := mul_lt_mul_of_pos_left hpq hpos
    _ ≤ x * 10 ^ ((q : ℤ) - 1) := mul_le_mul_of_nonneg_right hd hq.le
    _ < 2 ^ (e + 1) * 10 ^ ((q : ℤ) - 1) := mul_lt_mul_of_pos_right he hq

/-- 17 digits suffice for binary64 (`p = 53`). -/
theorem binary64_17 : (2 : ℝ) ^ (53 : ℕ) < 10 ^ ((17 : ℕ) - 1 : ℤ) := by norm_num

/-- 9 digits suffice for binary32 (`p = 24`). -/
theorem binary32_9 : (2 : ℝ) ^ (24 : ℕ) < 10 ^ ((9 : ℕ) - 1 : ℤ) := by norm_num

/-- The criterion fails at 16 digits for binary64. -/
theorem binary64_16_insufficient : (10 : ℝ) ^ ((16 : ℕ) - 1 : ℤ) < 2 ^ (53 : ℕ) := by norm_num

/-- **Matula's round trip for binary64 with 17 digits**: in the common binade and
decade of `x`, the 17-digit decimal grid is finer than the binary64 grid, so printing and
re-reading returns every binary64 grid point unchanged. -/
theorem binary64_roundtrip {x : ℝ} {d e : ℤ} (hd : (10 : ℝ) ^ d ≤ x) (he : x < 2 ^ (e + 1))
    (n : ℤ) :
    fl (2 ^ (e - 53 + 1)) (fl (10 ^ (d - 17 + 1)) (2 ^ (e - 53 + 1) * n)) =
      2 ^ (e - 53 + 1) * n := by
  have hs := spacing (p := 53) (q := 17) hd he binary64_17
  push_cast at hs
  exact roundtrip (by positivity) (by positivity) hs n

end FormalPhys.DecimalRoundTrip
