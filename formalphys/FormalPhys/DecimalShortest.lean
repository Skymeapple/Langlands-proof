import Mathlib

/-!
# Specification of shortest-digit decimal printing

A printer such as Ryū or Grisu must output, for a binary float `x` with rounding interval
`[lo, hi]` (every real in it rounds back to `x`), a decimal `n·10^k` in `[lo, hi]` with as few
significant digits as possible, i.e. with `k` as large as possible.

* `exists_multiple`: if `hi − lo ≥ u > 0`, some multiple `n·u` lies in `[lo, hi]`;
* `fits_mono`: if a `10^k` multiple fits, so does a `10^{k'}` multiple for `k' ≤ k`;
* `fits_of_width`: a `10^k` multiple fits whenever `10^k ≤ hi − lo`;
* `not_fits_of_large`: for `0 < lo`, no multiple of `10^k` with `hi < 10^k` fits;
* `shortest_exists`: **for every positive interval with `lo < hi` there is a greatest
  exponent `k` such that a multiple of `10^k` lies in `[lo, hi]`**: the shortest output is
  well defined, and (`fits_mono`) every coarser search from below finds it;
* `shortest_unique_digits`: at that `k`, the admissible digit strings `n` form an interval of
  integers, and if `10^k > (hi − lo)` there is at most one, so the shortest output is unique
  unless the interval is at least one unit wide (where the printer picks the closest).
-/

namespace FormalPhys.DecimalShortest

/-- A multiple of `10^k` lies in `[lo, hi]`. -/
def fits (lo hi : ℝ) (k : ℤ) : Prop := ∃ n : ℤ, lo ≤ n * (10 : ℝ) ^ k ∧ n * (10 : ℝ) ^ k ≤ hi

theorem exists_multiple {lo hi u : ℝ} (hu : 0 < u) (h : u ≤ hi - lo) :
    ∃ n : ℤ, lo ≤ n * u ∧ n * u ≤ hi := by
  refine ⟨⌈lo / u⌉, ?_, ?_⟩
  · have := Int.le_ceil (lo / u); rwa [div_le_iff₀ hu] at this
  · have := Int.ceil_lt_add_one (lo / u)
    have h2 : (⌈lo / u⌉ : ℝ) * u < (lo / u + 1) * u := mul_lt_mul_of_pos_right this hu
    rw [add_mul, div_mul_cancel₀ _ hu.ne'] at h2
    linarith

theorem fits_of_width {lo hi : ℝ} {k : ℤ} (h : (10 : ℝ) ^ k ≤ hi - lo) : fits lo hi k :=
  exists_multiple (zpow_pos_of_pos (by norm_num) k) h

theorem fits_mono {lo hi : ℝ} {k k' : ℤ} (hk : k' ≤ k) (h : fits lo hi k) : fits lo hi k' := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  obtain rfl : k = k' + d := by omega
  refine ⟨n * 10 ^ d, ?_, ?_⟩ <;>
  · push_cast
    rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast] at h1 h2
    linarith [show (n : ℝ) * 10 ^ d * 10 ^ k' = n * (10 ^ k' * 10 ^ d) by ring]

theorem not_fits_of_large {lo hi : ℝ} (hlo : 0 < lo) {k : ℤ} (hk : hi < (10 : ℝ) ^ k) :
    ¬ fits lo hi k := by
  rintro ⟨n, h1, h2⟩
  have hp : (0 : ℝ) < 10 ^ k := zpow_pos_of_pos (by norm_num) k
  rcases le_or_lt n 0 with hn | hn
  · have : (n : ℝ) * 10 ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) hp.le
    linarith
  · have : (1 : ℝ) * 10 ^ k ≤ n * 10 ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hp.le
    linarith

/-- **The shortest decimal exists.** -/
theorem shortest_exists {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ k : ℤ, fits lo hi k ∧ ∀ k', fits lo hi k' → k' ≤ k := by
  classical
  -- some exponent fits
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, (10 : ℝ) ^ k ≤ hi - lo := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (hi - lo)) (by norm_num : (1 : ℝ) < 10)
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast]
    have hpos : 0 < hi - lo := by linarith
    rw [div_lt_iff hpos] at hm
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith [mul_comm ((10 : ℝ) ^ m) (hi - lo)]
  -- and the fitting exponents are bounded above
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt hi (by norm_num : (1 : ℝ) < 10)
  have hb : ∀ k, fits lo hi k → k ≤ K := by
    intro k hk
    by_contra hc; push_neg at hc
    apply not_fits_of_large hlo _ hk
    calc hi < 10 ^ K := hK
      _ = (10 : ℝ) ^ (K : ℤ) := (zpow_natCast _ _).symm
      _ ≤ 10 ^ k := zpow_le_of_le (by norm_num) hc.le
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd ⟨K, hb⟩ ⟨k₀, fits_of_width hk₀⟩
  exact ⟨k, hk, hmax⟩

/-- At a coarse exponent the admissible digit string is unique. -/
theorem shortest_unique_digits {lo hi : ℝ} {k : ℤ} (hw : hi - lo < (10 : ℝ) ^ k) {n m : ℤ}
    (hn : lo ≤ n * (10 : ℝ) ^ k ∧ n * (10 : ℝ) ^ k ≤ hi)
    (hm : lo ≤ m * (10 : ℝ) ^ k ∧ m * (10 : ℝ) ^ k ≤ hi) : n = m := by
  have hp : (0 : ℝ) < 10 ^ k := zpow_pos_of_pos (by norm_num) k
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : ((n : ℝ) + 1) * 10 ^ k ≤ m * 10 ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp.le
    nlinarith
  · have : ((m : ℝ) + 1) * 10 ^ k ≤ n * 10 ^ k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp.le
    nlinarith

end FormalPhys.DecimalShortest
