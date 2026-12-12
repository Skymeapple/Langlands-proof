import Mathlib

/-!
# A verified shortest-digit decimal printer

`DecimalShortest.lean` specifies what Ryū and Grisu compute: for a float `x` with rounding
interval `[lo, hi]` (`0 < lo < hi`), output `n · 10^k ∈ [lo, hi]` with `k` as large as possible,
and among those digit strings the one closest to `x`. This module gives an **executable
printer on rationals** and proves it meets that specification:

* `fitsB`: a decidable test, `⌈lo/10^k⌉ · 10^k ≤ hi`, equivalent to "some multiple of `10^k`
  lies in `[lo, hi]`" (`fitsB_iff`);
* `search`: scan exponents downward from `⌊log₁₀ hi⌋ + 1`; `print` returns the first fitting
  exponent together with the admissible digit string nearest to `x`;
* `print_mem`: **the printed decimal lies in `[lo, hi]`** (so it reads back as `x`);
* `print_shortest`: **no larger exponent works**: the output has the fewest significant digits;
* `print_closest`: **among all admissible digit strings at that exponent, the output is closest
  to `x`**.
-/

namespace FormalPhys.ShortestPrint

/-- Some multiple of `10^k` lies in `[lo, hi]`. -/
def Fits (lo hi : ℚ) (k : ℤ) : Prop := ∃ n : ℤ, lo ≤ n * (10 : ℚ) ^ k ∧ n * (10 : ℚ) ^ k ≤ hi

/-- The decidable test. -/
def fitsB (lo hi : ℚ) (k : ℤ) : Bool := decide ((⌈lo / 10 ^ k⌉ : ℚ) * 10 ^ k ≤ hi)

theorem pow_pos' (k : ℤ) : (0 : ℚ) < 10 ^ k := zpow_pos_of_pos (by norm_num) k

theorem fitsB_iff (lo hi : ℚ) (k : ℤ) : fitsB lo hi k = true ↔ Fits lo hi k := by
  have hp := pow_pos' k
  unfold fitsB Fits
  rw [decide_eq_true_iff]
  constructor
  · intro h
    refine ⟨⌈lo / 10 ^ k⌉, ?_, h⟩
    have := Int.le_ceil (lo / 10 ^ k)
    rwa [div_le_iff₀ hp] at this
  · rintro ⟨n, h1, h2⟩
    have : ⌈lo / 10 ^ k⌉ ≤ n := Int.ceil_le.2 (by rw [div_le_iff₀ hp]; exact h1)
    calc (⌈lo / 10 ^ k⌉ : ℚ) * 10 ^ k ≤ n * 10 ^ k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast this) hp.le
      _ ≤ hi := h2

theorem fits_of_width {lo hi : ℚ} {k : ℤ} (h : (10 : ℚ) ^ k ≤ hi - lo) : Fits lo hi k := by
  have hp := pow_pos' k
  refine ⟨⌈lo / 10 ^ k⌉, ?_, ?_⟩
  · have := Int.le_ceil (lo / 10 ^ k); rwa [div_le_iff₀ hp] at this
  · have := Int.ceil_lt_add_one (lo / 10 ^ k)
    have h' : (⌈lo / 10 ^ k⌉ : ℚ) * 10 ^ k < (lo / 10 ^ k + 1) * 10 ^ k :=
      mul_lt_mul_of_pos_right this hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h'
    linarith

theorem not_fits_of_large {lo hi : ℚ} (hlo : 0 < lo) {k : ℤ} (hk : hi < (10 : ℚ) ^ k) :
    ¬ Fits lo hi k := by
  rintro ⟨n, h1, h2⟩
  have hp := pow_pos' k
  have hn : 0 < n := by
    by_contra h
    push_neg at h
    have : (n : ℚ) * 10 ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le
    linarith
  have : (10 : ℚ) ^ k ≤ n * 10 ^ k := le_mul_of_one_le_left hp.le (by exact_mod_cast hn)
  linarith

/-- Downward exponent search with fuel. -/
def search (lo hi : ℚ) : ℕ → ℤ → ℤ
  | 0, k => k
  | n + 1, k => if fitsB lo hi k then k else search lo hi n (k - 1)

theorem search_spec (lo hi : ℚ) :
    ∀ (n : ℕ) (k : ℤ), Fits lo hi (k - n) →
      Fits lo hi (search lo hi n k) ∧ search lo hi n k ≤ k ∧
        ∀ j, search lo hi n k < j → j ≤ k → ¬ Fits lo hi j := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [Nat.cast_zero, sub_zero] at hk
    exact ⟨hk, le_rfl, fun j h1 h2 => absurd h2 (not_le.2 h1)⟩
  | succ n ih =>
    intro k hk
    simp only [search]
    split_ifs with hf
    · exact ⟨(fitsB_iff _ _ _).1 hf, le_rfl, fun j h1 h2 => absurd h2 (not_le.2 h1)⟩
    · have e : k - 1 - (n : ℤ) = k - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have hk' : Fits lo hi (k - 1 - n) := by rw [e]; exact hk
      obtain ⟨a, b, c⟩ := ih (k - 1) hk'
      refine ⟨a, by omega, fun j h1 h2 => ?_⟩
      rcases lt_or_eq_of_le h2 with h2 | rfl
      · exact c j h1 (by omega)
      · intro hj; exact hf ((fitsB_iff _ _ _).2 hj)

/-- Starting exponent `⌊log₁₀ hi⌋ + 1` and the guaranteed one `⌊log₁₀ (hi − lo)⌋`. -/
def kTop (hi : ℚ) : ℤ := Int.log 10 hi + 1

def kBot (lo hi : ℚ) : ℤ := Int.log 10 (hi - lo)

/-- The exponent of the shortest decimal. -/
def exponent (lo hi : ℚ) : ℤ := search lo hi (kTop hi - kBot lo hi).toNat (kTop hi)


/-- Clamp `v` into `[a, b]`. -/
def clamp (a b v : ℤ) : ℤ := max a (min b v)

/-- **The printer**: exponent `k` and digits `n` with `n · 10^k ∈ [lo, hi]` closest to `x`. -/
def print (lo hi x : ℚ) : ℤ × ℤ :=
  let k := exponent lo hi
  (clamp ⌈lo / 10 ^ k⌉ ⌊hi / 10 ^ k⌋ (round (x / 10 ^ k)), k)

theorem exponent_spec {lo hi : ℚ} (hlo : 0 < lo) (hlt : lo < hi) :
    Fits lo hi (exponent lo hi) ∧ ∀ j, exponent lo hi < j → ¬ Fits lo hi j := by
  have hw : 0 < hi - lo := sub_pos.2 hlt
  have hbot : (10 : ℚ) ^ kBot lo hi ≤ hi - lo := Int.zpow_log_le_self (by norm_num) hw
  have htop : hi < (10 : ℚ) ^ kTop hi := Int.lt_zpow_succ_log_self (by norm_num) hi
  have hle : kBot lo hi ≤ kTop hi := by
    by_contra h
    push_neg at h
    have : (10 : ℚ) ^ kTop hi ≤ 10 ^ kBot lo hi := zpow_le_of_le (by norm_num) h.le
    linarith
  have hstart : Fits lo hi (kTop hi - ((kTop hi - kBot lo hi).toNat : ℕ)) := by
    rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel]
    exact fits_of_width hbot
  obtain ⟨a, -, c⟩ := search_spec lo hi _ _ hstart
  refine ⟨a, fun j hj => ?_⟩
  by_cases hjk : j ≤ kTop hi
  · exact c j hj hjk
  · push_neg at hjk
    apply not_fits_of_large hlo
    calc hi < 10 ^ kTop hi := htop
      _ ≤ 10 ^ j := zpow_le_of_le (by norm_num) hjk.le

/-- **The printed decimal lies in the rounding interval.** -/
theorem print_mem {lo hi : ℚ} (x : ℚ) (hlo : 0 < lo) (hlt : lo < hi) :
    lo ≤ (print lo hi x).1 * (10 : ℚ) ^ (print lo hi x).2 ∧
      (print lo hi x).1 * (10 : ℚ) ^ (print lo hi x).2 ≤ hi := by
  obtain ⟨hf, -⟩ := exponent_spec hlo hlt
  set k := exponent lo hi
  have hp := pow_pos' k
  obtain ⟨n, h1, h2⟩ := hf
  have ha : ⌈lo / 10 ^ k⌉ ≤ n := Int.ceil_le.2 (by rw [div_le_iff₀ hp]; exact h1)
  have hb : n ≤ ⌊hi / 10 ^ k⌋ := Int.le_floor.2 (by rw [le_div_iff₀ hp]; exact h2)
  have hab : ⌈lo / 10 ^ k⌉ ≤ ⌊hi / 10 ^ k⌋ := ha.trans hb
  set m := clamp ⌈lo / 10 ^ k⌉ ⌊hi / 10 ^ k⌋ (round (x / 10 ^ k))
  have hm1 : ⌈lo / 10 ^ k⌉ ≤ m := le_max_left _ _
  have hm2 : m ≤ ⌊hi / 10 ^ k⌋ := max_le hab (min_le_left _ _)
  show lo ≤ (m : ℚ) * 10 ^ k ∧ (m : ℚ) * 10 ^ k ≤ hi
  constructor
  · have : lo / 10 ^ k ≤ m := (Int.le_ceil _).trans (by exact_mod_cast hm1)
    rwa [div_le_iff₀ hp] at this
  · have : (m : ℚ) ≤ hi / 10 ^ k := (by exact_mod_cast hm2 : (m : ℚ) ≤ ⌊hi / 10 ^ k⌋).trans
      (Int.floor_le _)
    rwa [le_div_iff₀ hp] at this

/-- **Shortest:** no exponent larger than the printed one admits a decimal in `[lo, hi]`. -/
theorem print_shortest {lo hi : ℚ} (x : ℚ) (hlo : 0 < lo) (hlt : lo < hi) (j : ℤ)
    (hj : (print lo hi x).2 < j) : ¬ Fits lo hi j :=
  (exponent_spec hlo hlt).2 j hj

/-- **Closest:** every admissible digit string at the printed exponent is at least as far
from `x / 10^k` as the printed one. -/
theorem print_closest {lo hi : ℚ} (x : ℚ) (n : ℤ) (hn1 : lo ≤ n * (10 : ℚ) ^ (print lo hi x).2)
    (hn2 : n * (10 : ℚ) ^ (print lo hi x).2 ≤ hi) :
    |x / 10 ^ (print lo hi x).2 - (print lo hi x).1| ≤ |x / 10 ^ (print lo hi x).2 - n| := by
  set k := (print lo hi x).2
  have hp := pow_pos' k
  set a := ⌈lo / 10 ^ k⌉
  set b := ⌊hi / 10 ^ k⌋
  set y := x / 10 ^ k
  have ha : a ≤ n := Int.ceil_le.2 (by rw [div_le_iff₀ hp]; exact hn1)
  have hb : n ≤ b := Int.le_floor.2 (by rw [le_div_iff₀ hp]; exact hn2)
  show |y - clamp a b (round y)| ≤ |y - n|
  have hrn : |y - round y| ≤ |y - n| := by
    have := round_le y n
    exact this
  unfold clamp
  rcases le_total (round y) b with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total a (round y) with h2 | h2
    · rw [max_eq_right h2]; exact hrn
    · rw [max_eq_left h2]
      -- round y ≤ a ≤ n: a is between round y and n
      have h2' : (round y : ℚ) ≤ a := by exact_mod_cast h2
      have ha' : (a : ℚ) ≤ n := by exact_mod_cast ha
      rcases le_or_lt y (a : ℚ) with hya | hya
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]
        calc y - a ≤ y - round y := by linarith
          _ ≤ |y - round y| := le_abs_self _
          _ ≤ |y - n| := hrn
  · rw [min_eq_left h1]
    have hab : a ≤ b := ha.trans hb
    rw [max_eq_right hab]
    have h1' : (b : ℚ) ≤ round y := by exact_mod_cast h1
    have hb' : (n : ℚ) ≤ b := by exact_mod_cast hb
    rcases le_or_lt (b : ℚ) y with hyb | hyb
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]
      calc -(y - b) ≤ round y - y := by linarith
        _ ≤ |y - round y| := by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ |y - n| := hrn

end FormalPhys.ShortestPrint
