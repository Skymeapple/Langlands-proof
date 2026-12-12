import FormalPhys.RyuWords

/-!
# Ryū's integer logarithms and multiplier tables, verified

Ryū replaces every logarithm by a multiply-and-shift on 32-bit integers, and every power of
5 by a 125-bit table entry split into two 64-bit words.  All of this is checked here over
the full ranges the reference implementation documents, by kernel evaluation of exact
natural-number arithmetic (`by rfl` on a Boolean loop; no `native_decide`):

* `pow5bits_spec`: `pow5bits e = ((e·1217359) >> 19) + 1` is the bit length of `5^e`,
  `2^(pow5bits e − 1) ≤ 5^e < 2^(pow5bits e)`, for `0 ≤ e ≤ 3528`;
* `log10Pow2_spec`: `(e·78913) >> 18 = ⌊log₁₀ 2^e⌋` for `0 ≤ e ≤ 1650`;
* `log10Pow5_spec`: `(e·732923) >> 20 = ⌊log₁₀ 5^e⌋` for `0 ≤ e ≤ 2620`;
* `inv_bounds`, `inv_error`: the inverse table `DOUBLE_POW5_INV_SPLIT[q] = ⌊2^k/5^q⌋ + 1`
  (`k = pow5bits q − 1 + 125`) has at most 126 bits and over-approximates `2^k/5^q` by at
  most one unit, for the 342 entries;
* `pow5_bounds`: the table `DOUBLE_POW5_SPLIT[i]` (the top 125 bits of `5^i`) lies in
  `[2^124, 2^125)` and, for `i ≥ 54` where it truncates, under-approximates `5^i/2^s` by at
  most one unit;
* `mulShift_inv`, `mulShift_pow5`: `mulShift64` applied to the split words of a table entry
  computes `⌊m·entry/2^j⌋` exactly for every 64-bit `m` below `2^57`, the range Ryū uses
  (`4·m₂ + 2 < 2^55`), and shifts `64 < j < 128` with a 64-bit quotient.
-/

namespace FormalPhys.RyuTables

open RyuWords

/-- A Boolean loop over `0, …, n − 1`, evaluated by the kernel. -/
def chk (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && chk f n

theorem chk_spec {f : ℕ → Bool} {n : ℕ} (h : chk f n = true) : ∀ e < n, f e = true := by
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    simp only [chk, Bool.and_eq_true] at h
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact ih h.2 e he
    · exact h.1

/-! ### Integer logarithms -/

def pow5bits (e : ℕ) : ℕ := ((e * 1217359) >>> 19) + 1
def log10Pow2 (e : ℕ) : ℕ := (e * 78913) >>> 18
def log10Pow5 (e : ℕ) : ℕ := (e * 732923) >>> 20

def okPow5bits (e : ℕ) : Bool := 2 ^ (pow5bits e - 1) ≤ 5 ^ e && 5 ^ e < 2 ^ pow5bits e
def okLog2 (e : ℕ) : Bool := 10 ^ log10Pow2 e ≤ 2 ^ e && 2 ^ e < 10 ^ (log10Pow2 e + 1)
def okLog5 (e : ℕ) : Bool := 10 ^ log10Pow5 e ≤ 5 ^ e && 5 ^ e < 10 ^ (log10Pow5 e + 1)

set_option maxRecDepth 100000 in
theorem chk_pow5bits : chk okPow5bits 3529 = true := by rfl
set_option maxRecDepth 100000 in
theorem chk_log2 : chk okLog2 1651 = true := by rfl
set_option maxRecDepth 100000 in
theorem chk_log5 : chk okLog5 2621 = true := by rfl

theorem pow5bits_spec {e : ℕ} (he : e ≤ 3528) :
    2 ^ (pow5bits e - 1) ≤ 5 ^ e ∧ 5 ^ e < 2 ^ pow5bits e := by
  have := chk_spec chk_pow5bits e (by omega)
  simpa [okPow5bits] using this

theorem log10Pow2_spec {e : ℕ} (he : e ≤ 1650) :
    10 ^ log10Pow2 e ≤ 2 ^ e ∧ 2 ^ e < 10 ^ (log10Pow2 e + 1) := by
  have := chk_spec chk_log2 e (by omega)
  simpa [okLog2] using this

theorem log10Pow5_spec {e : ℕ} (he : e ≤ 2620) :
    10 ^ log10Pow5 e ≤ 5 ^ e ∧ 5 ^ e < 10 ^ (log10Pow5 e + 1) := by
  have := chk_spec chk_log5 e (by omega)
  simpa [okLog5] using this

/-- Hence `log10Pow2 e` is `Nat.log 10 (2^e)`. -/
theorem log10Pow2_eq {e : ℕ} (he : e ≤ 1650) : log10Pow2 e = Nat.log 10 (2 ^ e) := by
  obtain ⟨h1, h2⟩ := log10Pow2_spec he
  exact (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm

theorem log10Pow5_eq {e : ℕ} (he : e ≤ 2620) : log10Pow5 e = Nat.log 10 (5 ^ e) := by
  obtain ⟨h1, h2⟩ := log10Pow5_spec he
  exact (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm

theorem pow5bits_eq {e : ℕ} (he : e ≤ 3528) : pow5bits e = Nat.log 2 (5 ^ e) + 1 := by
  obtain ⟨h1, h2⟩ := pow5bits_spec he
  have hp : 1 ≤ pow5bits e := by unfold pow5bits; omega
  have := Nat.log_eq_of_pow_le_of_lt_pow h1 (by rwa [Nat.sub_add_cancel hp])
  omega

/-! ### The multiplier tables -/

/-- `DOUBLE_POW5_INV_SPLIT[q]` as one number. -/
def invEntry (q : ℕ) : ℕ := 2 ^ (pow5bits q - 1 + 125) / 5 ^ q + 1

/-- `DOUBLE_POW5_SPLIT[i]`: the top 125 bits of `5^i`. -/
def pow5Entry (i : ℕ) : ℕ :=
  if pow5bits i ≤ 125 then 5 ^ i * 2 ^ (125 - pow5bits i) else 5 ^ i / 2 ^ (pow5bits i - 125)

/-- The split into `(mul[0], mul[1])`. -/
def split (x : ℕ) : U64 × U64 := (BitVec.ofNat 64 (x % 2 ^ 64), BitVec.ofNat 64 (x / 2 ^ 64))

def okInv (q : ℕ) : Bool := 2 ^ 124 ≤ invEntry q && invEntry q < 2 ^ 126
def okPow5 (i : ℕ) : Bool := 2 ^ 124 ≤ pow5Entry i && pow5Entry i < 2 ^ 125

set_option maxRecDepth 100000 in
theorem chk_inv : chk okInv 342 = true := by rfl
set_option maxRecDepth 100000 in
theorem chk_pow5 : chk okPow5 326 = true := by rfl

theorem inv_bounds {q : ℕ} (hq : q < 342) : 2 ^ 124 ≤ invEntry q ∧ invEntry q < 2 ^ 126 := by
  simpa [okInv] using chk_spec chk_inv q hq

theorem pow5_bounds {i : ℕ} (hi : i < 326) : 2 ^ 124 ≤ pow5Entry i ∧ pow5Entry i < 2 ^ 125 := by
  simpa [okPow5] using chk_spec chk_pow5 i hi

/-- The inverse entry exceeds `2^k/5^q` by at most one unit: `0 < M·5^q − 2^k ≤ 5^q`. -/
theorem inv_error (q : ℕ) :
    2 ^ (pow5bits q - 1 + 125) < invEntry q * 5 ^ q ∧
      invEntry q * 5 ^ q ≤ 2 ^ (pow5bits q - 1 + 125) + 5 ^ q := by
  have h5 : 0 < 5 ^ q := by positivity
  unfold invEntry
  constructor
  · rw [add_mul, one_mul]
    have := Nat.lt_div_mul_add h5 (a := 2 ^ (pow5bits q - 1 + 125))
    linarith
  · rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (2 ^ (pow5bits q - 1 + 125)) (5 ^ q)
    omega

/-- The truncating entries under-approximate `5^i / 2^s` by less than one unit. -/
theorem pow5_error (i : ℕ) (h : 125 < pow5bits i) :
    pow5Entry i * 2 ^ (pow5bits i - 125) ≤ 5 ^ i ∧
      5 ^ i < (pow5Entry i + 1) * 2 ^ (pow5bits i - 125) := by
  have hp : 0 < 2 ^ (pow5bits i - 125) := by positivity
  unfold pow5Entry
  rw [if_neg (by omega)]
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hp

/-! ### `mulShift64` on table entries -/

theorem split_val {x : ℕ} (hx : x < 2 ^ 128) :
    (split x).2.toNat * 2 ^ 64 + (split x).1.toNat = x := by
  simp only [split, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_eq_of_lt (a := x / 2 ^ 64)]
  · rw [mul_comm]; exact Nat.div_add_mod x _
  · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; calc x < 2 ^ 128 := hx
      _ = 2 ^ 64 * 2 ^ 64 := by norm_num

/-- `mulShift64` on a 126-bit entry is the exact `⌊m·entry/2^j⌋` whenever that fits in
64 bits. -/
theorem mulShift_entry (m : U64) {x j : ℕ} (hx : x < 2 ^ 128) (h1 : 64 < j) (h2 : j < 128)
    (hfit : m.toNat * x / 2 ^ j < 2 ^ 64) :
    (mulShift64 m (split x) j).toNat = m.toNat * x / 2 ^ j := by
  have := mulShift64_exact m (split x) h1 h2 (by rwa [split_val hx])
  rwa [split_val hx] at this

theorem mulShift_inv (m : U64) {q j : ℕ} (hq : q < 342) (h1 : 64 < j) (h2 : j < 128)
    (hfit : m.toNat * invEntry q / 2 ^ j < 2 ^ 64) :
    (mulShift64 m (split (invEntry q)) j).toNat = m.toNat * invEntry q / 2 ^ j :=
  mulShift_entry m (lt_of_lt_of_le (inv_bounds hq).2 (by norm_num)) h1 h2 hfit

theorem mulShift_pow5 (m : U64) {i j : ℕ} (hi : i < 326) (h1 : 64 < j) (h2 : j < 128)
    (hfit : m.toNat * pow5Entry i / 2 ^ j < 2 ^ 64) :
    (mulShift64 m (split (pow5Entry i)) j).toNat = m.toNat * pow5Entry i / 2 ^ j :=
  mulShift_entry m (lt_of_lt_of_le (pow5_bounds hi).2 (by norm_num)) h1 h2 hfit

/-- The fit condition holds automatically for `m < 2^57` and `j ≥ 119`, since entries have
at most 126 bits. -/
theorem fit_of_small {m x j : ℕ} (hm : m < 2 ^ 57) (hx : x < 2 ^ 126) (hj : 119 ≤ j) :
    m * x / 2 ^ j < 2 ^ 64 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc m * x < 2 ^ 57 * 2 ^ 126 := Nat.mul_lt_mul'' hm hx
    _ = 2 ^ 64 * 2 ^ 119 := by norm_num
    _ ≤ 2 ^ 64 * 2 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)

end FormalPhys.RyuTables
