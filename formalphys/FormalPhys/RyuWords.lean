import Mathlib

/-!
# Ryū's 64-bit word arithmetic, verified

Ryū's reference implementation (`d2s.c`) computes `⌊m · M / 2^j⌋` for a 55-bit `m` and a
125-bit table multiplier `M` using only `uint64_t` operations: on platforms without a
128-bit type, `umul128` builds the full product from four 32×32-bit products, `shiftright128`
shifts a two-word value, and `mulShift64` combines them.  Here `uint64_t` is modelled by
`BitVec 64` (wrap-around `+`, `*`, shifts, `|`, and the `(uint32_t)` cast as truncation),
which is exactly C's unsigned semantics, and each routine is transcribed line by line.

* `umul128_spec`: the two returned words are the high and low halves of the exact
  128-bit product;
* `shiftright128_spec`: for `0 < d < 64`, the result is `⌊(hi·2^64 + lo)/2^d⌋ mod 2^64`;
* `mulShift64_spec`: for `64 < j < 128`, `mulShift64 m (M₀, M₁) j = ⌊m·M/2^j⌋ mod 2^64` with
  `M = M₁·2^64 + M₀`, including the carry propagation `if (sum < high0) ++high1`;
* `mulShift64_exact`: when the quotient fits in 64 bits (as in Ryū's use) the result is
  exactly `⌊m·M/2^j⌋`;
* `div5_spec`, `div10_spec`, `div100_spec`, `div1e8_spec`: Ryū's divisions by multiplication
  with the magic constants `0xCCCCCCCCCCCCCCCD`, `0x28F5C28F5C28F5C3`, `0xABCC77118461CEFD`
  are exact for every 64-bit input (`magic_div`).
-/

namespace FormalPhys.RyuWords

abbrev U64 := BitVec 64

/-- `(uint64_t)(uint32_t) x`. -/
def lo32 (x : U64) : U64 := BitVec.zeroExtend 64 (BitVec.truncate 32 x)

/-- `(uint64_t)(uint32_t)(x >> 32)`. -/
def hi32 (x : U64) : U64 := lo32 (x >>> 32)

/-- Ryū's portable `umul128`: returns `(productHi, productLo)`. -/
def umul128 (a b : U64) : U64 × U64 :=
  let aLo := lo32 a
  let aHi := hi32 a
  let bLo := lo32 b
  let bHi := hi32 b
  let b00 := aLo * bLo
  let b01 := aLo * bHi
  let b10 := aHi * bLo
  let b11 := aHi * bHi
  let b00Lo := lo32 b00
  let b00Hi := hi32 b00
  let mid1 := b10 + b00Hi
  let mid1Lo := lo32 mid1
  let mid1Hi := hi32 mid1
  let mid2 := b01 + mid1Lo
  let mid2Lo := lo32 mid2
  let mid2Hi := hi32 mid2
  let pHi := b11 + mid1Hi + mid2Hi
  let pLo := (mid2Lo <<< 32) ||| b00Lo
  (pHi, pLo)

/-- `shiftright128(lo, hi, dist) = (hi << (64 - dist)) | (lo >> dist)`. -/
def shiftright128 (lo hi : U64) (dist : ℕ) : U64 := (hi <<< (64 - dist)) ||| (lo >>> dist)

/-- Ryū's `mulShift64(m, mul, j)` with `mul = (mul[0], mul[1])`. -/
def mulShift64 (m : U64) (mul : U64 × U64) (j : ℕ) : U64 :=
  let p1 := umul128 m mul.2
  let high1 := p1.1
  let low1 := p1.2
  let high0 := (umul128 m mul.1).1
  let sum := high0 + low1
  let high1' := if sum < high0 then high1 + 1 else high1
  shiftright128 sum high1' (j - 64)

/-! ### `toNat` of the primitives -/

theorem toNat_lt (x : U64) : x.toNat < 2 ^ 64 := x.isLt

theorem toNat_lo32 (x : U64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.toNat_zeroExtend, BitVec.toNat_truncate]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

theorem toNat_hi32 (x : U64) : (hi32 x).toNat = x.toNat / 2 ^ 32 := by
  unfold hi32
  rw [toNat_lo32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have := toNat_lt x
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  calc x.toNat < 2 ^ 64 := this
    _ = 2 ^ 32 * 2 ^ 32 := by norm_num

theorem toNat_mul_small {x y : U64} (h : x.toNat * y.toNat < 2 ^ 64) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem toNat_add_small {x y : U64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem toNat_or_shift {x y : U64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ((x <<< 32) ||| y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h1 : x.toNat * 2 ^ 32 < 2 ^ 64 := by
    calc x.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hx (by norm_num)
      _ = 2 ^ 64 := by norm_num
  rw [Nat.mod_eq_of_lt h1, mul_comm, Nat.mul_add_lt_is_or hy]

theorem mul32_lt {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-! ### `umul128` -/

theorem umul128_spec (a b : U64) :
    (umul128 a b).1.toNat * 2 ^ 64 + (umul128 a b).2.toNat = a.toNat * b.toNat := by
  have ha := toNat_lt a
  have hb := toNat_lt b
  set A0 := a.toNat % 2 ^ 32 with hA0
  set A1 := a.toNat / 2 ^ 32 with hA1
  set B0 := b.toNat % 2 ^ 32 with hB0
  set B1 := b.toNat / 2 ^ 32 with hB1
  have hA0l : A0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hB0l : B0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hA1l : A1 < 2 ^ 32 := by
    rw [hA1, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have hB1l : B1 < 2 ^ 32 := by
    rw [hB1, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have ea : a.toNat = 2 ^ 32 * A1 + A0 := (Nat.div_add_mod _ _).symm
  have eb : b.toNat = 2 ^ 32 * B1 + B0 := (Nat.div_add_mod _ _).symm
  have k00 := mul32_lt hA0l hB0l
  have k01 := mul32_lt hA0l hB1l
  have k10 := mul32_lt hA1l hB0l
  have k11 := mul32_lt hA1l hB1l
  have la : (lo32 a).toNat = A0 := toNat_lo32 a
  have lb : (lo32 b).toNat = B0 := toNat_lo32 b
  have ha' : (hi32 a).toNat = A1 := toNat_hi32 a
  have hb' : (hi32 b).toNat = B1 := toNat_hi32 b
  have t00 : (lo32 a * lo32 b).toNat = A0 * B0 := by
    rw [toNat_mul_small (by rw [la, lb]; omega), la, lb]
  have t01 : (lo32 a * hi32 b).toNat = A0 * B1 := by
    rw [toNat_mul_small (by rw [la, hb']; omega), la, hb']
  have t10 : (hi32 a * lo32 b).toNat = A1 * B0 := by
    rw [toNat_mul_small (by rw [ha', lb]; omega), ha', lb]
  have t11 : (hi32 a * hi32 b).toNat = A1 * B1 := by
    rw [toNat_mul_small (by rw [ha', hb']; omega), ha', hb']
  set q00 := A0 * B0 / 2 ^ 32 with hq00
  set r00 := A0 * B0 % 2 ^ 32 with hr00
  have hq00l : q00 < 2 ^ 32 := by rw [hq00, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have hr00l : r00 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have e00 : A0 * B0 = 2 ^ 32 * q00 + r00 := (Nat.div_add_mod _ _).symm
  have lb00 : (lo32 (lo32 a * lo32 b)).toNat = r00 := by rw [toNat_lo32, t00]
  have hb00 : (hi32 (lo32 a * lo32 b)).toNat = q00 := by rw [toNat_hi32, t00]
  have tm1 : (hi32 a * lo32 b + hi32 (lo32 a * lo32 b)).toNat = A1 * B0 + q00 := by
    rw [toNat_add_small (by rw [t10, hb00]; omega), t10, hb00]
  set q1 := (A1 * B0 + q00) / 2 ^ 32 with hq1
  set r1 := (A1 * B0 + q00) % 2 ^ 32 with hr1
  have hq1l : q1 < 2 ^ 32 := by rw [hq1, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have hr1l : r1 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have e1 : A1 * B0 + q00 = 2 ^ 32 * q1 + r1 := (Nat.div_add_mod _ _).symm
  have lm1 : (lo32 (hi32 a * lo32 b + hi32 (lo32 a * lo32 b))).toNat = r1 := by
    rw [toNat_lo32, tm1]
  have hm1 : (hi32 (hi32 a * lo32 b + hi32 (lo32 a * lo32 b))).toNat = q1 := by
    rw [toNat_hi32, tm1]
  have tm2 : (lo32 a * hi32 b + lo32 (hi32 a * lo32 b + hi32 (lo32 a * lo32 b))).toNat =
      A0 * B1 + r1 := by
    rw [toNat_add_small (by rw [t01, lm1]; omega), t01, lm1]
  set q2 := (A0 * B1 + r1) / 2 ^ 32 with hq2
  set r2 := (A0 * B1 + r1) % 2 ^ 32 with hr2
  have hq2l : q2 < 2 ^ 32 := by rw [hq2, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have hr2l : r2 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have e2 : A0 * B1 + r1 = 2 ^ 32 * q2 + r2 := (Nat.div_add_mod _ _).symm
  have lm2 : (lo32 (lo32 a * hi32 b + lo32 (hi32 a * lo32 b + hi32 (lo32 a * lo32 b)))).toNat
      = r2 := by rw [toNat_lo32, tm2]
  have hm2 : (hi32 (lo32 a * hi32 b + lo32 (hi32 a * lo32 b + hi32 (lo32 a * lo32 b)))).toNat
      = q2 := by rw [toNat_hi32, tm2]
  simp only [umul128]
  rw [toNat_add_small (by rw [toNat_add_small (by rw [t11, hm1]; omega), t11, hm1, hm2]; omega),
    toNat_add_small (by rw [t11, hm1]; omega), t11, hm1, hm2,
    toNat_or_shift (by rw [lm2]; omega) (by rw [lb00]; omega), lm2, lb00]
  have e00' : (A0 * B0 : ℤ) = 2 ^ 32 * q00 + r00 := by exact_mod_cast e00
  have e1' : (A1 * B0 + q00 : ℤ) = 2 ^ 32 * q1 + r1 := by exact_mod_cast e1
  have e2' : (A0 * B1 + r1 : ℤ) = 2 ^ 32 * q2 + r2 := by exact_mod_cast e2
  have : ((A1 * B1 + q1 + q2) * 2 ^ 64 + (r2 * 2 ^ 32 + r00) : ℤ) =
      (2 ^ 32 * A1 + A0 : ℤ) * (2 ^ 32 * B1 + B0) := by
    linear_combination -e00' - 2 ^ 32 * e1' - 2 ^ 32 * e2'
  rw [ea, eb]; exact_mod_cast this

/-! ### `shiftright128` -/

theorem shiftright128_spec (lo hi : U64) {d : ℕ} (h0 : 0 < d) (h64 : d < 64) :
    (shiftright128 lo hi d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ d % 2 ^ 64 := by
  have hl := toNat_lt lo
  unfold shiftright128
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hd : (2 : ℕ) ^ 64 = 2 ^ d * 2 ^ (64 - d) := by rw [← pow_add]; congr 1; omega
  generalize 64 - d = e at hd ⊢
  have hpd : 0 < 2 ^ d := by positivity
  set u := hi.toNat / 2 ^ d
  set v := hi.toNat % 2 ^ d
  have hv : v < 2 ^ d := Nat.mod_lt _ hpd
  have hh : hi.toNat = 2 ^ d * u + v := (Nat.div_add_mod _ _).symm
  have hq : lo.toNat / 2 ^ d < 2 ^ e := by
    rw [Nat.div_lt_iff_lt_mul hpd, mul_comm, ← hd]; exact hl
  have hev : 2 ^ e * v + lo.toNat / 2 ^ d < 2 ^ d * 2 ^ e := by
    calc 2 ^ e * v + lo.toNat / 2 ^ d < 2 ^ e * v + 2 ^ e := by omega
      _ = 2 ^ e * (v + 1) := by ring
      _ ≤ 2 ^ e * 2 ^ d := Nat.mul_le_mul_left _ hv
      _ = 2 ^ d * 2 ^ e := mul_comm _ _
  have L1 : hi.toNat * 2 ^ e % 2 ^ 64 = 2 ^ e * v := by
    rw [hh, hd, show (2 ^ d * u + v) * 2 ^ e = 2 ^ e * v + 2 ^ d * 2 ^ e * u by ring,
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hev)
  rw [L1, ← Nat.mul_add_lt_is_or hq, hd,
    show hi.toNat * (2 ^ d * 2 ^ e) + lo.toNat = 2 ^ d * (hi.toNat * 2 ^ e) + lo.toNat by ring,
    Nat.mul_add_div hpd, hh,
    show (2 ^ d * u + v) * 2 ^ e + lo.toNat / 2 ^ d =
      (2 ^ e * v + lo.toNat / 2 ^ d) + 2 ^ d * 2 ^ e * u by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hev]

/-! ### `mulShift64` -/

/-- The carry step: `sum = high0 + low1` wraps exactly when `sum < high0`, and the
incremented `high1` never overflows. -/
theorem carry_spec (m M0 M1 : U64) :
    (if (umul128 m M0).1 + (umul128 m M1).2 < (umul128 m M0).1 then (umul128 m M1).1 + 1
      else (umul128 m M1).1).toNat * 2 ^ 64 + ((umul128 m M0).1 + (umul128 m M1).2).toNat =
    (umul128 m M1).1.toNat * 2 ^ 64 + (umul128 m M0).1.toNat + (umul128 m M1).2.toNat := by
  have u1 := umul128_spec m M1
  have u0 := umul128_spec m M0
  generalize umul128 m M1 = p1 at u1 ⊢
  generalize umul128 m M0 = p0 at u0 ⊢
  obtain ⟨H1, L1⟩ := p1
  obtain ⟨H0, L0⟩ := p0
  simp only at u1 u0 ⊢
  have hm := toNat_lt m
  have hM0 := toNat_lt M0
  have hM1 := toNat_lt M1
  have hH0 := toNat_lt H0
  have hL0 := toNat_lt L0
  have hL1 := toNat_lt L1
  have hH1 := toNat_lt H1
  by_cases hc : H0.toNat + L1.toNat < 2 ^ 64
  · have hn : ¬ (H0 + L1 < H0) := by
      rw [BitVec.lt_def, toNat_add_small hc]; omega
    rw [if_neg hn, toNat_add_small hc]; ring
  · have hs : (H0 + L1).toNat = H0.toNat + L1.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hp : H0 + L1 < H0 := by rw [BitVec.lt_def, hs]; omega
    have hH1' : H1.toNat + 1 < 2 ^ 64 := by
      by_contra hcon
      have e : H1.toNat = 2 ^ 64 - 1 := by omega
      rw [e] at u1
      have h1 : m.toNat * M1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [if_pos hp, hs, toNat_add_small (by simp; omega)]
    simp; omega

theorem mulShift64_spec (m : U64) (mul : U64 × U64) {j : ℕ} (h1 : 64 < j) (h2 : j < 128) :
    (mulShift64 m mul j).toNat =
      m.toNat * (mul.2.toNat * 2 ^ 64 + mul.1.toNat) / 2 ^ j % 2 ^ 64 := by
  have u1 := umul128_spec m mul.2
  have u0 := umul128_spec m mul.1
  have hc := carry_spec m mul.1 mul.2
  unfold mulShift64
  simp only
  rw [shiftright128_spec _ _ (by omega) (by omega), hc]
  have hL0 := toNat_lt (umul128 m mul.1).2
  have hj : (2 : ℕ) ^ j = 2 ^ 64 * 2 ^ (j - 64) := by rw [← pow_add]; congr 1; omega
  have e : m.toNat * (mul.2.toNat * 2 ^ 64 + mul.1.toNat) =
      2 ^ 64 * ((umul128 m mul.2).1.toNat * 2 ^ 64 + (umul128 m mul.1).1.toNat +
        (umul128 m mul.2).2.toNat) + (umul128 m mul.1).2.toNat := by
    rw [mul_add, ← mul_assoc, ← u1, ← u0]; ring
  rw [e, hj, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by norm_num),
    Nat.div_eq_of_lt hL0, add_zero]

/-- In Ryū's use the quotient fits in 64 bits, and `mulShift64` is exact. -/
theorem mulShift64_exact (m : U64) (mul : U64 × U64) {j : ℕ} (h1 : 64 < j) (h2 : j < 128)
    (hfit : m.toNat * (mul.2.toNat * 2 ^ 64 + mul.1.toNat) / 2 ^ j < 2 ^ 64) :
    (mulShift64 m mul j).toNat = m.toNat * (mul.2.toNat * 2 ^ 64 + mul.1.toNat) / 2 ^ j := by
  rw [mulShift64_spec m mul h1 h2, Nat.mod_eq_of_lt hfit]

/-! ### Division by multiplication: `div5`, `div10`, `div100`, `div1e8` -/

/-- `umulh(a, b)`: the high word of the product. -/
def umulh (a b : U64) : U64 := (umul128 a b).1

theorem umulh_spec (a b : U64) : (umulh a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have h := umul128_spec a b
  have hl := toNat_lt (umul128 a b).2
  unfold umulh
  rw [← h, mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hl, add_zero]

/-- The magic-number division lemma: if `d·C = 2^k + e` and `x·e < 2^k`, then
`⌊x·C/2^k⌋ = ⌊x/d⌋`. -/
theorem magic_div {x d C k e : ℕ} (hd : 0 < d) (hC : d * C = 2 ^ k + e) (hx : x * e < 2 ^ k) :
    x * C / 2 ^ k = x / d := by
  have hm : d * (x * C) = x * 2 ^ k + x * e := by
    calc d * (x * C) = x * (d * C) := by ring
      _ = _ := by rw [hC]; ring
  have hxd := Nat.div_add_mod x d
  have hr := Nat.mod_lt x hd
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [hm]
    calc d * (x / d * 2 ^ k) = (d * (x / d)) * 2 ^ k := by ring
      _ ≤ x * 2 ^ k := Nat.mul_le_mul_right _ (Nat.mul_div_le x d)
      _ ≤ _ := Nat.le_add_right _ _
  · apply lt_of_mul_lt_mul_left (a := d) _ (Nat.zero_le _)
    rw [hm]
    have h1 : x % d + 1 ≤ d := hr
    calc x * 2 ^ k + x * e < x * 2 ^ k + 2 ^ k := by omega
      _ = (d * (x / d) + x % d + 1) * 2 ^ k := by rw [hxd]; ring
      _ ≤ (d * (x / d) + d) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = d * ((x / d).succ * 2 ^ k) := by rw [Nat.succ_eq_add_one]; ring

def div5 (x : U64) : U64 := umulh x 0xCCCCCCCCCCCCCCCD >>> 2
def div10 (x : U64) : U64 := umulh x 0xCCCCCCCCCCCCCCCD >>> 3
def div100 (x : U64) : U64 := umulh (x >>> 2) 0x28F5C28F5C28F5C3 >>> 2
def div1e8 (x : U64) : U64 := umulh x 0xABCC77118461CEFD >>> 26

theorem umulh_shift (a b : U64) (s : ℕ) :
    (umulh a b >>> s).toNat = a.toNat * b.toNat / 2 ^ (64 + s) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, umulh_spec, Nat.div_div_eq_div_mul,
    ← pow_add]

theorem div5_spec (x : U64) : (div5 x).toNat = x.toNat / 5 := by
  unfold div5; rw [umulh_shift]
  exact magic_div (e := 1) (by norm_num) (by rfl) (by have := toNat_lt x; omega)

theorem div10_spec (x : U64) : (div10 x).toNat = x.toNat / 10 := by
  unfold div10; rw [umulh_shift]
  exact magic_div (e := 2) (by norm_num) (by rfl) (by have := toNat_lt x; omega)

theorem div100_spec (x : U64) : (div100 x).toNat = x.toNat / 100 := by
  unfold div100; rw [umulh_shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [magic_div (e := 11) (d := 25) (by norm_num) (by rfl)]
  · rw [Nat.div_div_eq_div_mul]
  · have := toNat_lt x
    have : x.toNat / 2 ^ 2 < 2 ^ 62 := by omega
    omega

theorem div1e8_spec (x : U64) : (div1e8 x).toNat = x.toNat / 100000000 := by
  unfold div1e8; rw [umulh_shift]
  exact magic_div (e := 875776) (by norm_num) (by rfl) (by have := toNat_lt x; omega)

end FormalPhys.RyuWords
