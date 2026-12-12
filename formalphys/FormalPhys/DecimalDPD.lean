import Mathlib

/-!
# IEEE 754 decimal interchange formats: densely packed decimal and `decimal64`

IEEE 754-2008 stores decimal significands in *densely packed decimal* (DPD): three decimal
digits (`000`–`999`) in a ten-bit *declet*. This module defines the DPD encoder and decoder
by the standard's table and proves:

* `dpd_roundtrip`: **decoding the encoding of any three digits gives them back**;
* `encode_lt`, `decode_lt`: encodings are ten-bit, decodings are three-digit;
* `encode_injective`: distinct digit triples get distinct declets;
* `canonical_count`: **exactly `1000` of the `1024` declets are canonical**
  (`encode (decode m) = m`), and every declet decodes to some triple;
* test vectors from the standard (`999 ↦ 0x0FF`, `080 ↦ 0x00A`, …).

It then assembles the `decimal64` format (sign, 5-bit combination field, 8-bit exponent
continuation, five declets for 15 trailing digits) and proves
* `decode64_encode64`: **every finite `decimal64` datum `(s, C, E)` with `C < 10¹⁶`,
  `E < 768` round-trips through its 64-bit encoding**, together with the special values;
* `cohort`: `C · 10^q = (10C) · 10^{q−1}`: decimal formats have non-unique representations
  (cohorts), unlike binary ones.
-/

namespace FormalPhys.DecimalDPD

/-- Bit `i` of `n`. -/
def bit (n i : ℕ) : ℕ := n / 2 ^ i % 2

/-- DPD encoding of a number `n < 1000` (digits `d₂ d₁ d₀`). -/
def encode (n : ℕ) : ℕ :=
  let d2 := n / 100 % 10
  let d1 := n / 10 % 10
  let d0 := n % 10
  let b := bit d2 2; let c := bit d2 1; let d := bit d2 0
  let f := bit d1 2; let g := bit d1 1; let h := bit d1 0
  let j := bit d0 2; let k := bit d0 1; let m := bit d0 0
  let w (p q r s t u v w x y : ℕ) : ℕ :=
    512 * p + 256 * q + 128 * r + 64 * s + 32 * t + 16 * u + 8 * v + 4 * w + 2 * x + y
  match decide (8 ≤ d2), decide (8 ≤ d1), decide (8 ≤ d0) with
  | false, false, false => w b c d f g h 0 j k m
  | false, false, true  => w b c d f g h 1 0 0 m
  | false, true,  false => w b c d j k h 1 0 1 m
  | true,  false, false => w j k d f g h 1 1 0 m
  | true,  true,  false => w j k d 0 0 h 1 1 1 m
  | true,  false, true  => w f g d 0 1 h 1 1 1 m
  | false, true,  true  => w b c d 1 0 h 1 1 1 m
  | true,  true,  true  => w 0 0 d 1 1 h 1 1 1 m

/-- DPD decoding of a declet `m < 1024`. -/
def decode (n : ℕ) : ℕ :=
  let p := bit n 9; let q := bit n 8; let r := bit n 7
  let s := bit n 6; let t := bit n 5; let u := bit n 4
  let v := bit n 3; let w := bit n 2; let x := bit n 1; let y := bit n 0
  let num (a b c : ℕ) : ℕ := 100 * a + 10 * b + c
  if v = 0 then num (4 * p + 2 * q + r) (4 * s + 2 * t + u) (4 * w + 2 * x + y)
  else if w = 0 ∧ x = 0 then num (4 * p + 2 * q + r) (4 * s + 2 * t + u) (8 + y)
  else if w = 0 ∧ x = 1 then num (4 * p + 2 * q + r) (8 + u) (4 * s + 2 * t + y)
  else if w = 1 ∧ x = 0 then num (8 + r) (4 * s + 2 * t + u) (4 * p + 2 * q + y)
  else if s = 0 ∧ t = 0 then num (8 + r) (8 + u) (4 * p + 2 * q + y)
  else if s = 0 ∧ t = 1 then num (8 + r) (4 * p + 2 * q + u) (8 + y)
  else if s = 1 ∧ t = 0 then num (4 * p + 2 * q + r) (8 + u) (8 + y)
  else num (8 + r) (8 + u) (8 + y)

theorem check_roundtrip :
    (List.range 1000).all (fun n => decode (encode n) == n && encode n < 1024) = true := by
  rfl

theorem check_decode : (List.range 1024).all (fun m => decode m < 1000) = true := by
  rfl

theorem all_range {N : ℕ} {f : ℕ → Bool} (h : (List.range N).all f = true) :
    ∀ n < N, f n = true := fun n hn =>
  List.all_eq_true.1 h n (List.mem_range.2 hn)

/-- **DPD round trip** for every three-digit number. -/
theorem dpd_roundtrip : ∀ n < 1000, decode (encode n) = n := fun n hn => by
  have := all_range check_roundtrip n hn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this.1

/-- Encodings are ten-bit declets. -/
theorem encode_lt : ∀ n < 1000, encode n < 1024 := fun n hn => by
  have := all_range check_roundtrip n hn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact this.2

/-- Decodings are three-digit numbers. -/
theorem decode_lt : ∀ m < 1024, decode m < 1000 := fun m hm => by
  have := all_range check_decode m hm
  simpa using this

/-- Distinct digit triples get distinct declets. -/
theorem encode_injective {n n' : ℕ} (hn : n < 1000) (hn' : n' < 1000)
    (h : encode n = encode n') : n = n' := by
  rw [← dpd_roundtrip n hn, ← dpd_roundtrip n' hn', h]

theorem check_canonical :
    (List.range 1024).countP (fun m => encode (decode m) == m) = 1000 := by
  rfl

/-- **Exactly `1000` of the `1024` declets are canonical.** -/
theorem canonical_count :
    ((Finset.range 1024).filter (fun m => encode (decode m) = m)).card = 1000 := by
  rw [Finset.card_filter, Finset.sum_range]
  have := check_canonical
  rw [List.countP_eq_length_filter] at this
  rw [← this]
  rfl

/-- Test vectors of IEEE 754-2008, Table 3.4. -/
theorem vectors : encode 999 = 0x0FF ∧ encode 80 = 0x00A ∧ encode 5 = 0x005 ∧
    encode 99 = 0x05F ∧ encode 555 = 0x2D5 ∧ encode 888 = 0x06E := by
  decide

/-! ### `decimal64` -/

/-- Five declets for the trailing 15 digits. -/
def declets (C : ℕ) : ℕ :=
  encode (C % 1000) + encode (C / 1000 % 1000) * 1024 + encode (C / 1000000 % 1000) * 1024 ^ 2 +
    encode (C / 1000000000 % 1000) * 1024 ^ 3 + encode (C / 1000000000000 % 1000) * 1024 ^ 4

/-- Reading back the trailing digits. -/
def undeclets (T : ℕ) : ℕ :=
  decode (T % 1024) + decode (T / 1024 % 1024) * 1000 + decode (T / 1024 ^ 2 % 1024) * 1000 ^ 2 +
    decode (T / 1024 ^ 3 % 1024) * 1000 ^ 3 + decode (T / 1024 ^ 4 % 1024) * 1000 ^ 4

theorem undeclets_declets (C : ℕ) : undeclets (declets C) = C % 10 ^ 15 := by
  have h0 := encode_lt (C % 1000) (Nat.mod_lt _ (by norm_num))
  have h1 := encode_lt (C / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
  have h2 := encode_lt (C / 1000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have h3 := encode_lt (C / 1000000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have h4 := encode_lt (C / 1000000000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have r0 := dpd_roundtrip (C % 1000) (Nat.mod_lt _ (by norm_num))
  have r1 := dpd_roundtrip (C / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
  have r2 := dpd_roundtrip (C / 1000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have r3 := dpd_roundtrip (C / 1000000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have r4 := dpd_roundtrip (C / 1000000000000 % 1000) (Nat.mod_lt _ (by norm_num))
  unfold undeclets declets
  generalize encode (C % 1000) = e0 at *
  generalize encode (C / 1000 % 1000) = e1 at *
  generalize encode (C / 1000000 % 1000) = e2 at *
  generalize encode (C / 1000000000 % 1000) = e3 at *
  generalize encode (C / 1000000000000 % 1000) = e4 at *
  have k0 : (e0 + e1 * 1024 + e2 * 1024 ^ 2 + e3 * 1024 ^ 3 + e4 * 1024 ^ 4) % 1024 = e0 := by
    omega
  have k1 : (e0 + e1 * 1024 + e2 * 1024 ^ 2 + e3 * 1024 ^ 3 + e4 * 1024 ^ 4) / 1024 % 1024 = e1 := by
    omega
  have k2 : (e0 + e1 * 1024 + e2 * 1024 ^ 2 + e3 * 1024 ^ 3 + e4 * 1024 ^ 4) / 1024 ^ 2 % 1024 =
      e2 := by omega
  have k3 : (e0 + e1 * 1024 + e2 * 1024 ^ 2 + e3 * 1024 ^ 3 + e4 * 1024 ^ 4) / 1024 ^ 3 % 1024 =
      e3 := by omega
  have k4 : (e0 + e1 * 1024 + e2 * 1024 ^ 2 + e3 * 1024 ^ 3 + e4 * 1024 ^ 4) / 1024 ^ 4 % 1024 =
      e4 := by omega
  rw [k0, k1, k2, k3, k4, r0, r1, r2, r3, r4]
  omega

theorem declets_lt (C : ℕ) : declets C < 2 ^ 50 := by
  have h0 := encode_lt (C % 1000) (Nat.mod_lt _ (by norm_num))
  have h1 := encode_lt (C / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
  have h2 := encode_lt (C / 1000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have h3 := encode_lt (C / 1000000000 % 1000) (Nat.mod_lt _ (by norm_num))
  have h4 := encode_lt (C / 1000000000000 % 1000) (Nat.mod_lt _ (by norm_num))
  unfold declets
  omega

/-- The 5-bit combination field from the two exponent MSBs and the leading digit. -/
def comb (e1 d : ℕ) : ℕ := if d < 8 then e1 * 8 + d else 24 + e1 * 2 + (d - 8)

/-- **`decimal64` encoding** of `(−1)^s · C · 10^{E − 398}` (`C < 10¹⁶`, `E < 768`). -/
def encode64 (s : Bool) (C E : ℕ) : ℕ :=
  (if s then 2 ^ 63 else 0) + comb (E / 256) (C / 10 ^ 15) * 2 ^ 58 + E % 256 * 2 ^ 50 + declets C

/-- `decimal64` decoding of finite data (`none` for infinities and NaNs). -/
def decode64 (w : ℕ) : Option (Bool × ℕ × ℕ) :=
  let G := w / 2 ^ 58 % 32
  if 30 ≤ G then none else
  let e1 := if G < 24 then G / 8 else (G - 24) / 2
  let d := if G < 24 then G % 8 else 8 + G % 2
  some (decide (w / 2 ^ 63 % 2 = 1), d * 10 ^ 15 + undeclets (w % 2 ^ 50), e1 * 256 + w / 2 ^ 50 % 256)

/-- **Every finite `decimal64` datum round-trips through its 64-bit encoding.** -/
theorem decode64_encode64 (s : Bool) {C E : ℕ} (hC : C < 10 ^ 16) (hE : E < 768) :
    decode64 (encode64 s C E) = some (s, C, E) ∧ encode64 s C E < 2 ^ 64 := by
  have hT := declets_lt C
  have hU := undeclets_declets C
  have hG : comb (E / 256) (C / 10 ^ 15) < 30 := by
    unfold comb; split_ifs <;> omega
  unfold decode64 encode64
  generalize declets C = T at *
  generalize hg : comb (E / 256) (C / 10 ^ 15) = G at *
  have w1 : ((if s then 2 ^ 63 else 0) + G * 2 ^ 58 + E % 256 * 2 ^ 50 + T) / 2 ^ 58 % 32 = G := by
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  have w2 : ((if s then 2 ^ 63 else 0) + G * 2 ^ 58 + E % 256 * 2 ^ 50 + T) % 2 ^ 50 = T := by
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  have w3 : ((if s then 2 ^ 63 else 0) + G * 2 ^ 58 + E % 256 * 2 ^ 50 + T) / 2 ^ 50 % 256 =
      E % 256 := by
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  have w4 : decide (((if s then 2 ^ 63 else 0) + G * 2 ^ 58 + E % 256 * 2 ^ 50 + T) / 2 ^ 63 % 2
      = 1) = s := by
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not] <;> omega
  refine ⟨?_, ?_⟩
  · rw [w1, if_neg (by omega), w2, w3, w4, hU]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    unfold comb at hg
    split_ifs at hg with hd <;> subst hg
    · rw [if_pos (by omega), if_pos (by omega)]; constructor <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]; constructor <;> omega
  · cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega

/-- Infinity and NaN occupy the combination fields `11110` and `11111`. -/
theorem decode64_special (s : Bool) (G : ℕ) (hG : 30 ≤ G) (hG' : G < 32) (rest : ℕ)
    (hr : rest < 2 ^ 58) : decode64 ((if s then 2 ^ 63 else 0) + G * 2 ^ 58 + rest) = none := by
  unfold decode64
  have : ((if s then 2 ^ 63 else 0) + G * 2 ^ 58 + rest) / 2 ^ 58 % 32 = G := by
    cases s <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega
  rw [this, if_pos hG]

/-- The value of a finite `decimal64` datum (bias `398`). -/
noncomputable def value (s : Bool) (C E : ℕ) : ℝ :=
  (if s then -1 else 1) * C * (10 : ℝ) ^ ((E : ℤ) - 398)

/-- **Cohorts:** `C · 10^q` and `10C · 10^{q−1}` are the same number, so decimal formats have
several encodings per value (when `10C < 10¹⁶` and `E ≥ 1`). -/
theorem cohort (s : Bool) (C E : ℕ) (hE : 1 ≤ E) : value s C E = value s (10 * C) (E - 1) := by
  unfold value
  have : ((E - 1 : ℕ) : ℤ) - 398 = ((E : ℤ) - 398) - 1 := by omega
  rw [this, zpow_sub_one₀ (by norm_num : (10 : ℝ) ≠ 0)]
  push_cast
  field_simp
  ring_nf

end FormalPhys.DecimalDPD
