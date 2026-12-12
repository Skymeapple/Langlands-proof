import Mathlib

/-!
# IEEE 754 bit patterns: order, gradual underflow and binary64 extremes

A binary IEEE format with precision `p` (so `p − 1` stored fraction bits) and exponent bias
`bias` encodes a non-negative finite number by a biased exponent field `E` and a fraction
field `m < M = 2^(p−1)`:

* `E = 0` (zero and **subnormals**): value `m · 2^(1 − bias − (p−1))`;
* `E ≥ 1` (**normals**): value `(M + m) · 2^(E − bias − (p−1))`.

The bit pattern, read as an unsigned integer, is `N = E·M + m`. With `val N` the value it
encodes:

* `succ_step`: `val (N+1) − val N = ulp(E) > 0`, where `ulp(E) = 2^(max(E,1) − bias − (p−1))`,
  including when the fraction field overflows into the exponent and across the
  subnormal/normal boundary (**gradual underflow**: the subnormal spacing equals the spacing
  of the smallest binade, `gradual_underflow`);
* `bits_order`: hence `val` is strictly increasing in `N`: comparing positive floats is
  comparing their bit patterns as integers;
* `binary64_extremes`: for binary64 (`p = 53`, `bias = 1023`) the smallest positive
  subnormal is `2^(−1074)`, the smallest normal is `2^(−1022)` and the largest finite value
  (`E = 2046`, `m = 2⁵² − 1`) is `(2⁵³ − 1)·2⁹⁷¹`.
-/

namespace FormalPhys.IEEEBits

variable (p bias : ℕ)

/-- `M = 2^(p−1)`, the number of fraction patterns. -/
def M : ℕ := 2 ^ (p - 1)

/-- The value of the encoding `(E, m)`. -/
noncomputable def value (E m : ℕ) : ℝ :=
  if E = 0 then (m : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - bias - (p - 1 : ℕ))
  else ((M p : ℝ) + m) * (2 : ℝ) ^ ((E : ℤ) - bias - (p - 1 : ℕ))

/-- The unit in the last place of binade `E`. -/
noncomputable def ulp (E : ℕ) : ℝ := (2 : ℝ) ^ ((max E 1 : ℕ) - (bias : ℤ) - (p - 1 : ℕ))

/-- The value encoded by the bit pattern `N = E·M + m`. -/
noncomputable def val (N : ℕ) : ℝ := value p bias (N / M p) (N % M p)

lemma M_pos : 0 < M p := by unfold M; positivity

lemma ulp_pos (E : ℕ) : 0 < ulp p bias E := by unfold ulp; positivity

/-- **One step up in the bit pattern adds one ulp** (also across binades and across the
subnormal/normal boundary). -/
theorem succ_step (N : ℕ) : val p bias (N + 1) = val p bias N + ulp p bias (N / M p) := by
  have hM := M_pos p
  obtain ⟨E, hEdef⟩ : ∃ E, N / M p = E := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, N % M p = m := ⟨_, rfl⟩
  have hm : m < M p := hmdef ▸ Nat.mod_lt _ hM
  have hN : N = E * M p + m := by
    rw [← hEdef, ← hmdef]; exact (Nat.div_add_mod' N (M p)).symm
  rw [hEdef]
  by_cases hlast : m + 1 < M p
  · -- the fraction field does not overflow
    have hE : (N + 1) / M p = E := by
      rw [hN, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hlast, add_zero]
    have hm1 : (N + 1) % M p = m + 1 := by
      rw [hN, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    simp only [val, value, ulp, hE, hm1, hEdef, hmdef]
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · simp only [h0, if_true, Nat.cast_add, Nat.cast_one, max_eq_right (Nat.zero_le 1)]; push_cast; ring
    · rw [if_neg h0.ne', if_neg h0.ne', max_eq_left h0]; push_cast; ring
  · -- the fraction field overflows into the exponent
    have hm' : m + 1 = M p := by omega
    have hE : (N + 1) / M p = E + 1 := by
      rw [hN, Nat.add_assoc, hm', show E * M p + M p = (E + 1) * M p by ring,
        Nat.mul_div_cancel _ hM]
    have hm1 : (N + 1) % M p = 0 := by
      rw [hN, Nat.add_assoc, hm', show E * M p + M p = (E + 1) * M p by ring, Nat.mul_mod_left]
    simp only [val, value, ulp, hE, hm1, hEdef, hmdef, if_neg (Nat.succ_ne_zero E), Nat.cast_zero,
      add_zero]
    have hmR : (m : ℝ) = M p - 1 := by
      have : ((m + 1 : ℕ) : ℝ) = M p := by rw [hm']
      push_cast at this; linarith
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · simp only [h0, if_true, max_eq_right (Nat.zero_le 1), hmR]
      push_cast; ring_nf
    · rw [if_neg h0.ne', max_eq_left h0, hmR]
      push_cast
      rw [show ((E : ℤ) + 1 - bias - (p - 1 : ℕ)) = ((E : ℤ) - bias - (p - 1 : ℕ)) + 1 by ring,
        zpow_add_one₀ two_ne_zero]
      ring

/-- **Gradual underflow:** the largest subnormal and the smallest normal are one subnormal
ulp apart, and the subnormal ulp equals the ulp of the smallest normal binade. -/
theorem gradual_underflow :
    value p bias 1 0 - value p bias 0 (M p - 1) = ulp p bias 0 ∧ ulp p bias 0 = ulp p bias 1 := by
  have h := succ_step p bias (M p - 1)
  have hM := M_pos p
  have e1 : M p - 1 + 1 = M p := Nat.sub_add_cancel hM
  have e2 : (M p - 1) / M p = 0 := Nat.div_eq_of_lt (by omega)
  have e3 : (M p - 1) % M p = M p - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [val, e1, Nat.div_self hM, Nat.mod_self, e2, e3] at h
  exact ⟨by linarith, by simp [ulp]⟩

/-- **Bit patterns are ordered like the values they encode.** -/
theorem bits_order : StrictMono (val p bias) := by
  apply strictMono_nat_of_lt_succ
  intro N
  rw [succ_step]
  linarith [ulp_pos p bias (N / M p)]

/-- **binary64 extremes:** smallest subnormal `2^(−1074)`, smallest normal `2^(−1022)`,
largest finite `(2⁵³ − 1)·2⁹⁷¹`. -/
theorem binary64_extremes :
    value 53 1023 0 1 = (2 : ℝ) ^ (-1074 : ℤ) ∧
    value 53 1023 1 0 = (2 : ℝ) ^ (-1022 : ℤ) ∧
    value 53 1023 2046 (2 ^ 52 - 1) = (2 ^ 53 - 1) * (2 : ℝ) ^ (971 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [value]
  · simp only [value, M, if_neg one_ne_zero]
    norm_num
  · simp only [value, M, if_neg (by norm_num : (2046 : ℕ) ≠ 0)]
    norm_num

end FormalPhys.IEEEBits
