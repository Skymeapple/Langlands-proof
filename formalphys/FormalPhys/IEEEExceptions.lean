import FormalPhys.IEEERound

/-!
# IEEE 754 multiplication and division: overflow, signed zeros and exception flags

Extends `IEEERound.lean` (round-to-nearest-even onto a grid of spacing `u`) with the
remaining semantic ingredients of IEEE 754 for `×` and `÷`:

* values `F` are signed zeros, nonzero finite numbers, signed infinities and NaN;
* `round` rounds an exact real result with ties-to-even, **overflows** to `±∞` beyond the
  largest finite magnitude `Ω`, **underflows to a signed zero** carrying the sign of the
  exact result, and raises the `overflow` and `inexact` flags;
* `mul` and `div` implement the special-value tables, raising `invalid` (`0·∞`, `0/0`,
  `∞/∞`) and `divByZero` (`x/0`, `x ≠ 0`).

Theorems: `round_exact` (representable results are returned with no flags),
`round_error` (a finite result is within `u/2`), `round_sign` (rounding preserves sign),
`round_overflow`, `mul_comm`, `mul_sign` (the sign of every non-NaN product is the XOR of
the signs; `fin` operands are nonzero, as zeros are the signed `zero s`), NaN propagation, `zero_mul_inf`, `div_zero`, `zero_div_zero`, `inf_div_inf`,
`one_div_signed_zero` (`1/(+0) = +∞`, `1/(−0) = −∞`: signed zeros are observable) and
`fin_div_inf` (`x/∞` is a zero of the right sign).
-/

noncomputable section

namespace FormalPhys.IEEEExceptions

open FormalPhys.IEEERound

/-- IEEE values: `zero s`, `fin x` (`x ≠ 0` in results of `round`), `inf s`, `nan`;
`s = true` means negative. -/
inductive F
  | zero (s : Bool)
  | fin (x : ℝ)
  | inf (s : Bool)
  | nan

/-- The five IEEE exception flags (underflow omitted: we model gradual rounding by `u`). -/
structure Flags where
  invalid : Bool := false
  divByZero : Bool := false
  overflow : Bool := false
  inexact : Bool := false

/-- The sign bit of a non-NaN value. -/
def sgn : F → Bool
  | .zero s => s
  | .fin x => decide (x < 0)
  | .inf s => s
  | .nan => false

/-- Rounding an exact real result `x` with ties-to-even, overflow threshold `Ω`. -/
def round (u Ω x : ℝ) : F × Flags :=
  if Ω < |fl u x| then (.inf (decide (x < 0)), { overflow := true, inexact := true })
  else if fl u x = 0 then (.zero (decide (x < 0)), { inexact := decide (x ≠ 0) })
  else (.fin (fl u x), { inexact := decide (fl u x ≠ x) })

/-- IEEE multiplication. -/
def mul (u Ω : ℝ) : F → F → F × Flags
  | .nan, _ => (.nan, {})
  | _, .nan => (.nan, {})
  | .zero _, .inf _ => (.nan, { invalid := true })
  | .inf _, .zero _ => (.nan, { invalid := true })
  | .inf s, .inf t => (.inf (xor s t), {})
  | .inf s, .fin y => (.inf (xor s (decide (y < 0))), {})
  | .fin x, .inf t => (.inf (xor (decide (x < 0)) t), {})
  | .zero s, .zero t => (.zero (xor s t), {})
  | .zero s, .fin y => (.zero (xor s (decide (y < 0))), {})
  | .fin x, .zero t => (.zero (xor (decide (x < 0)) t), {})
  | .fin x, .fin y => round u Ω (x * y)

/-- IEEE division. -/
def div (u Ω : ℝ) : F → F → F × Flags
  | .nan, _ => (.nan, {})
  | _, .nan => (.nan, {})
  | .zero _, .zero _ => (.nan, { invalid := true })
  | .inf _, .inf _ => (.nan, { invalid := true })
  | .fin x, .zero t => (.inf (xor (decide (x < 0)) t), { divByZero := true })
  | .inf s, .zero t => (.inf (xor s t), {})
  | .zero s, .inf t => (.zero (xor s t), {})
  | .fin x, .inf t => (.zero (xor (decide (x < 0)) t), {})
  | .inf s, .fin y => (.inf (xor s (decide (y < 0))), {})
  | .zero s, .fin y => (.zero (xor s (decide (y < 0))), {})
  | .fin x, .fin y => round u Ω (x / y)

lemma fl_zero {u : ℝ} (hu : 0 < u) : fl u 0 = 0 := by
  simpa using fl_exact hu 0

/-- Representable results within range are returned exactly, with no flags. -/
theorem round_exact {u Ω : ℝ} (hu : 0 < u) (n : ℤ) (hn : n ≠ 0) (hΩ : |u * n| ≤ Ω) :
    round u Ω (u * n) = (.fin (u * n), {}) := by
  have hne : u * (n : ℝ) ≠ 0 := mul_ne_zero hu.ne' (by exact_mod_cast hn)
  simp [round, fl_exact hu, not_lt.2 hΩ, hne]

/-- A finite result is within half a unit of the exact value. -/
theorem round_error {u Ω x r : ℝ} (hu : 0 < u) {fl' : Flags} (h : round u Ω x = (.fin r, fl')) :
    |x - r| ≤ u / 2 := by
  unfold round at h
  split_ifs at h with h1 h2
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, F.fin.injEq] at h
    rw [← h.1]
    exact fl_error hu x

/-- Rounding preserves the sign. -/
theorem round_sign {u Ω x : ℝ} (hu : 0 < u) : sgn (round u Ω x).1 = decide (x < 0) := by
  unfold round
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [sgn, decide_eq_decide]
    constructor
    · intro hr
      by_contra hx
      have := fl_mono hu (not_lt.1 hx)
      rw [fl_zero hu] at this
      linarith
    · intro hx
      have := fl_mono hu hx.le
      rw [fl_zero hu] at this
      exact lt_of_le_of_ne this h2

/-- Overflow to a signed infinity, with the overflow flag. -/
theorem round_overflow {u Ω x : ℝ} (h : Ω < |fl u x|) :
    round u Ω x = (.inf (decide (x < 0)), { overflow := true, inexact := true }) := by
  simp [round, h]

theorem mul_comm (u Ω : ℝ) (a b : F) : mul u Ω a b = mul u Ω b a := by
  cases a <;> cases b <;> simp [mul, Bool.xor_comm, _root_.mul_comm]

theorem mul_nan (u Ω : ℝ) (a : F) : mul u Ω a .nan = (.nan, {}) ∧ mul u Ω .nan a = (.nan, {}) := by
  cases a <;> simp [mul]

theorem zero_mul_inf (u Ω : ℝ) (s t : Bool) :
    (mul u Ω (.zero s) (.inf t)).2.invalid = true := rfl

lemma decide_mul_neg {x y : ℝ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    decide (x * y < 0) = xor (decide (x < 0)) (decide (y < 0)) := by
  rcases hx0.lt_or_lt with hx | hx <;> rcases hy0.lt_or_lt with hy | hy
  · rw [decide_eq_false (not_lt.2 (mul_pos_of_neg_of_neg hx hy).le), decide_eq_true hx,
      decide_eq_true hy]; rfl
  · rw [decide_eq_true (mul_neg_of_neg_of_pos hx hy), decide_eq_true hx,
      decide_eq_false (not_lt.2 hy.le)]; rfl
  · rw [decide_eq_true (mul_neg_of_pos_of_neg hx hy), decide_eq_false (not_lt.2 hx.le),
      decide_eq_true hy]; rfl
  · rw [decide_eq_false (not_lt.2 (mul_pos hx hy).le), decide_eq_false (not_lt.2 hx.le),
      decide_eq_false (not_lt.2 hy.le)]; rfl

/-- **Sign rule**: every non-NaN product has the XOR of the signs. -/
theorem mul_sign {u Ω : ℝ} (hu : 0 < u) (a b : F) (ha : a ≠ .nan) (hb : b ≠ .nan)
    (hab : ¬ ((∃ s t, a = .zero s ∧ b = .inf t) ∨ (∃ s t, a = .inf s ∧ b = .zero t)))
    (ha0 : a ≠ .fin 0) (hb0 : b ≠ .fin 0) :
    sgn (mul u Ω a b).1 = xor (sgn a) (sgn b) := by
  cases a with
  | nan => exact absurd rfl ha
  | zero s => cases b with
    | nan => exact absurd rfl hb
    | inf t => exact absurd (Or.inl ⟨s, t, rfl, rfl⟩) hab
    | _ => rfl
  | inf s => cases b with
    | nan => exact absurd rfl hb
    | zero t => exact absurd (Or.inr ⟨s, t, rfl, rfl⟩) hab
    | _ => rfl
  | fin x => cases b with
    | nan => exact absurd rfl hb
    | fin y =>
      show sgn (round u Ω (x * y)).1 = _
      rw [round_sign hu]
      exact decide_mul_neg (fun h => ha0 (h ▸ rfl)) (fun h => hb0 (h ▸ rfl))
    | _ => rfl

theorem div_zero (u Ω x : ℝ) (t : Bool) :
    div u Ω (.fin x) (.zero t) = (.inf (xor (decide (x < 0)) t), { divByZero := true }) := rfl

theorem zero_div_zero (u Ω : ℝ) (s t : Bool) :
    div u Ω (.zero s) (.zero t) = (.nan, { invalid := true }) := rfl

theorem inf_div_inf (u Ω : ℝ) (s t : Bool) :
    div u Ω (.inf s) (.inf t) = (.nan, { invalid := true }) := rfl

/-- **Signed zeros are observable**: `1/(+0) = +∞` and `1/(−0) = −∞`. -/
theorem one_div_signed_zero (u Ω : ℝ) :
    (div u Ω (.fin 1) (.zero false)).1 = .inf false ∧
      (div u Ω (.fin 1) (.zero true)).1 = .inf true := by
  simp [div]

theorem fin_div_inf (u Ω x : ℝ) (t : Bool) :
    (div u Ω (.fin x) (.inf t)).1 = .zero (xor (decide (x < 0)) t) := rfl

end FormalPhys.IEEEExceptions
