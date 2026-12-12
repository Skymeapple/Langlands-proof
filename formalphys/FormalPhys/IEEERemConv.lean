import FormalPhys.IEEESqrtFma

/-!
# IEEE 754 remainder and conversion to integers

* `rem x y = x − n·y` with `n = rne(x/y)` the nearest integer, ties to even (IEEE
  `remainder`). `rem_bound`: `|rem x y| ≤ |y|/2`; `rem_exact`: if `x` and `y` are on the
  grid `uℤ` so is the remainder, hence it is **always computed exactly**
  (`rem_ieee` returns it with no flags); `rem_inf`, `rem_zero`: `x rem 0` and `∞ rem y`
  are NaN with `invalid`, and `x rem ∞ = x`.
* `toInt x = rne x` with an `invalid` flag beyond the integer range `[−M, M]`
  (`toInt_range`, `toInt_error`, `toInt_int`), and NaN/∞ inputs are invalid.
-/

noncomputable section

namespace FormalPhys.IEEERemConv

open FormalPhys.IEEERound FormalPhys.IEEEExceptions

/-- The exact IEEE remainder. -/
def rem (x y : ℝ) : ℝ := x - rne (x / y) * y

/-- `|x rem y| ≤ |y|/2`. -/
theorem rem_bound (x : ℝ) {y : ℝ} (hy : y ≠ 0) : |rem x y| ≤ |y| / 2 := by
  have h := rne_error (x / y)
  have : rem x y = (x / y - rne (x / y)) * y := by
    unfold rem; field_simp; ring
  rw [this, abs_mul]
  calc |x / y - rne (x / y)| * |y| ≤ 1 / 2 * |y| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg y)
    _ = |y| / 2 := by ring

/-- The remainder of grid points is a grid point. -/
theorem rem_exact (u : ℝ) (a b : ℤ) :
    ∃ k : ℤ, rem (u * a) (u * b) = u * k :=
  ⟨a - rne (u * a / (u * b)) * b, by unfold rem; push_cast; ring⟩

/-- IEEE `remainder` on values. -/
def remIEEE (u Ω : ℝ) : F → F → F × Flags
  | .nan, _ => (.nan, {})
  | _, .nan => (.nan, {})
  | .inf _, _ => (.nan, { invalid := true })
  | _, .zero _ => (.nan, { invalid := true })
  | a, .inf _ => (a, {})
  | .zero s, .fin _ => (.zero s, {})
  | .fin x, .fin y => round u Ω (rem x y)

/-- **The remainder is exact**: on grid inputs it is returned with no flags. -/
theorem rem_ieee {u Ω : ℝ} (hu : 0 < u) (a b : ℤ) {k : ℤ} (hk : rem (u * a) (u * b) = u * k)
    (hk0 : k ≠ 0) (hΩ : |u * k| ≤ Ω) :
    remIEEE u Ω (.fin (u * a)) (.fin (u * b)) = (.fin (rem (u * a) (u * b)), {}) := by
  show round u Ω (rem (u * a) (u * b)) = _
  rw [hk]; exact round_exact hu k hk0 hΩ

theorem rem_inf (u Ω : ℝ) (s : Bool) (b : F) (hb : b ≠ .nan) :
    (remIEEE u Ω (.inf s) b).2.invalid = true := by
  cases b <;> simp_all [remIEEE]

theorem rem_zero (u Ω x : ℝ) (t : Bool) :
    remIEEE u Ω (.fin x) (.zero t) = (.nan, { invalid := true }) := rfl

theorem rem_by_inf (u Ω x : ℝ) (t : Bool) :
    remIEEE u Ω (.fin x) (.inf t) = (.fin x, {}) := rfl

/-- Conversion to an integer format with range `[−M, M]`: `none` means NaN/invalid. -/
def toInt (M : ℤ) : F → Option ℤ × Flags
  | .zero _ => (some 0, {})
  | .fin x => if |rne x| ≤ M then (some (rne x), { inexact := decide ((rne x : ℝ) ≠ x) })
      else (none, { invalid := true })
  | _ => (none, { invalid := true })

theorem toInt_range (M : ℤ) (x : ℝ) {n : ℤ} {fl' : Flags} (h : toInt M (.fin x) = (some n, fl')) :
    |n| ≤ M := by
  dsimp only [toInt] at h
  split_ifs at h with hM
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]; exact hM
  · simp at h

theorem toInt_error (M : ℤ) (x : ℝ) {n : ℤ} {fl' : Flags}
    (h : toInt M (.fin x) = (some n, fl')) : |x - n| ≤ 1 / 2 := by
  dsimp only [toInt] at h
  split_ifs at h with hM
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]; exact rne_error x
  · simp at h

theorem toInt_int (M n : ℤ) (hn : |n| ≤ M) : toInt M (.fin n) = (some n, {}) := by
  simp [toInt, rne_int, hn]

theorem toInt_nan (M : ℤ) : toInt M .nan = (none, { invalid := true }) := rfl
theorem toInt_inf (M : ℤ) (s : Bool) : toInt M (.inf s) = (none, { invalid := true }) := rfl

end FormalPhys.IEEERemConv
