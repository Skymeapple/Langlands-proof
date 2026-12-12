import Mathlib

/-!
# IEEE 754 round-to-nearest, ties-to-even, and special values

The default IEEE 754 rounding mode rounds to the nearest representable number and breaks ties
towards an even significand. At the level of integer significands it is `rne : ℝ → ℤ`:

* `rne_error`: `|x − rne x| ≤ 1/2`, so `rne x` is a nearest integer (`rne_nearest`);
* `rne_tie`: at an exact tie the result is even;
* `rne_int`: integers are fixed;
* `rne_mono`: rounding is monotone.

Scaling by a power-of-two unit `u` gives the floating rounding `fl u x = u · rne (x / u)` with
`|x − fl u x| ≤ u / 2` (`fl_error`) and `fl u (u · n) = u · n` (`fl_exact`).

The special values are modelled by `Val`: finite numbers, `±∞` and `NaN`. `add` follows the
IEEE rules: `NaN` propagates (`add_nan_left`, `add_nan_right`), `∞ + (−∞) = NaN`
(`inf_sub_inf`), an infinity absorbs finite numbers (`add_inf`), finite sums are rounded, and
addition is commutative in every case (`add_comm`).
-/

noncomputable section

namespace FormalPhys.IEEERound

/-- Round to the nearest integer, ties to even. -/
def rne (x : ℝ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
  else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

lemma rne_cases (x : ℝ) : rne x = ⌊x⌋ ∨ rne x = ⌊x⌋ + 1 := by
  unfold rne; split_ifs <;> simp

theorem rne_error (x : ℝ) : |x - rne x| ≤ 1 / 2 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  unfold rne
  split_ifs with ha hb hc <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- `rne x` is a nearest integer to `x`. -/
theorem rne_nearest (x : ℝ) (m : ℤ) : |x - rne x| ≤ |x - m| := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rcases le_or_lt m ⌊x⌋ with hm | hm
  · have hm' : (m : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hm
    unfold rne
    split_ifs with ha hb hc <;> push_cast <;>
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - m)] <;>
      first
      | (rw [abs_of_nonneg (by linarith)]; linarith)
      | (rw [abs_le]; constructor <;> linarith)
  · have hm' : (⌊x⌋ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    unfold rne
    split_ifs with ha hb hc <;> push_cast <;>
      rw [abs_of_neg (by linarith : x - (m : ℝ) < 0)] <;>
      first
      | (rw [abs_of_nonneg (by linarith)]; linarith)
      | (rw [abs_le]; constructor <;> linarith)

/-- At an exact tie, the result is even. -/
theorem rne_tie (x : ℝ) (h : x - ⌊x⌋ = 1 / 2) : Even (rne x) := by
  unfold rne
  rw [if_neg (by linarith), if_neg (by linarith)]
  split_ifs with he
  · exact he
  · rw [Int.not_even_iff_odd] at he
    exact he.add_odd odd_one

/-- Integers are represented exactly. -/
theorem rne_int (n : ℤ) : rne n = n := by
  unfold rne; simp

/-- Rounding is monotone. -/
theorem rne_mono {x y : ℝ} (hxy : x ≤ y) : rne x ≤ rne y := by
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  rcases hf.lt_or_eq with hlt | heq
  · rcases rne_cases x with hx | hx <;> rcases rne_cases y with hy | hy <;> omega
  · have hx1 := Int.floor_le x
    have hy1 := Int.floor_le y
    have hfr : x - ⌊x⌋ ≤ y - ⌊y⌋ := by rw [heq]; linarith
    unfold rne
    rw [heq] at *
    split_ifs <;> first | omega | (exfalso; linarith)

/-- Floating rounding with unit in the last place `u`. -/
def fl (u x : ℝ) : ℝ := u * rne (x / u)

theorem fl_error {u : ℝ} (hu : 0 < u) (x : ℝ) : |x - fl u x| ≤ u / 2 := by
  have := rne_error (x / u)
  have e : x - fl u x = u * (x / u - rne (x / u)) := by
    unfold fl; field_simp
  rw [e, abs_mul, abs_of_pos hu]
  calc u * |x / u - rne (x / u)| ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left this hu.le
    _ = u / 2 := by ring

theorem fl_exact {u : ℝ} (hu : 0 < u) (n : ℤ) : fl u (u * n) = u * n := by
  unfold fl; rw [mul_div_cancel_left₀ _ hu.ne', rne_int]

theorem fl_mono {u : ℝ} (hu : 0 < u) {x y : ℝ} (h : x ≤ y) : fl u x ≤ fl u y := by
  unfold fl
  have := rne_mono (div_le_div_of_nonneg_right h hu.le)
  have : (rne (x / u) : ℝ) ≤ rne (y / u) := by exact_mod_cast this
  exact mul_le_mul_of_nonneg_left this hu.le

/-- IEEE values: finite numbers, signed infinities and NaN. -/
inductive Val
  | fin (x : ℝ)
  | posInf
  | negInf
  | nan

open Val

/-- IEEE addition with rounding unit `u` (overflow is not modelled: finite sums stay finite). -/
def add (u : ℝ) : Val → Val → Val
  | nan, _ => nan
  | _, nan => nan
  | posInf, negInf => nan
  | negInf, posInf => nan
  | posInf, _ => posInf
  | _, posInf => posInf
  | negInf, _ => negInf
  | _, negInf => negInf
  | fin x, fin y => fin (fl u (x + y))

theorem add_nan_left (u : ℝ) (v : Val) : add u nan v = nan := by cases v <;> rfl
theorem add_nan_right (u : ℝ) (v : Val) : add u v nan = nan := by cases v <;> rfl
theorem inf_sub_inf (u : ℝ) : add u posInf negInf = nan := rfl
theorem add_inf (u x : ℝ) : add u (fin x) posInf = posInf ∧ add u (fin x) negInf = negInf :=
  ⟨rfl, rfl⟩

/-- IEEE addition is commutative, including all special cases. -/
theorem add_comm (u : ℝ) (v w : Val) : add u v w = add u w v := by
  cases v <;> cases w <;> simp [add, _root_.add_comm]

/-- A finite IEEE sum is the correctly rounded exact sum. -/
theorem add_fin {u : ℝ} (hu : 0 < u) (x y : ℝ) :
    ∃ z, add u (fin x) (fin y) = fin z ∧ |x + y - z| ≤ u / 2 :=
  ⟨_, rfl, fl_error hu _⟩

end FormalPhys.IEEERound
