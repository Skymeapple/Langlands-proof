import FormalPhys.IEEEExceptions

/-!
# IEEE 754 square root and fused multiply–add

* `sqrt`: `√(−0) = −0`, `√(+∞) = +∞`, `√x` of a negative number or `−∞` is NaN with the
  `invalid` flag, and positive finite inputs are correctly rounded.
  `sqrt_error`: a finite result is within `u/2` of `√x`; `sqrt_exact`: perfect squares
  on the grid are returned exactly; `sqrt_neg`, `sqrt_neg_zero`, `sqrt_inf`.
* `fma x y z = round(x·y + z)` with a **single** rounding.
  `fma_error`: within `u/2` of the exact `xy + z`, whereas the unfused
  `fl(fl(xy) + z)` is only guaranteed within `u` (`unfused_error`).
  `fma_exact_residual`: the classical error-free transformation — the rounding error of a
  product is recovered exactly, `fma(x, y, −fl(xy)) = xy − fl(xy)`, whenever that
  residual is on the grid.
-/

noncomputable section

namespace FormalPhys.IEEESqrtFma

open FormalPhys.IEEERound FormalPhys.IEEEExceptions

/-- IEEE square root. -/
def sqrt (u Ω : ℝ) : F → F × Flags
  | .nan => (.nan, {})
  | .zero s => (.zero s, {})
  | .inf false => (.inf false, {})
  | .inf true => (.nan, { invalid := true })
  | .fin x => if x < 0 then (.nan, { invalid := true }) else round u Ω (Real.sqrt x)

theorem sqrt_neg_zero (u Ω : ℝ) : sqrt u Ω (.zero true) = (.zero true, {}) := rfl
theorem sqrt_inf (u Ω : ℝ) : sqrt u Ω (.inf false) = (.inf false, {}) := rfl
theorem sqrt_neg_inf (u Ω : ℝ) : sqrt u Ω (.inf true) = (.nan, { invalid := true }) := rfl

theorem sqrt_neg (u Ω : ℝ) {x : ℝ} (hx : x < 0) :
    sqrt u Ω (.fin x) = (.nan, { invalid := true }) := by
  simp [sqrt, hx]

/-- A finite square root is correctly rounded: within `u/2` of `√x`. -/
theorem sqrt_error {u Ω x r : ℝ} (hu : 0 < u) {fl' : Flags}
    (h : sqrt u Ω (.fin x) = (.fin r, fl')) : |Real.sqrt x - r| ≤ u / 2 := by
  change (if x < 0 then ((F.nan, { invalid := true }) : F × Flags) else round u Ω (Real.sqrt x))
    = _ at h
  split_ifs at h with hx
  · simp at h
  · exact round_error hu h

/-- Squares of grid points are returned exactly with no flags. -/
theorem sqrt_exact {u Ω : ℝ} (hu : 0 < u) (n : ℤ) (hn : 0 < n) (hΩ : u * n ≤ Ω) :
    sqrt u Ω (.fin ((u * n) ^ 2)) = (.fin (u * n), {}) := by
  have hpos : 0 < u * (n : ℝ) := mul_pos hu (by exact_mod_cast hn)
  simp only [sqrt, not_lt.2 (sq_nonneg _), if_false, Real.sqrt_sq hpos.le]
  exact round_exact hu n hn.ne' (by rwa [abs_of_pos hpos])

/-- Fused multiply–add on finite operands: one rounding of `xy + z`. -/
def fma (u Ω x y z : ℝ) : F × Flags := round u Ω (x * y + z)

/-- **Single rounding**: the FMA is within `u/2` of the exact `xy + z`. -/
theorem fma_error {u Ω x y z r : ℝ} (hu : 0 < u) {fl' : Flags}
    (h : fma u Ω x y z = (.fin r, fl')) : |x * y + z - r| ≤ u / 2 :=
  round_error hu h

/-- The unfused computation only guarantees an error `u`. -/
theorem unfused_error {u : ℝ} (hu : 0 < u) (x y z : ℝ) :
    |x * y + z - fl u (fl u (x * y) + z)| ≤ u := by
  have h1 := fl_error hu (x * y)
  have h2 := fl_error hu (fl u (x * y) + z)
  calc |x * y + z - fl u (fl u (x * y) + z)|
      = |(x * y - fl u (x * y)) + (fl u (x * y) + z - fl u (fl u (x * y) + z))| := by ring_nf
    _ ≤ |x * y - fl u (x * y)| + |fl u (x * y) + z - fl u (fl u (x * y) + z)| := abs_add _ _
    _ ≤ u / 2 + u / 2 := add_le_add h1 h2
    _ = u := by ring

/-- **Error-free transformation of a product**: when the residual `xy − fl(xy)` is a
nonzero in-range grid point, `fma(x, y, −fl(xy))` returns it exactly with no flags. -/
theorem fma_exact_residual {u Ω x y : ℝ} (hu : 0 < u) (n : ℤ) (hn : n ≠ 0)
    (hres : x * y - fl u (x * y) = u * n) (hΩ : |u * n| ≤ Ω) :
    fma u Ω x y (-fl u (x * y)) = (.fin (x * y - fl u (x * y)), {}) := by
  rw [fma, ← sub_eq_add_neg, hres]
  exact round_exact hu n hn hΩ

end FormalPhys.IEEESqrtFma
