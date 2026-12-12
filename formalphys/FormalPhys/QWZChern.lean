import FormalPhys.QWZ

/-!
# QWZ Chern numbers from the degree of `d̂`

For a two-band Hamiltonian `H(k) = d(k)·σ` the Chern number of the lower band is the
degree of the map `d̂ = d/|d| : T² → S²`. A degree can be computed at any regular
value by counting preimages with orientation signs. At the north pole `(0,0,1)` the
preimages are the points with `d_x = d_y = 0` and `d_z > 0`, each counted with the sign of
the Jacobian `det ∂(d_x, d_y)/∂(k_x, k_y)`.

* `zeros_iff`: on the Brillouin zone `[0, 2π)²`, `d_x = d_y = 0` exactly at the four
  points `{0, π}²`;
* `jacobian`: the Jacobian there is `cos k_x cos k_y = ±1`, so every preimage is regular;
* `chern_topological_pos`, `chern_topological_neg`, `chern_trivial`: the count gives
  `C = −1` for `0 < m < 2`, `C = +1` for `−2 < m < 0` and `C = 0` for `|m| > 2`;
* `north_eq_south`: counting at the south pole gives the same integer, as the degree's
  independence of the regular value requires.

What is not formalized here is the identification of this degree with the Brillouin-zone
integral of the Berry curvature, which needs integration on `T²` and degree theory.
-/

namespace FormalPhys.QWZChern

open Real FormalPhys.QWZ

/-- The two zeros of `sin` in `[0, 2π)`. -/
noncomputable def pt (s : Fin 2) : ℝ := if s = 0 then 0 else π

lemma sin_zero_iff (k : ℝ) (h0 : 0 ≤ k) (h1 : k < 2 * π) :
    sin k = 0 ↔ ∃ s : Fin 2, k = pt s := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    have hn0 : (0 : ℝ) ≤ n := by
      by_contra hc; push_neg at hc
      have : (n : ℝ) * π < 0 := mul_neg_of_neg_of_pos hc pi_pos
      linarith
    have hn1 : (n : ℝ) < 2 := by
      by_contra hc; push_neg at hc
      have : 2 * π ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right hc pi_pos.le
      linarith
    have hn0' : 0 ≤ n := by exact_mod_cast hn0
    have hn1' : n < 2 := by exact_mod_cast hn1
    interval_cases n
    · exact ⟨0, by simp [pt, ← hn]⟩
    · exact ⟨1, by simp [pt, ← hn]⟩
  · rintro ⟨s, rfl⟩
    fin_cases s <;> simp [pt]

/-- **The zeros of `(d_x, d_y)` on the Brillouin zone** are the four points `{0, π}²`. -/
theorem zeros_iff (m kx ky : ℝ) (hx : 0 ≤ kx ∧ kx < 2 * π) (hy : 0 ≤ ky ∧ ky < 2 * π) :
    (d m kx ky 0 = 0 ∧ d m kx ky 1 = 0) ↔ ∃ s t : Fin 2, kx = pt s ∧ ky = pt t := by
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [sin_zero_iff kx hx.1 hx.2, sin_zero_iff ky hy.1 hy.2]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩; exact ⟨s, t, hs, ht⟩
  · rintro ⟨s, t, hs, ht⟩; exact ⟨⟨s, hs⟩, ⟨t, ht⟩⟩

/-- The partial derivatives of `(d_x, d_y)`: the Jacobian matrix is
`diag(cos k_x, cos k_y)`, so its determinant is `cos k_x cos k_y`. -/
theorem jacobian (m kx ky : ℝ) :
    HasDerivAt (fun x => d m x ky 0) (cos kx) kx ∧
    HasDerivAt (fun y => d m kx y 0) 0 ky ∧
    HasDerivAt (fun x => d m x ky 1) 0 kx ∧
    HasDerivAt (fun y => d m kx y 1) (cos ky) ky := by
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact ⟨hasDerivAt_sin kx, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_sin ky⟩

/-- The Jacobian determinant at a preimage. -/
noncomputable def jac (s t : Fin 2) : ℝ := cos (pt s) * cos (pt t)

/-- Every preimage is a regular point: the Jacobian is `±1`. -/
theorem jac_regular (s t : Fin 2) : jac s t = 1 ∨ jac s t = -1 := by
  fin_cases s <;> fin_cases t <;> simp [jac, pt]

/-- The signed count of preimages of the north pole. -/
noncomputable def chern (m : ℝ) : ℝ :=
  ∑ s : Fin 2, ∑ t : Fin 2, if 0 < d m (pt s) (pt t) 2 then jac s t else 0

/-- The signed count of preimages of the south pole (the orientation of the chart at the
south pole is reversed, hence the sign). -/
noncomputable def chernSouth (m : ℝ) : ℝ :=
  ∑ s : Fin 2, ∑ t : Fin 2, if d m (pt s) (pt t) 2 < 0 then -jac s t else 0

lemma chern_eq (m : ℝ) : chern m =
    (if 0 < m + 2 then 1 else 0) + (if 0 < m then -1 else 0) +
    ((if 0 < m then -1 else 0) + (if 0 < m - 2 then 1 else 0)) := by
  simp only [chern, Fin.sum_univ_two, jac, pt, d, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  norm_num
  ring_nf

lemma chernSouth_eq (m : ℝ) : chernSouth m =
    (if m + 2 < 0 then -1 else 0) + (if m < 0 then 1 else 0) +
    ((if m < 0 then 1 else 0) + (if m - 2 < 0 then -1 else 0)) := by
  simp only [chernSouth, Fin.sum_univ_two, jac, pt, d, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  norm_num
  ring_nf

/-- `C = −1` for `0 < m < 2`. -/
theorem chern_topological_pos (m : ℝ) (h0 : 0 < m) (h2 : m < 2) : chern m = -1 := by
  rw [chern_eq]
  rw [if_pos (by linarith), if_pos h0, if_neg (by linarith)]; norm_num

/-- `C = +1` for `−2 < m < 0`. -/
theorem chern_topological_neg (m : ℝ) (h0 : -2 < m) (h2 : m < 0) : chern m = 1 := by
  rw [chern_eq]
  rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num

/-- `C = 0` for `|m| > 2`. -/
theorem chern_trivial (m : ℝ) (h : 2 < |m|) : chern m = 0 := by
  rw [chern_eq]
  rcases lt_abs.mp h with h | h
  · rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]; norm_num
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num

/-- **Independence of the regular value**: away from the gap closings the north- and
south-pole counts agree. -/
theorem north_eq_south (m : ℝ) (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) :
    chern m = chernSouth m := by
  rw [chern_eq, chernSouth_eq]
  rcases lt_or_gt_of_ne h1 with a | a
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]; norm_num
  rcases lt_or_gt_of_ne h2 with b | b
  · rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_pos (by linarith), if_pos (by linarith)]; norm_num
  rcases lt_or_gt_of_ne h3 with c | c
  · rw [if_pos (by linarith), if_pos (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]; norm_num
  · rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
      if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num

end FormalPhys.QWZChern
