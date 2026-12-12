import Mathlib

/-!
# A 2-D Chern insulator: the Qi–Wu–Zhang model

`H(k) = sin kₓ σₓ + sin k_y σ_y + (m + cos kₓ + cos k_y) σ_z = d(k)·σ`.

* `H(k)² = |d(k)|² · 1` (`H_sq`). So the two bands are `±|d(k)|` (`band_eigen`), and the
  spectrum is gapped exactly where `d(k) ≠ 0`.
* **Gap closing:** `d(k) = 0` for some `k` in the Brillouin zone iff `m ∈ {−2, 0, 2}`
  (`gap_closes_iff`). These are the only values at which the Chern number (an integer,
  `LatticeChern.lean`) can change: the topological phase boundaries `|m| = 2` and `m = 0`.
  The closings happen at the Dirac points `(0,0)`, `(π,π)` and `(0,π), (π,0)` respectively
  (`dirac_points`).
-/

open Real Matrix

set_option linter.unnecessarySeqFocus false

namespace FormalPhys.QWZ

/-- `d(k)`. -/
noncomputable def d (m kx ky : ℝ) : Fin 3 → ℝ := ![sin kx, sin ky, m + cos kx + cos ky]

noncomputable def H (m kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(d m kx ky 2 : ℂ), (d m kx ky 0 : ℂ) - Complex.I * d m kx ky 1;
     (d m kx ky 0 : ℂ) + Complex.I * d m kx ky 1, -(d m kx ky 2 : ℂ)]

noncomputable def dsq (m kx ky : ℝ) : ℝ := d m kx ky 0 ^ 2 + d m kx ky 1 ^ 2 + d m kx ky 2 ^ 2

/-- `H(k)² = |d(k)|²`. -/
theorem H_sq (m kx ky : ℝ) : H m kx ky * H m kx ky = (dsq m kx ky : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, dsq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Each band energy `E` with `E² = |d|²` is `±|d|`: the bands are `±√(dsq)`. -/
theorem band_eigen (m kx ky E : ℝ) (hE : E ^ 2 = dsq m kx ky) :
    E = Real.sqrt (dsq m kx ky) ∨ E = -Real.sqrt (dsq m kx ky) := by
  have h0 : 0 ≤ dsq m kx ky := by unfold dsq; positivity
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hE, Real.sq_sqrt h0])

theorem dsq_zero_iff (m kx ky : ℝ) :
    dsq m kx ky = 0 ↔ sin kx = 0 ∧ sin ky = 0 ∧ m + cos kx + cos ky = 0 := by
  simp only [dsq, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (sin kx), sq_nonneg (sin ky),
      sq_nonneg (m + cos kx + cos ky)]
  · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]; ring

theorem cos_of_sin_zero (k : ℝ) (h : sin k = 0) : cos k = 1 ∨ cos k = -1 := by
  have := sin_sq_add_cos_sq k
  rw [h] at this
  have h2 : cos k ^ 2 = 1 ^ 2 := by linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h2

/-- **Gap closing iff `m ∈ {−2, 0, 2}`.** -/
theorem gap_closes_iff (m : ℝ) :
    (∃ kx ky, dsq m kx ky = 0) ↔ m = -2 ∨ m = 0 ∨ m = 2 := by
  constructor
  · rintro ⟨kx, ky, h⟩
    obtain ⟨h1, h2, h3⟩ := (dsq_zero_iff m kx ky).mp h
    rcases cos_of_sin_zero kx h1 with c1 | c1 <;> rcases cos_of_sin_zero ky h2 with c2 | c2 <;>
      rw [c1, c2] at h3
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · right; right; linarith
  · rintro (h | h | h)
    · exact ⟨0, 0, (dsq_zero_iff _ _ _).mpr ⟨sin_zero, sin_zero, by rw [h, cos_zero]; ring⟩⟩
    · exact ⟨0, π, (dsq_zero_iff _ _ _).mpr ⟨sin_zero, sin_pi, by rw [h, cos_zero, cos_pi]; ring⟩⟩
    · exact ⟨π, π, (dsq_zero_iff _ _ _).mpr ⟨sin_pi, sin_pi, by rw [h, cos_pi]; ring⟩⟩

/-- The Dirac points where the gap closes. -/
theorem dirac_points :
    dsq (-2) 0 0 = 0 ∧ dsq 0 0 π = 0 ∧ dsq 0 π 0 = 0 ∧ dsq 2 π π = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dsq_zero_iff] <;> simp <;> norm_num

end FormalPhys.QWZ
