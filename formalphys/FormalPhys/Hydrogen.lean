import Mathlib

/-!
# The hydrogen atom (atomic units `ħ = m = e = 1`)

With `u(r) = r R(r)` the radial Schrödinger equation for angular momentum `l` is
`−½ u'' + l(l+1)/(2r²) u − u/r = E u`.

* For **every** principal quantum number `n = m + 1` the state `u = rⁿ e^{−r/n}` with
  `l = n − 1` solves it with energy `Eₙ = −1/(2n²)`: the Bohr spectrum. Both derivatives
  are proved by `HasDerivAt`.
* The `2s` state `u = r(1 − r/2) e^{−r/2}` (`l = 0`) has the same energy `−1/8` as `2p`
  (`l = 1`): the accidental `l`-degeneracy of hydrogen.
* Spectral lines: `E_n − E_k = ½(1/k² − 1/n²) > 0` for `k < n` (Rydberg formula).
-/

open Real

noncomputable section

namespace FormalPhys.Hydrogen

/-- Radial function `u = r^{m+1} e^{−r/(m+1)}` of the state `n = m+1`, `l = m`. -/
def u (m : ℕ) (r : ℝ) : ℝ := r ^ (m + 1) * exp (-r / (m + 1))

/-- `g` with `u' = r^m g`. -/
def g (m : ℕ) (r : ℝ) : ℝ := exp (-r / (m + 1)) * ((m + 1) - r / (m + 1))

/-- `g'`. -/
def g' (m : ℕ) (r : ℝ) : ℝ := -(exp (-r / (m + 1)) / (m + 1)) * ((m + 1) - r / (m + 1) + 1)

theorem hasDerivAt_exp_lin (m : ℕ) (r : ℝ) :
    HasDerivAt (fun r => exp (-r / ((m : ℝ) + 1))) (-(exp (-r / (m + 1)) / (m + 1))) r := by
  have := ((hasDerivAt_id r).neg.div_const ((m : ℝ) + 1)).exp
  convert this using 1; simp only [id]; ring

theorem u_deriv (m : ℕ) (r : ℝ) : HasDerivAt (u m) (r ^ m * g m r) r := by
  have := (hasDerivAt_pow (m + 1) r).mul (hasDerivAt_exp_lin m r)
  unfold u g
  convert this using 1
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp; ring

theorem g_deriv (m : ℕ) (r : ℝ) : HasDerivAt (g m) (g' m r) r := by
  have h2 : HasDerivAt (fun r => ((m : ℝ) + 1) - r / (m + 1)) (-(1 / ((m : ℝ) + 1))) r := by
    have := ((hasDerivAt_id r).div_const ((m : ℝ) + 1)).const_sub ((m : ℝ) + 1)
    convert this using 1
  have := (hasDerivAt_exp_lin m r).mul h2
  unfold g g'
  convert this using 1
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- `u'' = m r^{m−1} g + r^m g'`. -/
theorem u_second_deriv (m : ℕ) (r : ℝ) :
    HasDerivAt (fun r => r ^ m * g m r) (m * r ^ (m - 1) * g m r + r ^ m * g' m r) r := by
  have := (hasDerivAt_pow m r).mul (g_deriv m r)
  convert this using 1

/-- **Bohr spectrum**: `u = rⁿ e^{−r/n}`, `l = n − 1`, solves the radial equation with
`Eₙ = −1/(2n²)`, for every `n ≥ 1`. -/
theorem bohr_level (m : ℕ) (r : ℝ) (hr : r ≠ 0) :
    -(1 / 2) * (m * r ^ (m - 1) * g m r + r ^ m * g' m r)
      + (m : ℝ) * (m + 1) / (2 * r ^ 2) * u m r - u m r / r
      = -(1 / (2 * ((m : ℝ) + 1) ^ 2)) * u m r := by
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold u g g'
  cases m with
  | zero => simp; field_simp; ring
  | succ k =>
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Ground state: `n = 1`, `E₁ = −1/2` hartree (−13.6 eV). -/
theorem ground_state_energy : -(1 / (2 * ((0 : ℕ) + 1 : ℝ) ^ 2)) = -1 / 2 := by norm_num

/-- The `2s` state `u = r(1 − r/2)e^{−r/2}` (`l = 0`) has energy `−1/8`, equal to `2p`. -/
theorem two_s_state (r : ℝ) (hr : r ≠ 0) :
    let e := exp (-r / 2)
    let u2s := r * (1 - r / 2) * e
    let d1 := (1 - r) * e - r * (1 - r / 2) * e / 2
    let d2 := -e - (1 - r) * e / 2 - ((1 - r) * e - r * (1 - r / 2) * e / 2) / 2
    HasDerivAt (fun r => r * (1 - r / 2) * exp (-r / 2)) d1 r ∧
    HasDerivAt (fun r => (1 - r) * exp (-r / 2) - r * (1 - r / 2) * exp (-r / 2) / 2) d2 r ∧
    -(1 / 2) * d2 - u2s / r = -(1 / 8) * u2s := by
  intro e u2s d1 d2
  have he : HasDerivAt (fun r => exp (-r / 2)) (-(exp (-r / 2) / 2)) r := by
    have := ((hasDerivAt_id r).neg.div_const 2).exp
    convert this using 1; simp; ring
  have hq : HasDerivAt (fun r => r * (1 - r / 2)) (1 - r) r := by
    have := (hasDerivAt_id r).mul (((hasDerivAt_id r).div_const 2).const_sub 1)
    convert this using 1; simp; ring
  have hl : HasDerivAt (fun r => (1 - r)) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · have := hq.mul he
    convert this using 1; simp only [d1, e]; ring
  · have := (hl.mul he).sub ((hq.mul he).div_const 2)
    convert this using 1; simp only [d2, e]; ring
  · simp only [d2, u2s, e]; field_simp; ring

/-- **Rydberg formula**: a transition `n → k` (`k < n`) emits energy
`½(1/k² − 1/n²) > 0`. -/
theorem rydberg (k n : ℕ) (hk : 0 < k) (hkn : k < n) :
    -(1 / (2 * (n : ℝ) ^ 2)) - -(1 / (2 * (k : ℝ) ^ 2)) = (1 / 2) * (1 / k ^ 2 - 1 / n ^ 2) ∧
    0 < (1 / 2 : ℝ) * (1 / k ^ 2 - 1 / n ^ 2) := by
  refine ⟨by ring, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have : 1 / (n : ℝ) ^ 2 < 1 / (k : ℝ) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

end FormalPhys.Hydrogen
