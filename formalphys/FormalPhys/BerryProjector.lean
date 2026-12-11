import Mathlib

/-!
# Berry curvature of a two-band model as a solid-angle density

For a two-band Bloch Hamiltonian `H(k) = d(k)·σ`, the lower-band projector is
`P = (1 − n·σ)/2` with `n = d/|d|`. The Berry curvature in projector form is
`F = i Tr(P [∂ₓP, ∂ᵧP])`.

* `σ`, `pauli_comm`: `[a·σ, b·σ] = 2i (a × b)·σ`;
* `pauli_trace`: `Tr((u·σ)(v·σ)) = 2 u·v`, `Tr(v·σ) = 0`;
* `curvature_algebra`: with `∂ₓP = −(a·σ)/2`, `∂ᵧP = −(b·σ)/2`,
  **`i Tr(P [∂ₓP, ∂ᵧP]) = ½ n·(a × b)`**;
* `hasDerivAt_P`: if `n` has derivative `a` along a direction, `P ∘ n` has derivative
  `−(a·σ)/2`;
* `berry_curvature`: **the Berry curvature of every two-band model is
  `F = ½ n·(∂ₓn × ∂ᵧn)`**, half the pulled-back area form of the unit sphere, so
  `(1/2π)∫F = (1/4π)∫ n·(∂ₓn × ∂ᵧn)`: the Chern number is the (signed, solid-angle) degree
  of `n : T² → S²` (computed for the QWZ model in `QWZChern.lean`).
-/

open Matrix Complex

namespace FormalPhys.BerryProjector

/-- `v·σ` for `v ∈ ℝ³`. -/
noncomputable def σ (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 2 : ℂ), v 0 - I * v 1; v 0 + I * v 1, -(v 2 : ℂ)]

/-- The lower-band projector. -/
noncomputable def P (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - σ n)

/-- Cross product components. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Dot product. -/
def dot (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem pauli_comm (a b : Fin 3 → ℝ) :
    σ a * σ b - σ b * σ a = (2 * I) • σ (cross a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σ, cross, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

theorem pauli_trace (u v : Fin 3 → ℝ) : trace (σ u * σ v) = 2 * (dot u v : ℂ) := by
  simp [σ, dot, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  apply Complex.ext <;> simp <;> ring

theorem pauli_trace_one (v : Fin 3 → ℝ) : trace (σ v) = 0 := by
  simp [σ, trace_fin_two]

/-- **The curvature identity.** -/
theorem curvature_algebra (n a b : Fin 3 → ℝ) :
    I * trace (P n * ((-(1 / 2 : ℂ)) • σ a * ((-(1 / 2 : ℂ)) • σ b)
      - (-(1 / 2 : ℂ)) • σ b * ((-(1 / 2 : ℂ)) • σ a))) = (1 / 2 : ℂ) * dot n (cross a b) := by
  have hc : (-(1 / 2 : ℂ)) • σ a * ((-(1 / 2 : ℂ)) • σ b) - (-(1 / 2 : ℂ)) • σ b * ((-(1 / 2 : ℂ)) • σ a)
      = (1 / 4 : ℂ) • (σ a * σ b - σ b * σ a) := by
    simp only [smul_mul_smul_comm, smul_sub]; norm_num
  rw [hc, pauli_comm, P, smul_smul, smul_mul_smul_comm, trace_smul, Matrix.sub_mul, Matrix.one_mul,
    trace_sub, pauli_trace, pauli_trace_one]
  simp only [smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-- The projector varies (entrywise) with derivative `−(a·σ)/2`. -/
theorem hasDerivAt_P {n : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {t : ℝ} (hn : HasDerivAt n a t)
    (i j : Fin 2) :
    HasDerivAt (fun s => P (n s) i j) (((-(1 / 2 : ℂ)) • σ a) i j) t := by
  have h : ∀ k, HasDerivAt (fun s => ((n s k : ℝ) : ℂ)) ((a k : ℝ) : ℂ) t := fun k =>
    ((hasDerivAt_pi.1 hn) k).ofReal_comp
  fin_cases i <;> fin_cases j <;> simp only [P, σ] <;>
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  · convert ((h 2).const_sub 1).const_mul (1 / 2 : ℂ) using 1 <;> (try funext s) <;> ring
  · convert (((h 0).sub ((h 1).const_mul I)).neg).const_mul (1 / 2 : ℂ) using 1 <;> (try funext s) <;> ring
  · convert (((h 0).add ((h 1).const_mul I)).neg).const_mul (1 / 2 : ℂ) using 1 <;> (try funext s) <;> ring
  · convert ((h 2).const_add 1).const_mul (1 / 2 : ℂ) using 1 <;> (try funext s) <;> ring

/-- The matrix of entrywise derivatives. -/
noncomputable def dP (n : ℝ → Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => deriv (fun s => P (n s) i j) t

theorem dP_eq {n : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {t : ℝ} (hn : HasDerivAt n a t) :
    dP n t = (-(1 / 2 : ℂ)) • σ a := by
  ext i j; exact (hasDerivAt_P hn i j).deriv

/-- **Berry curvature of a two-band model is half the solid-angle density.** -/
theorem berry_curvature {nx ny : ℝ → Fin 3 → ℝ} {k₁ k₂ : ℝ} {a b : Fin 3 → ℝ}
    (hx : HasDerivAt nx a k₁) (hy : HasDerivAt ny b k₂) :
    I * trace (P (nx k₁) * (dP nx k₁ * dP ny k₂ - dP ny k₂ * dP nx k₁)) =
      (1 / 2 : ℂ) * dot (nx k₁) (cross a b) := by
  rw [dP_eq hx, dP_eq hy]
  exact curvature_algebra _ a b

end FormalPhys.BerryProjector
