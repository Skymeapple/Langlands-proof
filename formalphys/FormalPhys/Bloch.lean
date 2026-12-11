import Mathlib

/-!
# Condensed matter: Bloch's theorem for a tight-binding lattice

Electrons hopping on the lattice `ℤ` with amplitude `t`:
`(H ψ)(j) = −t (ψ(j+1) + ψ(j−1))`, translation `(T ψ)(j) = ψ(j+1)`.

* `H` commutes with lattice translation, for every wavefunction;
* Bloch waves `ψ_k(j) = e^{ikj}` are translation eigenstates with eigenvalue `e^{ik}`
  (Bloch's theorem) and energy eigenstates with the band `E(k) = −2t cos k`;
* the band is bounded: `|E(k)| ≤ 2|t|`;
* on a ring of `N` sites the allowed momenta are `k = 2πm/N` (periodic Bloch waves).
-/

open Complex

noncomputable section

namespace FormalPhys.Bloch

def H (t : ℂ) (ψ : ℤ → ℂ) (j : ℤ) : ℂ := -t * (ψ (j + 1) + ψ (j - 1))

def T (ψ : ℤ → ℂ) (j : ℤ) : ℂ := ψ (j + 1)

/-- The Hamiltonian commutes with lattice translation. -/
theorem H_comm_T (t : ℂ) (ψ : ℤ → ℂ) : H t (T ψ) = T (H t ψ) := by
  funext j; simp only [H, T]; ring_nf

def blochWave (k : ℝ) (j : ℤ) : ℂ := exp (k * j * I)

/-- **Bloch's theorem**: Bloch waves are translation eigenstates, `T ψ_k = e^{ik} ψ_k`. -/
theorem bloch_translation (k : ℝ) : T (blochWave k) = fun j => exp (k * I) * blochWave k j := by
  funext j; simp only [T, blochWave]; rw [← exp_add]; push_cast; ring_nf

/-- Bloch waves are energy eigenstates with the band `E(k) = −2t cos k`. -/
theorem bloch_band (t : ℂ) (k : ℝ) :
    H t (blochWave k) = fun j => (-2 * t * cos k) * blochWave k j := by
  funext j
  simp only [H, blochWave]
  rw [cos, show (k : ℂ) * ((j + 1 : ℤ) : ℂ) * I = k * j * I + k * I by push_cast; ring,
    show (k : ℂ) * ((j - 1 : ℤ) : ℂ) * I = k * j * I + -(k * I) by push_cast; ring,
    exp_add, exp_add]
  have : (-(k : ℂ) * I) = -(k * I) := by ring
  rw [this]
  ring

/-- The band is bounded: `|−2t cos k| ≤ 2|t|` for real hopping. -/
theorem band_bounded (t k : ℝ) : |(-2 * t * Real.cos k)| ≤ 2 * |t| := by
  rw [abs_mul, abs_mul]
  have := Real.abs_cos_le_one k
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  nlinarith [abs_nonneg t]

/-- On a ring of `N` sites, Bloch waves with `k = 2πm/N` are periodic. -/
theorem ring_quantization (N : ℕ) (hN : N ≠ 0) (m : ℤ) (j : ℤ) :
    blochWave (2 * Real.pi * m / N) (j + N) = blochWave (2 * Real.pi * m / N) j := by
  simp only [blochWave]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [show ((2 * Real.pi * m / N : ℝ) : ℂ) * ((j + N : ℤ) : ℂ) * I =
      ((2 * Real.pi * m / N : ℝ) : ℂ) * (j : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) by
    push_cast; field_simp; ring]
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

end FormalPhys.Bloch
