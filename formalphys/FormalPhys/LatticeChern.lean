import Mathlib

/-!
# Topological band theory: the lattice Chern number is an integer

Fukui–Hatsugai–Suzuki construction on an `L × L` periodic Brillouin-zone lattice
(`ZMod L × ZMod L`). Link phases `ax, ay` are arbitrary reals (Berry connection on the
links). Each plaquette's lattice field strength `F` is the curl of the link phases,
brought into the principal branch `(−π, π]`. Then `Σ F / 2π` is an **integer**, for any
link phases: the Chern number is topologically quantized.

Proof: the raw curls sum to zero on the torus (each link appears twice with opposite
signs), and each principal-branch value differs from its curl by a multiple of `2π`.
-/

open BigOperators Real

noncomputable section

namespace FormalPhys.LatticeChern

variable {L : ℕ} [NeZero L]

/-- Lattice curl of the link phases around plaquette `(i, j)`. -/
def curl (ax ay : ZMod L → ZMod L → ℝ) (i j : ZMod L) : ℝ :=
  ax i j + ay (i + 1) j - ax i (j + 1) - ay i j

/-- Principal-branch field strength `F ∈ (−π, π]`. -/
def F (ax ay : ZMod L → ZMod L → ℝ) (i j : ZMod L) : ℝ :=
  toIocMod two_pi_pos (-π) (curl ax ay i j)

/-- The curls sum to zero on the torus. -/
theorem curl_sum_zero (ax ay : ZMod L → ZMod L → ℝ) : ∑ i, ∑ j, curl ax ay i j = 0 := by
  simp only [curl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i : ZMod L, ∑ j, ay (i + 1) j = ∑ i, ∑ j, ay i j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun i => ∑ j, ay i j)
  have h2 : ∀ i : ZMod L, ∑ j, ax i (j + 1) = ∑ j, ax i j :=
    fun i => Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (ax i)
  simp only [h1, h2]
  ring

/-- **Chern number quantization**: `Σ F = 2π n` for an integer `n`. -/
theorem chern_integer (ax ay : ZMod L → ZMod L → ℝ) :
    ∃ n : ℤ, ∑ i, ∑ j, F ax ay i j = 2 * π * n := by
  refine ⟨-∑ i, ∑ j, toIocDiv two_pi_pos (-π) (curl ax ay i j), ?_⟩
  have hF : ∀ i j, F ax ay i j =
      curl ax ay i j - (toIocDiv two_pi_pos (-π) (curl ax ay i j) : ℝ) * (2 * π) := by
    intro i j
    have := self_sub_toIocMod two_pi_pos (-π) (curl ax ay i j)
    rw [zsmul_eq_mul] at this
    unfold F; linarith
  simp only [hF, Finset.sum_sub_distrib, curl_sum_zero, ← Finset.sum_mul]
  push_cast
  ring

end FormalPhys.LatticeChern
