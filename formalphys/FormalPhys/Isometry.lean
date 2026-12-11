import Mathlib

/-!
# Lie algebra ⇒ Lie group: flows of infinitesimal isometries preserve the form

In **any** complete normed `*`-algebra over `ℝ` (e.g. real matrices, with `star` the
transpose; or bounded operators on a real Hilbert space): if a generator `M` preserves a
form `G` infinitesimally,

  `M* G + G M = 0`,

then the whole one-parameter group preserves it: `exp(tM)* G exp(tM) = G` for all `t`.

One theorem, three classical instances:
* `G = J` (symplectic form), `M = J S` with `S` symmetric: **linear Hamiltonian flows are
  symplectic** — the continuous Liouville theorem for linear dynamics;
* `G = η` (Minkowski metric), `M` a boost or rotation generator: the **Lorentz group** is the
  exponential of its Lie algebra;
* `G = 1`, `M` skew: rotations are orthogonal.
-/

open NormedSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace FormalPhys.Isometry

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
  [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

theorem star_exp_smul (M : 𝔸) (t : ℝ) : star (exp ℝ (t • M)) = exp ℝ (t • star M) := by
  rw [star_exp, star_smul, star_trivial]

/-- **Infinitesimal isometry ⇒ isometry of the flow.** -/
theorem flow_preserves_form (M G : 𝔸) (hM : star M * G + G * M = 0) (t : ℝ) :
    star (exp ℝ (t • M)) * G * exp ℝ (t • M) = G := by
  let f : ℝ → 𝔸 := fun s => exp ℝ (s • star M) * G * exp ℝ (s • M)
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (star M) s).mul_const G
    have h2 := h1.mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M s)
    convert h2 using 1
    calc (0 : 𝔸) = exp ℝ (s • star M) * (star M * G + G * M) * exp ℝ (s • M) := by
          rw [hM]; simp
      _ = _ := by simp only [mul_add, add_mul, mul_assoc]
  have hd : Differentiable ℝ f := fun s => (hf s).differentiableAt
  have hc := is_const_of_deriv_eq_zero hd (fun s => (hf s).deriv) t 0
  rw [star_exp_smul]
  simp only [f] at hc
  rw [hc]; simp

/-- Symplectic instance: if `J* = −J`, `J² = −1` and `S* = S`, then `M = J S` satisfies the
hypothesis with `G = J`; so the linear Hamiltonian flow `exp(tJS)` is symplectic. -/
theorem hamiltonian_generator (J S : 𝔸) (hJ : star J = -J) (hJ2 : J * J = -1)
    (hS : star S = S) : star (J * S) * J + J * (J * S) = 0 := by
  rw [star_mul, hS, hJ, ← mul_assoc J J S, hJ2]
  simp [mul_assoc, hJ2]

theorem linear_hamiltonian_symplectic (J S : 𝔸) (hJ : star J = -J) (hJ2 : J * J = -1)
    (hS : star S = S) (t : ℝ) :
    star (exp ℝ (t • (J * S))) * J * exp ℝ (t • (J * S)) = J :=
  flow_preserves_form _ _ (hamiltonian_generator J S hJ hJ2 hS) t

end FormalPhys.Isometry
