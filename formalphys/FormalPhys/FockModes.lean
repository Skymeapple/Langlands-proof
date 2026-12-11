import Mathlib

/-!
# Free fields as Fock algebras: creation operators create particles

A free field is a collection of independent oscillator modes `i : ι` (finitely many here, e.g.
a box with a momentum cutoff). Take any associative algebra `R` over `ℝ` containing operators
`aᵢ, aᵢ†` with the canonical commutation relations

  `[aᵢ, aⱼ†] = δᵢⱼ`,  `[aᵢ, aⱼ] = 0`,  `[aᵢ†, aⱼ†] = 0`,

and the normal-ordered free Hamiltonian `H = Σᵢ ωᵢ aᵢ† aᵢ`. Then:

* `[H, aⱼ†] = ωⱼ aⱼ†` and `[H, aⱼ] = −ωⱼ aⱼ` (`comm_create`, `comm_annihilate`);
* if `Hψ = Eψ` in any module, then `H(aⱼ†ψ) = (E + ωⱼ) aⱼ†ψ` (`create_raises`) and
  `H(aⱼψ) = (E − ωⱼ) aⱼψ` (`annihilate_lowers`). So `aⱼ†` adds one quantum of energy `ωⱼ`;
* a vacuum (`aᵢ Ω = 0` for all `i`) has `HΩ = 0`, and the one-particle states `aⱼ†Ω` have energy
  `ωⱼ` (`vacuum_energy`, `one_particle`). Two-particle states have energy `ωᵢ + ωⱼ`
  (`two_particle`).

Nothing here depends on a Hilbert-space realisation: it is the algebraic core of the Fock-space
construction. `CCR.lean` shows that the CCR have no finite-dimensional realisation.
-/

set_option linter.unusedSectionVars false

namespace FormalPhys.FockModes

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [Algebra ℝ R]

/-- Canonical commutation relations for the modes. -/
structure CCR (a ad : ι → R) : Prop where
  aad : ∀ i j, a i * ad j - ad j * a i = if i = j then 1 else 0
  aa : ∀ i j, a i * a j = a j * a i
  adad : ∀ i j, ad i * ad j = ad j * ad i

/-- Free Hamiltonian `H = Σ ωᵢ aᵢ† aᵢ`. -/
def H (ω : ι → ℝ) (a ad : ι → R) : R := ∑ i, ω i • (ad i * a i)

variable {a ad : ι → R} (ω : ι → ℝ)

theorem comm_create (h : CCR a ad) (j : ι) :
    H ω a ad * ad j - ad j * H ω a ad = ω j • ad j := by
  simp only [H, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc,
    mul_smul_comm, ← smul_sub]
  have : ∀ i, ad i * a i * ad j - ad j * (ad i * a i) = (if i = j then ad i else 0) := by
    intro i
    have e : a i * ad j = ad j * a i + (if i = j then 1 else 0) := by
      rw [← h.aad i j]; abel
    calc ad i * a i * ad j - ad j * (ad i * a i)
        = ad i * (a i * ad j) - ad j * ad i * a i := by noncomm_ring
      _ = ad i * (ad j * a i + (if i = j then 1 else 0)) - ad i * ad j * a i := by
          rw [e, h.adad j i]
      _ = if i = j then ad i else 0 := by
          split_ifs <;> noncomm_ring
  simp only [this, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem comm_annihilate (h : CCR a ad) (j : ι) :
    H ω a ad * a j - a j * H ω a ad = -(ω j • a j) := by
  simp only [H, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc,
    mul_smul_comm, ← smul_sub]
  have : ∀ i, ad i * a i * a j - a j * (ad i * a i) = -(if i = j then a i else 0) := by
    intro i
    have e : a j * ad i = ad i * a j + (if j = i then 1 else 0) := by
      rw [← h.aad j i]; abel
    calc ad i * a i * a j - a j * (ad i * a i)
        = ad i * (a i * a j) - (a j * ad i) * a i := by noncomm_ring
      _ = ad i * (a j * a i) - (ad i * a j + (if j = i then 1 else 0)) * a i := by
          rw [e, h.aa i j]
      _ = -(if i = j then a i else 0) := by
          by_cases hij : i = j
          · subst hij; simp; noncomm_ring
          · simp [hij, Ne.symm hij]; noncomm_ring
  simp only [this, smul_neg, smul_ite, smul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module ℝ M] [IsScalarTower ℝ R M]

/-- **Creation operators add one quantum of energy `ωⱼ`.** -/
theorem create_raises (h : CCR a ad) (j : ι) (ψ : M) (E : ℝ) (hψ : H ω a ad • ψ = E • ψ) :
    H ω a ad • (ad j • ψ) = (E + ω j) • (ad j • ψ) := by
  have hc := congrArg (· • ψ) (comm_create ω h j)
  simp only [sub_smul, mul_smul, smul_assoc] at hc
  rw [hψ, smul_comm (ad j) E ψ] at hc
  rw [add_smul, ← hc]; abel

/-- **Annihilation operators remove one quantum of energy `ωⱼ`.** -/
theorem annihilate_lowers (h : CCR a ad) (j : ι) (ψ : M) (E : ℝ) (hψ : H ω a ad • ψ = E • ψ) :
    H ω a ad • (a j • ψ) = (E - ω j) • (a j • ψ) := by
  have hc := congrArg (· • ψ) (comm_annihilate ω h j)
  simp only [sub_smul, mul_smul, smul_assoc, neg_smul] at hc
  rw [hψ, smul_comm (a j) E ψ] at hc
  rw [sub_eq_iff_eq_add] at hc
  rw [hc, sub_smul]; abel

/-- The vacuum has zero energy. -/
theorem vacuum_energy (Ω : M) (hΩ : ∀ i, a i • Ω = 0) : H ω a ad • Ω = 0 := by
  simp [H, Finset.sum_smul, smul_assoc, mul_smul, hΩ]

/-- One-particle states `aⱼ†Ω` have energy `ωⱼ`. -/
theorem one_particle (h : CCR a ad) (Ω : M) (hΩ : ∀ i, a i • Ω = 0) (j : ι) :
    H ω a ad • (ad j • Ω) = ω j • (ad j • Ω) := by
  have := create_raises ω h j Ω 0 (by rw [vacuum_energy ω Ω hΩ, zero_smul])
  simpa using this

/-- Two-particle states `aᵢ†aⱼ†Ω` have energy `ωᵢ + ωⱼ`. -/
theorem two_particle (h : CCR a ad) (Ω : M) (hΩ : ∀ i, a i • Ω = 0) (i j : ι) :
    H ω a ad • (ad i • ad j • Ω) = (ω j + ω i) • (ad i • ad j • Ω) :=
  create_raises ω h i _ _ (one_particle ω h Ω hΩ j)

end FormalPhys.FockModes
