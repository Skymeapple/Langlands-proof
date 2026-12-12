import FormalPhys.SU3

/-!
# SU(3) tensor representations: sextet, antitriplet, decuplet, baryon colour singlet

From the Fierz identity `Σₐ Tₐ X Tₐ = ½ tr X − ⅙ X` (`SU3.fierz`) we get its index form
`Σₐ (Tₐ)ᵢⱼ (Tₐ)ₖₗ = ½ δᵢₗ δⱼₖ − ⅙ δᵢⱼ δₖₗ`. The Casimir of SU(3) acting on tensors with two
or three fundamental indices is then `C = n·C_F + Σ_{pairs} (P_pq − ⅓)`, where `P_pq` swaps two
indices. Proved here:

* two indices: `C ψ = 7/3 ψ + Pψ`, so the symmetric sextet has `C = 10/3` and the
  antisymmetric antitriplet `3̄` has `C = 4/3 = C_F`;
* three indices: `C ψ = 3ψ + (P₁₂ + P₁₃ + P₂₃) ψ`, so the totally symmetric decuplet has
  `C = 6`, and the totally antisymmetric tensor is a colour singlet, `C = 0`: the colour
  wavefunction `εᵢⱼₖ` of a baryon is invariant.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace FormalPhys.SU3

open Matrix

/-- **Fierz identity in index form.** -/
theorem fierz_index (i j k l : Fin 3) :
    ∑ a, T a i j * T a k l =
      (1/2 : ℂ) * (if i = l then 1 else 0) * (if j = k then 1 else 0)
        - (1/6 : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
  have h := congrFun (congrFun (fierz (Matrix.stdBasisMatrix j k (1 : ℂ))) i) l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.stdBasisMatrix, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
    smul_eq_mul] at h
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero] at h
  rw [h]
  by_cases hil : i = l <;> by_cases hjk : j = k <;> by_cases hij : i = j <;>
    by_cases hkl : k = l <;> simp [hil, hjk, hij, hkl] <;> subst_vars <;> simp_all <;>
    (intro e; subst e; simp_all)

/-- Contracting one generator into two different slots: `½ P − ⅙`. -/
theorem pair (i j : Fin 3) (g : Fin 3 → Fin 3 → ℂ) :
    ∑ a, ∑ m, T a i m * ∑ n, T a j n * g m n = (1/2 : ℂ) * g j i - (1/6 : ℂ) * g i j := by
  have : ∑ a, ∑ m, T a i m * ∑ n, T a j n * g m n =
      ∑ m, ∑ n, (∑ a, T a i m * T a j n) * g m n := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [this]
  simp only [fierz_index, sub_mul, Finset.sum_sub_distrib, mul_assoc, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.mul_sum]
  simp [Fin.sum_univ_three]

/-- Contracting two generators in the same slot: `C_F = 4/3`. -/
theorem diag (i : Fin 3) (g : Fin 3 → ℂ) :
    ∑ a, ∑ m, T a i m * ∑ n, T a m n * g n = (4/3 : ℂ) * g i := by
  have : ∑ a, ∑ m, T a i m * ∑ n, T a m n * g n =
      ∑ m, ∑ n, (∑ a, T a i m * T a m n) * g n := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [this]
  simp only [fierz_index]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Generator `Tₐ` acting on a two-index tensor (each index in the fundamental). -/
def J2 (a : Fin 8) (ψ : Fin 3 → Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  fun i j => ∑ m, T a i m * ψ m j + ∑ m, T a j m * ψ i m

/-- Quadratic Casimir `Σₐ Jₐ Jₐ` on two-index tensors. -/
def C2 (ψ : Fin 3 → Fin 3 → ℂ) : Fin 3 → Fin 3 → ℂ := fun i j => ∑ a, J2 a (J2 a ψ) i j

/-- `C = 2 C_F + (P − ⅓) = 7/3 + P` on `3 ⊗ 3`. -/
theorem C2_apply (ψ : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) :
    C2 ψ i j = (7/3 : ℂ) * ψ i j + ψ j i := by
  simp only [C2, J2, mul_add, Finset.sum_add_distrib]
  rw [diag i (fun n => ψ n j), pair i j (fun m n => ψ m n), pair j i (fun m n => ψ n m),
    diag j (fun n => ψ i n)]
  ring

/-- **Sextet:** symmetric two-index tensors (`6`) have Casimir `10/3`. -/
theorem sextet (ψ : Fin 3 → Fin 3 → ℂ) (hψ : ∀ i j, ψ j i = ψ i j) (i j : Fin 3) :
    C2 ψ i j = (10/3 : ℂ) * ψ i j := by
  rw [C2_apply, hψ i j]; ring

/-- **Antitriplet:** antisymmetric two-index tensors (`3̄`) have Casimir `4/3 = C_F`. -/
theorem antitriplet (ψ : Fin 3 → Fin 3 → ℂ) (hψ : ∀ i j, ψ j i = -ψ i j) (i j : Fin 3) :
    C2 ψ i j = (4/3 : ℂ) * ψ i j := by
  rw [C2_apply, hψ i j]; ring

/-- Generator `Tₐ` acting on a three-index tensor. -/
def J3 (a : Fin 8) (ψ : Fin 3 → Fin 3 → Fin 3 → ℂ) : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j k => ∑ m, T a i m * ψ m j k + ∑ m, T a j m * ψ i m k + ∑ m, T a k m * ψ i j m

/-- Quadratic Casimir on three-index tensors. -/
def C3 (ψ : Fin 3 → Fin 3 → Fin 3 → ℂ) : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  fun i j k => ∑ a, J3 a (J3 a ψ) i j k

/-- `C = 3 C_F + Σ_{pairs}(P − ⅓) = 3 + P₁₂ + P₁₃ + P₂₃` on `3 ⊗ 3 ⊗ 3`. -/
theorem C3_apply (ψ : Fin 3 → Fin 3 → Fin 3 → ℂ) (i j k : Fin 3) :
    C3 ψ i j k = 3 * ψ i j k + ψ j i k + ψ k j i + ψ i k j := by
  simp only [C3, J3, mul_add, Finset.sum_add_distrib]
  rw [diag i (fun n => ψ n j k), pair i j (fun m n => ψ m n k), pair i k (fun m n => ψ m j n),
    pair j i (fun m n => ψ n m k), diag j (fun n => ψ i n k), pair j k (fun m n => ψ i m n),
    pair k i (fun m n => ψ n j m), pair k j (fun m n => ψ i n m), diag k (fun n => ψ i j n)]
  ring

/-- **Decuplet:** totally symmetric three-index tensors (`10`) have Casimir `6`. -/
theorem decuplet (ψ : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (h12 : ∀ i j k, ψ j i k = ψ i j k) (h23 : ∀ i j k, ψ i k j = ψ i j k) (i j k : Fin 3) :
    C3 ψ i j k = 6 * ψ i j k := by
  have h13 : ψ k j i = ψ i j k := by rw [h12 j k i, h23 j i k, h12 i j k]
  rw [C3_apply, h12 i j k, h23 i j k, h13]; ring

/-- **Baryon colour singlet:** a totally antisymmetric three-index tensor (such as `εᵢⱼₖ`) has
Casimir `0`, i.e. it is SU(3)-invariant. -/
theorem singlet (ψ : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (h12 : ∀ i j k, ψ j i k = -ψ i j k) (h23 : ∀ i j k, ψ i k j = -ψ i j k) (i j k : Fin 3) :
    C3 ψ i j k = 0 := by
  have h13 : ψ k j i = -ψ i j k := by rw [h12 j k i, h23 j i k, h12 i j k]; ring
  rw [C3_apply, h12 i j k, h23 i j k, h13]; ring

end FormalPhys.SU3

end
