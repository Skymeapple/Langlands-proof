import FormalPhys.Klein

/-!
# Subadditivity of von Neumann entropy for non-commuting states

For a bipartite density matrix `ρ_AB = W diag(r) W*` on `A ⊗ B` (index type `ι × κ`)
with marginals `ρ_A = Tr_B ρ_AB = U_A diag(p) U_A*` and `ρ_B = Tr_A ρ_AB = U_B diag(q) U_B*`
(`p, q > 0`), Klein's inequality applied to `σ = ρ_A ⊗ ρ_B` gives

* `subadditivity`: **`S(AB) ≤ S(A) + S(B)`**, i.e.
  `−Σ r log r ≤ −Σ p log p − Σ q log q`, with no commutation assumption.

Ingredients: `trace_kron_one`, `trace_one_kron` (`Tr(M (X ⊗ 1)) = Tr(Tr_B M · X)`),
`herm_kron` (`(U_A ⊗ U_B) diag(p ⊗ q) (U_A ⊗ U_B)* = ρ_A ⊗ ρ_B`),
`log_product` (`log(ρ_A ⊗ ρ_B) = log ρ_A ⊗ 1 + 1 ⊗ log ρ_B`), and `kron_unitary`.
-/

open Matrix BigOperators Finset Kronecker

namespace FormalPhys.Subadditivity

open FormalPhys.Klein

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Partial trace over `B`. -/
noncomputable def ptraceB (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ := fun a a' => ∑ b, M (a, b) (a', b)

/-- Partial trace over `A`. -/
noncomputable def ptraceA (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ := fun b b' => ∑ a, M (a, b) (a, b')

omit [DecidableEq ι] in
theorem trace_kron_one (M : Matrix (ι × κ) (ι × κ) ℂ) (X : Matrix ι ι ℂ) :
    trace (M * (X ⊗ₖ (1 : Matrix κ κ ℂ))) = trace (ptraceB M * X) := by
  calc trace (M * (X ⊗ₖ (1 : Matrix κ κ ℂ)))
      = ∑ a, ∑ b, ∑ a', M (a, b) (a', b) * X a' a := by
        simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
        apply sum_congr rfl; intro a' _
        rw [sum_eq_single b]
        · simp
        · intro b' _ hb; simp [one_apply_ne hb]
        · simp
    _ = trace (ptraceB M * X) := by
        simp only [trace, diag_apply, mul_apply, ptraceB, sum_mul]
        apply sum_congr rfl; intro a _
        exact sum_comm

omit [DecidableEq κ] in
theorem trace_one_kron (M : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ κ ℂ) :
    trace (M * ((1 : Matrix ι ι ℂ) ⊗ₖ Y)) = trace (ptraceA M * Y) := by
  calc trace (M * ((1 : Matrix ι ι ℂ) ⊗ₖ Y))
      = ∑ a, ∑ b, ∑ b', M (a, b) (a, b') * Y b' b := by
        simp only [trace, diag_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
        rw [sum_eq_single a]
        · simp
        · intro a' _ ha; simp [one_apply_ne ha]
        · simp
    _ = trace (ptraceA M * Y) := by
        simp only [trace, diag_apply, mul_apply, ptraceA, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl; intro b _
        exact sum_comm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem kron_conjTranspose (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [conjTranspose_apply, kroneckerMap_apply]

theorem kron_unitary {UA : Matrix ι ι ℂ} {UB : Matrix κ κ ℂ}
    (hA : UA * UAᴴ = 1) (hB : UB * UBᴴ = 1) : (UA ⊗ₖ UB) * (UA ⊗ₖ UB)ᴴ = 1 := by
  rw [kron_conjTranspose, ← mul_kronecker_mul, hA, hB, one_kronecker_one]

omit [Fintype ι] [Fintype κ] in
theorem dg_kron (l : ι → ℝ) (m : κ → ℝ) :
    dg (fun x : ι × κ => l x.1 + m x.2) = dg l ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ dg m := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [dg, diagonal_apply, add_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

/-- **The logarithm of a product state**. -/
theorem log_product {UA : Matrix ι ι ℂ} {UB : Matrix κ κ ℂ}
    (hA : UA * UAᴴ = 1) (hB : UB * UBᴴ = 1) (l : ι → ℝ) (m : κ → ℝ) :
    herm (UA ⊗ₖ UB) (fun x : ι × κ => l x.1 + m x.2) =
      herm UA l ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ herm UB m := by
  unfold herm
  rw [dg_kron, Matrix.mul_add, Matrix.add_mul, kron_conjTranspose,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, hA, hB]

lemma trace_self (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) (r : ι → ℝ) :
    (trace (herm W r * herm W (fun i => Real.log (r i)))).re = ∑ i, r i * Real.log (r i) := by
  rw [trace_re, hW]
  apply sum_congr rfl; intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [one_apply_ne (Ne.symm hj)]
  · simp

/-- **Subadditivity** `S(AB) ≤ S(A) + S(B)` for non-commuting states. -/
theorem subadditivity {W : Matrix (ι × κ) (ι × κ) ℂ} {r : ι × κ → ℝ}
    {UA : Matrix ι ι ℂ} {p : ι → ℝ} {UB : Matrix κ κ ℂ} {q : κ → ℝ}
    (hW : Wᴴ * W = 1) (hA : UA * UAᴴ = 1) (hA' : UAᴴ * UA = 1)
    (hB : UB * UBᴴ = 1) (hB' : UBᴴ * UB = 1)
    (hr : ∀ x, 0 ≤ r x) (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b)
    (hmargA : ptraceB (herm W r) = herm UA p) (hmargB : ptraceA (herm W r) = herm UB q)
    (hsum : ∑ x, r x = (∑ a, p a) * ∑ b, q b) :
    -∑ x, r x * Real.log (r x) ≤ -∑ a, p a * Real.log (p a) - ∑ b, q b * Real.log (q b) := by
  have hpq : ∀ x : ι × κ, 0 < p x.1 * q x.2 := fun x => mul_pos (hp _) (hq _)
  have hK := klein (U := W) (V := UA ⊗ₖ UB) (p := r) (q := fun x => p x.1 * q x.2)
    hW (kron_unitary hA hB) hr hpq (by rw [hsum, Fintype.sum_prod_type, sum_mul_sum])
  unfold relEnt at hK
  simp only [] at hK
  have hlog : (fun x : ι × κ => Real.log (p x.1 * q x.2)) =
      fun x => Real.log (p x.1) + Real.log (q x.2) := by
    funext x; rw [Real.log_mul (hp _).ne' (hq _).ne']
  rw [hlog, log_product hA hB (fun a => Real.log (p a)) (fun b => Real.log (q b)),
    Matrix.mul_add, trace_add, trace_kron_one, trace_one_kron,
    hmargA, hmargB, Complex.sub_re, Complex.add_re, trace_self W hW r,
    trace_self UA hA' p, trace_self UB hB' q] at hK
  linarith

end FormalPhys.Subadditivity
