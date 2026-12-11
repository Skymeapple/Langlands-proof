import FormalPhys.ArakiLieb

/-!
# Strong subadditivity for pure tripartite states

Strong subadditivity `S(AB) + S(BC) ≥ S(B) + S(ABC)` for arbitrary (non-commuting) states is
Lieb–Ruskai's theorem and needs Lieb's concavity theorem. For a **pure** state on `A ⊗ B ⊗ C`
(`S(ABC) = 0`) it reduces to subadditivity: Schmidt symmetry gives `S(AB) = S(C)`,
`S(BC) = S(A)` and `S(B) = S(AC)`, and `S(AC) ≤ S(A) + S(C)` (`Subadditivity.lean`).

* `regroupA`: the state regrouped as `A ⊗ (B ⊗ C)`;
* `marginal_A`: both groupings give the same `A` marginal;
* `pure_ssa`: **`S(AB) + S(BC) ≥ S(B)`** for every pure tripartite state whose `A` and `C`
  marginals are faithful.
-/

open Matrix BigOperators Finset

namespace FormalPhys.PureSSA

open FormalPhys.Klein FormalPhys.Subadditivity FormalPhys.ArakiLieb

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Regroup a state on `(A ⊗ C) ⊗ B` as one on `A ⊗ (B ⊗ C)`. -/
def regroupA (ψ : (ι × μ) × κ → ℂ) : ι × (κ × μ) → ℂ := fun x => ψ ((x.1, x.2.2), x.2.1)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem marginal_A (ψ : (ι × μ) × κ → ℂ) :
    ptraceB (ptraceB (pure ψ)) = ptraceB (pure (regroupA ψ)) := by
  ext a a'
  simp only [ptraceB, ArakiLieb.pure, regroupA]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Strong subadditivity for pure tripartite states.** -/
theorem pure_ssa {ψ : (ι × μ) × κ → ℂ} (hnorm : ∑ x, ψ x * star (ψ x) = 1)
    {W : Matrix (ι × μ) (ι × μ) ℂ} {r : ι × μ → ℝ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    {UA : Matrix ι ι ℂ} {p : ι → ℝ} (hUA : UAᴴ * UA = 1) (hUA' : UA * UAᴴ = 1)
    {UC : Matrix μ μ ℂ} {q : μ → ℝ} (hUC : UCᴴ * UC = 1) (hUC' : UC * UCᴴ = 1)
    {VB : Matrix κ κ ℂ} {t : κ → ℝ} (hVB : VBᴴ * VB = 1) (hVB' : VB * VBᴴ = 1)
    {Z : Matrix (ι × κ) (ι × κ) ℂ} {s : ι × κ → ℝ} (hZ : Zᴴ * Z = 1) (hZ' : Z * Zᴴ = 1)
    {Y : Matrix (κ × μ) (κ × μ) ℂ} {w : κ × μ → ℝ} (hY : Yᴴ * Y = 1) (hY' : Y * Yᴴ = 1)
    (hr : ∀ x, 0 ≤ r x) (hp : ∀ a, 0 < p a) (hq : ∀ c, 0 < q c)
    (hAC : ptraceB (pure ψ) = herm W r) (hB : ptraceA (pure ψ) = herm VB t)
    (hA : ptraceB (herm W r) = herm UA p) (hC : ptraceA (herm W r) = herm UC q)
    (hAB : ptraceB (pure (regroup ψ)) = herm Z s)
    (hBC : ptraceA (pure (regroupA ψ)) = herm Y w) :
    -∑ b, t b * Real.log (t b) ≤
      -∑ y, s y * Real.log (s y) + -∑ z, w z * Real.log (w z) := by
  -- `S(B) = S(AC)`, `S(AB) = S(C)`, `S(BC) = S(A)`
  have h1 := entropy_pure hW hW' hVB hVB' hAC hB
  have h2 := entropy_pure hZ hZ' hUC hUC' hAB (by rw [← marginal_C, hAC, hC])
  have h3 := entropy_pure hUA hUA' hY hY' (by rw [← marginal_A, hAC, hA]) hBC
  -- subadditivity on `AC`
  have htr : trace (herm W r) = 1 := by
    rw [← hAC, trace_ptraceB]; simpa [trace, ArakiLieb.pure] using hnorm
  have hsr : ∑ x, r x = 1 := sum_eq_one hW hW' rfl htr
  have hsp : ∑ a, p a = 1 := sum_eq_one hUA hUA' hA (by rw [trace_ptraceB, htr])
  have hsq : ∑ c, q c = 1 := sum_eq_one hUC hUC' hC (by rw [trace_ptraceA, htr])
  have h4 := subadditivity hW hUA' hUA hUC' hUC hr hp hq hA hC
    (by rw [hsr, hsp, hsq, one_mul])
  linarith

end FormalPhys.PureSSA
