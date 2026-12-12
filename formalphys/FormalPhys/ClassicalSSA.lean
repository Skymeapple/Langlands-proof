import FormalPhys.Subadditivity
import Mathlib.Data.Matrix.Block

/-!
# Strong subadditivity for states with a classical middle system

A tripartite state on `(A ⊗ C) ⊗ B` (index `(ι × μ) × κ`) whose `B` part is classical,
`ρ_ABC = Σ_b π_b ρ_AC^{(b)} ⊗ |b⟩⟨b|`, is block diagonal in `b` (`state`).  If each
conditional state has spectral data `ρ_AC^{(b)} = W_b diag(r_b) W_b*` with marginals
`ρ_A^{(b)} = U_b diag(p_b) U_b*` and `ρ_C^{(b)} = V_b diag(q_b) V_b*`, then:

* the global state and its marginals have block spectral data:
  `ρ_ABC = W diag(π_b r_b(x)) W*` with `W = ⊕ W_b` (`state_spectral`, `blockU_unitary`),
  `ρ_AB = Tr_C ρ_ABC = (⊕ U_b) diag(π_b p_b(a)) (⊕ U_b)*` (`margAB`),
  `ρ_BC = Tr_A ρ_ABC = (⊕ V_b) diag(π_b q_b(c)) (⊕ V_b)*` (`margBC`), and
  `ρ_B = diag(π)` (`margB`);
* the entropies split as `S(XB) = H(π) + Σ_b π_b S(X | b)` (`entropy_split`);
* **strong subadditivity** `S(ABC) + S(B) ≤ S(AB) + S(BC)` holds (`ssa_classical`), from
  subadditivity of each non-commuting conditional state (`Subadditivity.subadditivity`).

The conditional states `ρ_AC^{(b)}` are arbitrary and need not commute with anything; only `B`
is classical.  SSA with a fully quantum `B` (Lieb's concavity) remains open in the library.
-/

open Matrix BigOperators Finset

set_option linter.unusedSectionVars false

namespace FormalPhys.ClassicalSSA

open FormalPhys.Klein FormalPhys.Subadditivity

variable {ι μ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ]

/-- `ρ_ABC = ⊕_b π_b ρ_AC^{(b)}`. -/
noncomputable def state (π : κ → ℝ) (ρ : κ → Matrix (ι × μ) (ι × μ) ℂ) :
    Matrix ((ι × μ) × κ) ((ι × μ) × κ) ℂ :=
  blockDiagonal fun b => (π b : ℂ) • ρ b

/-- Partial trace over `C`. -/
noncomputable def trC (M : Matrix ((ι × μ) × κ) ((ι × μ) × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun x y => ∑ c, M ((x.1, c), x.2) ((y.1, c), y.2)

/-- Partial trace over `A`. -/
noncomputable def trA (M : Matrix ((ι × μ) × κ) ((ι × μ) × κ) ℂ) : Matrix (μ × κ) (μ × κ) ℂ :=
  fun x y => ∑ a, M ((a, x.1), x.2) ((a, y.1), y.2)

/-- Partial trace over `AC`. -/
noncomputable def trAC (M : Matrix ((ι × μ) × κ) ((ι × μ) × κ) ℂ) : Matrix κ κ ℂ :=
  fun b b' => ∑ x, M (x, b) (x, b')

/-- Block spectral data. -/
theorem herm_block {α : Type*} [Fintype α] [DecidableEq α] (W : κ → Matrix α α ℂ)
    (π : κ → ℝ) (r : κ → α → ℝ) :
    herm (blockDiagonal W) (fun x => π x.2 * r x.2 x.1) =
      blockDiagonal fun b => (π b : ℂ) • herm (W b) (r b) := by
  unfold herm dg
  have hd : (diagonal fun x : α × κ => ((π x.2 * r x.2 x.1 : ℝ) : ℂ)) =
      blockDiagonal fun b => diagonal fun i => ((π b * r b i : ℝ) : ℂ) :=
    (blockDiagonal_diagonal (fun b i => ((π b * r b i : ℝ) : ℂ))).symm
  rw [hd, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
  refine congrArg blockDiagonal (funext fun b => ?_)
  have : (diagonal fun i => ((π b * r b i : ℝ) : ℂ)) =
      (π b : ℂ) • diagonal fun i => ((r b i : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, h]
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

theorem blockU_unitary {α : Type*} [Fintype α] [DecidableEq α] {W : κ → Matrix α α ℂ}
    (hW : ∀ b, (W b)ᴴ * W b = 1) : (blockDiagonal W)ᴴ * blockDiagonal W = 1 := by
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [hW]
  exact blockDiagonal_one

theorem blockU_unitary' {α : Type*} [Fintype α] [DecidableEq α] {W : κ → Matrix α α ℂ}
    (hW : ∀ b, W b * (W b)ᴴ = 1) : blockDiagonal W * (blockDiagonal W)ᴴ = 1 := by
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [hW]
  exact blockDiagonal_one

theorem state_spectral (π : κ → ℝ) (W : κ → Matrix (ι × μ) (ι × μ) ℂ)
    (r : κ → ι × μ → ℝ) :
    state π (fun b => herm (W b) (r b)) = herm (blockDiagonal W) (fun x => π x.2 * r x.2 x.1) :=
  (herm_block W π r).symm

theorem trC_state (π : κ → ℝ) (ρ : κ → Matrix (ι × μ) (ι × μ) ℂ) :
    trC (state π ρ) = blockDiagonal fun b => (π b : ℂ) • ptraceB (ρ b) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [trC, state, blockDiagonal_apply, ptraceB, smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rw [mul_sum]
  · simp

theorem trA_state (π : κ → ℝ) (ρ : κ → Matrix (ι × μ) (ι × μ) ℂ) :
    trA (state π ρ) = blockDiagonal fun b => (π b : ℂ) • ptraceA (ρ b) := by
  ext ⟨c, b⟩ ⟨c', b'⟩
  simp only [trA, state, blockDiagonal_apply, ptraceA, smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rw [mul_sum]
  · simp

theorem trace_herm {α : Type*} [Fintype α] [DecidableEq α] {W : Matrix α α ℂ}
    (hW : Wᴴ * W = 1) (r : α → ℝ) : trace (herm W r) = ∑ i, (r i : ℂ) := by
  unfold herm dg
  rw [trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul, trace_diagonal]

/-- `ρ_AB` has spectral data `(⊕ U_b, π_b p_b)`. -/
theorem margAB {π : κ → ℝ} {W : κ → Matrix (ι × μ) (ι × μ) ℂ} {r : κ → ι × μ → ℝ}
    {U : κ → Matrix ι ι ℂ} {p : κ → ι → ℝ}
    (hm : ∀ b, ptraceB (herm (W b) (r b)) = herm (U b) (p b)) :
    trC (state π fun b => herm (W b) (r b)) =
      herm (blockDiagonal U) (fun x => π x.2 * p x.2 x.1) := by
  rw [trC_state, herm_block]
  simp only [hm]

/-- `ρ_BC` has spectral data `(⊕ V_b, π_b q_b)`. -/
theorem margBC {π : κ → ℝ} {W : κ → Matrix (ι × μ) (ι × μ) ℂ} {r : κ → ι × μ → ℝ}
    {V : κ → Matrix μ μ ℂ} {q : κ → μ → ℝ}
    (hm : ∀ b, ptraceA (herm (W b) (r b)) = herm (V b) (q b)) :
    trA (state π fun b => herm (W b) (r b)) =
      herm (blockDiagonal V) (fun x => π x.2 * q x.2 x.1) := by
  rw [trA_state, herm_block]
  simp only [hm]

/-- `ρ_B = diag(π)`. -/
theorem margB {π : κ → ℝ} {W : κ → Matrix (ι × μ) (ι × μ) ℂ} {r : κ → ι × μ → ℝ}
    (hW : ∀ b, (W b)ᴴ * W b = 1) (hr : ∀ b, ∑ x, r b x = 1) :
    trAC (state π fun b => herm (W b) (r b)) = dg π := by
  ext b b'
  simp only [trAC, state, blockDiagonal_apply_eq, dg, diagonal_apply]
  split_ifs with h
  · subst h
    simp only [blockDiagonal_apply_eq, smul_apply, smul_eq_mul]
    rw [← mul_sum]
    have := trace_herm (hW b) (r b)
    simp only [trace, diag_apply] at this
    rw [this, ← Complex.ofReal_sum, hr b]; simp
  · simp [blockDiagonal_apply_ne _ _ _ h]

/-! ### Entropy bookkeeping -/

theorem xlogx_mul {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    s * t * Real.log (s * t) = s * (t * Real.log t) + t * (s * Real.log s) := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_mul hs.ne' h.ne']; ring

/-- `S(XB) = H(π) + Σ_b π_b S(X | b)` for a block state. -/
theorem entropy_split {α : Type*} [Fintype α] {π : κ → ℝ} {r : κ → α → ℝ}
    (hπ : ∀ b, 0 < π b) (hr : ∀ b x, 0 ≤ r b x) (hs : ∀ b, ∑ x, r b x = 1) :
    -∑ x : α × κ, π x.2 * r x.2 x.1 * Real.log (π x.2 * r x.2 x.1) =
      -∑ b, π b * Real.log (π b) + ∑ b, π b * (-∑ x, r b x * Real.log (r b x)) := by
  rw [Fintype.sum_prod_type_right]
  simp only [xlogx_mul (hπ _) (hr _ _), sum_add_distrib, ← mul_sum, ← sum_mul, hs, one_mul]
  simp only [mul_neg, sum_neg_distrib]
  ring

/-- **Strong subadditivity** `S(ABC) + S(B) ≤ S(AB) + S(BC)` when `B` is classical. -/
theorem ssa_classical {π : κ → ℝ} {W : κ → Matrix (ι × μ) (ι × μ) ℂ} {r : κ → ι × μ → ℝ}
    {U : κ → Matrix ι ι ℂ} {p : κ → ι → ℝ} {V : κ → Matrix μ μ ℂ} {q : κ → μ → ℝ}
    (hπ : ∀ b, 0 < π b)
    (hW : ∀ b, (W b)ᴴ * W b = 1)
    (hU : ∀ b, U b * (U b)ᴴ = 1) (hU' : ∀ b, (U b)ᴴ * U b = 1)
    (hV : ∀ b, V b * (V b)ᴴ = 1) (hV' : ∀ b, (V b)ᴴ * V b = 1)
    (hr : ∀ b x, 0 ≤ r b x) (hp : ∀ b a, 0 < p b a) (hq : ∀ b c, 0 < q b c)
    (hmA : ∀ b, ptraceB (herm (W b) (r b)) = herm (U b) (p b))
    (hmC : ∀ b, ptraceA (herm (W b) (r b)) = herm (V b) (q b))
    (hr1 : ∀ b, ∑ x, r b x = 1) (hp1 : ∀ b, ∑ a, p b a = 1) (hq1 : ∀ b, ∑ c, q b c = 1) :
    (-∑ x : (ι × μ) × κ, π x.2 * r x.2 x.1 * Real.log (π x.2 * r x.2 x.1)) +
        (-∑ b, π b * Real.log (π b)) ≤
      (-∑ x : ι × κ, π x.2 * p x.2 x.1 * Real.log (π x.2 * p x.2 x.1)) +
        (-∑ x : μ × κ, π x.2 * q x.2 x.1 * Real.log (π x.2 * q x.2 x.1)) := by
  rw [entropy_split hπ hr hr1, entropy_split hπ (fun b a => (hp b a).le) hp1,
    entropy_split hπ (fun b c => (hq b c).le) hq1]
  have hsub : ∀ b, π b * (-∑ x, r b x * Real.log (r b x)) ≤
      π b * (-∑ a, p b a * Real.log (p b a)) + π b * (-∑ c, q b c * Real.log (q b c)) := by
    intro b
    have h := subadditivity (hW b) (hU b) (hU' b) (hV b) (hV' b) (hr b) (hp b) (hq b)
      (hmA b) (hmC b) (by rw [hr1, hp1, hq1, one_mul])
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hπ b).le
  have := sum_le_sum fun b (_ : b ∈ univ) => hsub b
  rw [sum_add_distrib] at this
  linarith

end FormalPhys.ClassicalSSA
