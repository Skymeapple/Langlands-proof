import Mathlib

/-!
# Commuting integrals and commuting flows (quadratic Arnold–Liouville)

On phase space `ℝⁿ` with a constant Poisson structure `J` (`Jᵀ = −J`), quadratic
Hamiltonians `F = ½ xᵀSx`, `G = ½ xᵀTx` (`S`, `T` symmetric) have linear Hamiltonian
vector fields `X_F = JS x`, `X_G = JT x` and Poisson bracket `{F, G}(x) = (Sx)·J(Tx)`.

* `quad_zero_iff`: a quadratic form `x·Mx` vanishes identically iff `M + Mᵀ = 0`;
* `involution_iff`: **`{F, G} ≡ 0` iff `SJT = TJS`**;
* `generators_commute`: then `[JS, JT] = 0`;
* `flows_commute`: **the Hamiltonian flows commute**,
  `e^{tJS} e^{sJT} = e^{sJT} e^{tJS}`, so `(t, s) ↦ e^{tJS + sJT}` is an action of `ℝ²`
  (`joint_flow`) — the mechanism behind the invariant tori of the Arnold–Liouville theorem;
* `conserved`: `G` is constant along `X_F`: `∇G · X_F = (Tx)·(JSx) = 0`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace FormalPhys.LiouvilleQuadratic

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma quad_transpose (M : Matrix n n ℝ) (x : n → ℝ) : x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- A quadratic form vanishes identically iff its matrix is antisymmetric. -/
theorem quad_zero_iff (M : Matrix n n ℝ) : (∀ x, x ⬝ᵥ (M *ᵥ x) = 0) ↔ M + Mᵀ = 0 := by
  constructor
  · intro h
    ext i j
    have hii : M i i = 0 := by
      have := h (Pi.single i 1)
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    have hjj : M j j = 0 := by
      have := h (Pi.single j 1)
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    have hij := h (Pi.single i 1 + Pi.single j 1)
    simp only [mulVec_add, dotProduct_add, add_dotProduct] at hij
    simp [mulVec, dotProduct, Pi.single_apply, hii, hjj] at hij
    simp [add_apply, transpose_apply]
    by_cases hij' : i = j
    · subst hij'; simp [hii]
    · linarith
  · intro h x
    have h2 : x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 0 := by rw [h]; simp
    rw [add_mulVec, dotProduct_add, quad_transpose] at h2
    linarith

/-- The Poisson bracket of two quadratic Hamiltonians. -/
def bracket (J S T : Matrix n n ℝ) (x : n → ℝ) : ℝ := (S *ᵥ x) ⬝ᵥ (J *ᵥ (T *ᵥ x))

/-- **Involution criterion**: `{F, G} ≡ 0` iff `SJT = TJS`. -/
theorem involution_iff {J S T : Matrix n n ℝ} (hJ : Jᵀ = -J) (hS : Sᵀ = S) (hT : Tᵀ = T) :
    (∀ x, bracket J S T x = 0) ↔ S * J * T = T * J * S := by
  have e : ∀ x, bracket J S T x = x ⬝ᵥ ((S * J * T) *ᵥ x) := fun x => by
    unfold bracket
    rw [dotProduct_comm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hS, dotProduct_comm]
  simp_rw [e]
  rw [quad_zero_iff]
  have ht : (S * J * T)ᵀ = -(T * J * S) := by
    rw [transpose_mul, transpose_mul, hS, hT, hJ]; simp [Matrix.mul_assoc]
  rw [ht, ← sub_eq_add_neg, sub_eq_zero]

/-- The Hamiltonian generators commute. -/
theorem generators_commute {J S T : Matrix n n ℝ} (h : S * J * T = T * J * S) :
    Commute (J * S) (J * T) := by
  unfold Commute SemiconjBy
  calc J * S * (J * T) = J * (S * J * T) := by simp only [Matrix.mul_assoc]
    _ = J * (T * J * S) := by rw [h]
    _ = J * T * (J * S) := by simp only [Matrix.mul_assoc]

/-- **Commuting flows.** -/
theorem flows_commute {J S T : Matrix n n ℝ} (h : S * J * T = T * J * S) (t s : ℝ) :
    NormedSpace.exp ℝ (t • (J * S)) * NormedSpace.exp ℝ (s • (J * T)) = NormedSpace.exp ℝ (s • (J * T)) * NormedSpace.exp ℝ (t • (J * S)) := by
  have hc : Commute (t • (J * S)) (s • (J * T)) :=
    ((generators_commute h).smul_left t).smul_right s
  rw [← Matrix.exp_add_of_commute ℝ _ _ hc, ← Matrix.exp_add_of_commute ℝ _ _ hc.symm, add_comm]

/-- The joint flow is an action of `ℝ²`. -/
theorem joint_flow {J S T : Matrix n n ℝ} (h : S * J * T = T * J * S) (t s : ℝ) :
    NormedSpace.exp ℝ (t • (J * S)) * NormedSpace.exp ℝ (s • (J * T)) = NormedSpace.exp ℝ (t • (J * S) + s • (J * T)) :=
  (Matrix.exp_add_of_commute ℝ _ _ (((generators_commute h).smul_left t).smul_right s)).symm

/-- **Conservation**: `G` is constant along the flow of `F` (`∇G · X_F = 0`). -/
theorem conserved {J S T : Matrix n n ℝ} (hJ : Jᵀ = -J) (hS : Sᵀ = S) (hT : Tᵀ = T)
    (h : S * J * T = T * J * S) (x : n → ℝ) : (T *ᵥ x) ⬝ᵥ (J *ᵥ (S *ᵥ x)) = 0 :=
  ((involution_iff hJ hT hS).2 h.symm) x

end FormalPhys.LiouvilleQuadratic
