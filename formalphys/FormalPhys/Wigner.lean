import FormalPhys.Lorentz4

/-!
# Wigner's little groups

Wigner classifies particles by the subgroup of the Lorentz group that fixes a reference
momentum (the *little group*):

* **Massive** (`p = (m, 0, 0, 0)`, `m ≠ 0`): every Lorentz transformation fixing `p` has
  `Λ₀ⱼ = Λᵢ₀ = 0` and an orthogonal spatial block, `RᵀR = 1` (`massive_little_group`).
  Conversely every rotation does fix `p` (`rotation_fixes`). So the little group is `O(3)`,
  and massive particles carry **spin**.
* **Massless** (`k = (1, 0, 0, 1)`): besides rotations about `z` (`rotZ_fixes_null`), the
  two-parameter **null rotations** `N(α, β)` are Lorentz (`null_rotation_lorentz`), fix `k`
  (`null_rotation_fixes`), and compose as translations of the plane,
  `N(α,β) N(α',β') = N(α+α', β+β')` (`null_rotation_add`). This is the Euclidean group `ISO(2)`.
  Its finite-dimensional unitary representations see only the rotation angle, so massless
  particles carry **helicity**.
-/

open Matrix Real

set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace FormalPhys.Wigner

open FormalPhys.Lorentz4

/-- **Massive little group is `O(3)`.** -/
theorem massive_little_group (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsLorentz Λ) (m : ℝ)
    (hm : m ≠ 0) (hfix : Λ.mulVec ![m, 0, 0, 0] = ![m, 0, 0, 0]) :
    (∀ i, Λ i 0 = if i = 0 then 1 else 0) ∧ (∀ j, j ≠ 0 → Λ 0 j = 0) ∧
    (∀ i j : Fin 3, ∑ k : Fin 3, Λ k.succ i.succ * Λ k.succ j.succ = if i = j then 1 else 0) := by
  have hcol : ∀ i, Λ i 0 = if i = 0 then 1 else 0 := by
    intro i
    have h := congrFun hfix i
    simp [Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_four] at h
    fin_cases i <;> simp at h ⊢ <;> first
      | exact mul_right_cancel₀ hm (by simpa using h)
      | exact (mul_eq_zero.mp h).resolve_right hm
  have hE : ∀ i j, ∑ k, Λ k i * (if k = 0 then 1 else -1) * Λ k j =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
    intro i j
    rw [← lorentz_entry, hΛ]; simp [η4, diagonal_apply]
  refine ⟨hcol, fun j hj => ?_, fun i j => ?_⟩
  · have h := hE 0 j
    rw [Fin.sum_univ_four] at h
    simp [hcol, Ne.symm hj] at h
    exact h
  · have hrow : ∀ j : Fin 4, j ≠ 0 → Λ 0 j = 0 := by
      intro j hj
      have h := hE 0 j
      rw [Fin.sum_univ_four] at h
      simp [hcol, Ne.symm hj] at h
      exact h
    have h := hE i.succ j.succ
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.succ_ne_zero, if_false, if_true, hrow i.succ (Fin.succ_ne_zero _),
      zero_mul, zero_add, Fin.succ_inj] at h
    have : ∑ k : Fin 3, Λ k.succ i.succ * -1 * Λ k.succ j.succ =
        -∑ k : Fin 3, Λ k.succ i.succ * Λ k.succ j.succ := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring
    rw [this] at h
    split_ifs at h ⊢ <;> linarith

/-- A spatial rotation `diag(1, R)` with `RᵀR = 1` is Lorentz and fixes the rest momentum. -/
theorem rotation_fixes (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) (m : ℝ) :
    let Λ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => R i' j') j) i
    IsLorentz Λ ∧ Λ.mulVec ![m, 0, 0, 0] = ![m, 0, 0, 0] := by
  intro Λ
  constructor
  · unfold IsLorentz
    ext i j
    rw [lorentz_entry, Fin.sum_univ_succ]
    have hRe : ∀ a b : Fin 3, ∑ k : Fin 3, R k a * R k b = if a = b then 1 else 0 := by
      intro a b
      have := congrFun (congrFun hR a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [Λ, η4, diagonal_apply, Fin.succ_ne_zero]
    all_goals (try rw [hRe])
    all_goals (split_ifs <;> simp_all [Fin.succ_inj, Fin.succ_ne_zero, eq_comm])
  · ext i
    refine Fin.cases ?_ (fun i' => ?_) i <;>
      simp [Λ, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_succ]
    fin_cases i' <;> rfl

/-- Null rotation `N(α, β)`, columns/rows ordered `(t, x, y, z)`. -/
noncomputable def N (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := (α ^ 2 + β ^ 2) / 2
  !![1 + s, α, β, -s; α, 1, 0, -α; β, 0, 1, -β; s, α, β, 1 - s]

theorem null_rotation_lorentz (α β : ℝ) : IsLorentz (N α β) := by
  unfold IsLorentz
  ext i j; rw [lorentz_entry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [N, η4, diagonal_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem null_rotation_fixes (α β : ℝ) : (N α β).mulVec ![1, 0, 0, 1] = ![1, 0, 0, 1] := by
  ext i; fin_cases i <;>
    simp [N, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_four, Matrix.vecHead,
      Matrix.vecTail] <;> ring

/-- **Null rotations compose like translations of the plane** (`ISO(2)`). -/
theorem null_rotation_add (α β α' β' : ℝ) : N α β * N α' β' = N (α + α') (β + β') := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [N, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem rotZ_fixes_null (θ : ℝ) : (rotZ θ).mulVec ![1, 0, 0, 1] = ![1, 0, 0, 1] := by
  ext i; fin_cases i <;>
    simp [rotZ, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_four, Matrix.vecHead,
      Matrix.vecTail]

end FormalPhys.Wigner
