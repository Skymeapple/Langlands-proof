import FormalPhys.Lorentz4

/-!
# Wigner's little groups

Wigner's classification of particles builds each unitary irreducible representation of the
Poincaré group from a representation of the *little group*, the subgroup of Lorentz
transformations fixing a reference momentum.

* **Massive particles** (`k = (1, 0, 0, 0)`, the rest frame): `rest_stabilizer` shows that a
  Lorentz matrix fixing `k` is block diagonal, `Λ = diag(1, R)`, with `Rᵀ R = 1`; conversely
  `embed R` is a Lorentz transformation fixing `k` for every orthogonal `R`
  (`embed_lorentz`, `embed_fixes`, `embed_mul`). The little group is `O(3)`, whose
  representations give spin.
* **Massless particles** (`k = (1, 0, 0, 1)`): the null rotations `S α β` are Lorentz
  transformations fixing `k` (`null_lorentz`, `null_fixes`) that compose by adding their
  parameters (`null_add`, `null_zero`), and the rotations about the `z` axis fix `k` and act
  on them by rotating `(α, β)` (`rotZ_fixes`, `rotZ_conj`). This is the Euclidean group
  `E(2) = ℝ² ⋊ SO(2)`, whose faithful finite-dimensional unitary representations are trivial
  on the translations, which is why massless particles are labelled by helicity.
-/

open Matrix Real

namespace FormalPhys.LittleGroup

open FormalPhys.Lorentz4

/-- The rest-frame momentum of a unit-mass particle. -/
def kRest : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The spatial block of a `4 × 4` matrix. -/
def spatial (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => Λ i.succ j.succ

/-- **The massive little group is `O(3)`:** a Lorentz matrix fixing the rest-frame momentum
has first column and first row `(1, 0, 0, 0)` and an orthogonal spatial block. -/
theorem rest_stabilizer {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ)
    (hfix : Λ *ᵥ kRest = kRest) :
    (Λ 0 0 = 1 ∧ Λ 1 0 = 0 ∧ Λ 2 0 = 0 ∧ Λ 3 0 = 0) ∧
      (Λ 0 1 = 0 ∧ Λ 0 2 = 0 ∧ Λ 0 3 = 0) ∧ (spatial Λ)ᵀ * spatial Λ = 1 := by
  have c : ∀ i, Λ i 0 = kRest i := fun i => by
    have := congrFun hfix i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, kRest] using this
  have c0 : Λ 0 0 = 1 := by simpa [kRest] using c 0
  have c1 : Λ 1 0 = 0 := by simpa [kRest] using c 1
  have c2 : Λ 2 0 = 0 := by simpa [kRest] using c 2
  have c3 : Λ 3 0 = 0 := by simpa [kRest] using c 3
  have L : ∀ i j, Λ 0 i * Λ 0 j - Λ 1 i * Λ 1 j - Λ 2 i * Λ 2 j - Λ 3 i * Λ 3 j =
      η4 i j := fun i j => by
    have := congrFun (congrFun hΛ i) j
    rw [lorentz_entry, Fin.sum_univ_four] at this
    simp at this
    linarith
  have r : ∀ j, j ≠ 0 → Λ 0 j = 0 := fun j hj => by
    have := L 0 j
    simp [c0, c1, c2, c3, η4, Matrix.diagonal_apply, Ne.symm hj] at this
    linarith
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  have r3 := r 3 (by decide)
  refine ⟨⟨c0, c1, c2, c3⟩, ⟨r1, r2, r3⟩, ?_⟩
  have key : ∀ i j : Fin 3,
      Λ 1 i.succ * Λ 1 j.succ + Λ 2 i.succ * Λ 2 j.succ + Λ 3 i.succ * Λ 3 j.succ =
        if i = j then 1 else 0 := fun i j => by
    have := L i.succ j.succ
    rw [r _ (Fin.succ_ne_zero i), r _ (Fin.succ_ne_zero j)] at this
    by_cases hij : i = j
    · subst hij; simp [η4, Matrix.diagonal_apply, Fin.succ_ne_zero] at this ⊢; linarith
    · have : (i.succ = j.succ) = False := by simp [hij]
      simp [η4, Matrix.diagonal_apply, Fin.succ_ne_zero, hij] at *
      linarith
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have := key i j
  simp only [spatial, Matrix.transpose_apply, Matrix.of_apply] at *
  convert this using 2

/-- `diag(1, R)`. -/
def embed (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, R 0 0, R 0 1, R 0 2;
     0, R 1 0, R 1 1, R 1 2;
     0, R 2 0, R 2 1, R 2 2]

theorem spatial_embed (R : Matrix (Fin 3) (Fin 3) ℝ) : spatial (embed R) = R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Every orthogonal `R` gives a Lorentz transformation. -/
theorem embed_lorentz {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
    IsLorentz (embed R) := by
  have e : ∀ i j, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    rw [← hR, Matrix.mul_apply, Fin.sum_univ_three]; simp
  unfold IsLorentz
  ext i j; rw [lorentz_entry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [embed, η4, Matrix.diagonal_apply, Matrix.vecHead, Matrix.vecTail] <;>
    first
    | (have := e 0 0; simp at this; linarith)
    | (have := e 1 1; simp at this; linarith)
    | (have := e 2 2; simp at this; linarith)
    | (have := e 0 1; simp at this; linarith)
    | (have := e 0 2; simp at this; linarith)
    | (have := e 1 0; simp at this; linarith)
    | (have := e 1 2; simp at this; linarith)

theorem embed_fixes (R : Matrix (Fin 3) (Fin 3) ℝ) : embed R *ᵥ kRest = kRest := by
  ext i; fin_cases i <;> simp [embed, kRest, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem embed_mul (R S : Matrix (Fin 3) (Fin 3) ℝ) : embed (R * S) = embed R * embed S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, Matrix.vecHead,
      Matrix.vecTail]

/-- The reference light-like momentum `(1, 0, 0, 1)`. -/
def kNull : Fin 4 → ℝ := ![1, 0, 0, 1]

/-- Wigner's null rotations, the "translations" of the massless little group `E(2)`. -/
noncomputable def S (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ζ := (α ^ 2 + β ^ 2) / 2
  !![1 + ζ, α, β, -ζ;
     α, 1, 0, -α;
     β, 0, 1, -β;
     ζ, α, β, 1 - ζ]

theorem null_lorentz (α β : ℝ) : IsLorentz (S α β) := by
  unfold IsLorentz
  ext i j; rw [lorentz_entry, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [S, η4, Matrix.diagonal_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem null_fixes (α β : ℝ) : S α β *ᵥ kNull = kNull := by
  ext i; fin_cases i <;>
    simp [S, kNull, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem null_add (α β γ δ : ℝ) : S α β * S γ δ = S (α + γ) (β + δ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem null_zero : S 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.one_apply, Matrix.vecHead, Matrix.vecTail]

theorem rotZ_fixes (θ : ℝ) : rotZ θ *ᵥ kNull = kNull := by
  ext i; fin_cases i <;> simp [rotZ, kNull, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `rotZ (-θ)` is the inverse of `rotZ θ`. -/
theorem rotZ_inv (θ : ℝ) : rotZ θ * rotZ (-θ) = 1 := by
  have h := sin_sq_add_cos_sq θ
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.one_apply, cos_neg, sin_neg, Matrix.vecHead, Matrix.vecTail] <;>
    first | ring1 | linear_combination h

/-- Rotations about `z` intertwine the null rotations, rotating their parameters. -/
theorem rotZ_intertwine (θ α β : ℝ) :
    rotZ θ * S α β = S (α * cos θ - β * sin θ) (α * sin θ + β * cos θ) * rotZ θ := by
  have h := sin_sq_add_cos_sq θ
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [S, rotZ, Matrix.vecHead, Matrix.vecTail] <;>
    first
    | ring1
    | linear_combination (α ^ 2 + β ^ 2) / 2 * h
    | linear_combination -(α ^ 2 + β ^ 2) / 2 * h
    | linear_combination α * h
    | linear_combination -α * h
    | linear_combination β * h
    | linear_combination -β * h

/-- The rotations act on the null rotations by rotating their parameters: the little group
of a light-like momentum is the Euclidean group `E(2) = ℝ² ⋊ SO(2)`. -/
theorem rotZ_conj (θ α β : ℝ) :
    rotZ θ * S α β * rotZ (-θ) =
      S (α * cos θ - β * sin θ) (α * sin θ + β * cos θ) := by
  rw [rotZ_intertwine, Matrix.mul_assoc, rotZ_inv, Matrix.mul_one]

end FormalPhys.LittleGroup
