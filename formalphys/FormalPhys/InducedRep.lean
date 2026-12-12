import FormalPhys.Poincare
import FormalPhys.LittleGroup

/-!
# Wigner's induced representations: massive particles of any spin

Fix the rest momentum `k = (1, 0, 0, 0)`, a set `S` of momenta (a mass shell), and a choice of
**standard boosts** `L q`, Lorentz matrices with `L q k = q` for `q ∈ S`. The
**Wigner rotation** of a Lorentz transformation `Λ` at momentum `p` is

  `W(Λ, p) = L(Λp)⁻¹ Λ L(p)`.

* `wigner_lorentz`, `wigner_fixes`: `W(Λ, p)` is a Lorentz transformation fixing `k`, so it
  lies in the little group;
* `wigner_rotation`: concretely `W(Λ, p) = diag(1, R)` with `Rᵀ R = 1`, i.e. a rotation
  (`LittleGroup.rest_stabilizer`);
* `cocycle`: `W(Λ₂Λ₁, p) = W(Λ₂, Λ₁p) W(Λ₁, p)`;
* `induced_rep_mul`: for **any** multiplicative `D` (a spin representation of the rotation
  group on `ℂ^d`), the induced action on spinor wave functions
  `(U(Λ)ψ)(p) = D(W(Λ, Λ⁻¹p)) ψ(Λ⁻¹p)` obeys the group law `U(Λ₂)U(Λ₁) = U(Λ₂Λ₁)`.
-/

open Matrix

namespace FormalPhys.InducedRep

open FormalPhys.Lorentz4 FormalPhys.Poincare FormalPhys.LittleGroup

variable (L : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)

/-- The Wigner rotation. -/
def W (Λ : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  linv (L (Λ *ᵥ p)) * Λ * L p

variable {L} {S : Set (Fin 4 → ℝ)}
  (hL : ∀ q ∈ S, IsLorentz (L q) ∧ L q *ᵥ kRest = q)
include hL

omit hL in
lemma linv_left {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) : linv Λ * Λ = 1 :=
  (lorentz_inverse h).1

omit hL in
lemma linv_right {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) : Λ * linv Λ = 1 :=
  (lorentz_inverse h).2

theorem wigner_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ) {p : Fin 4 → ℝ}
    (hp : p ∈ S) (hΛp : Λ *ᵥ p ∈ S) : IsLorentz (W L Λ p) :=
  isLorentz_mul (isLorentz_mul (isLorentz_inv (hL _ hΛp).1) hΛ) (hL p hp).1

/-- The Wigner rotation fixes the rest momentum. -/
theorem wigner_fixes (Λ : Matrix (Fin 4) (Fin 4) ℝ) {p : Fin 4 → ℝ}
    (hp : p ∈ S) (hΛp : Λ *ᵥ p ∈ S) : W L Λ p *ᵥ kRest = kRest := by
  obtain ⟨hL1, hL2⟩ := hL _ hΛp
  unfold W
  rw [← mulVec_mulVec, (hL p hp).2, ← mulVec_mulVec]
  calc linv (L (Λ *ᵥ p)) *ᵥ (Λ *ᵥ p) = linv (L (Λ *ᵥ p)) *ᵥ (L (Λ *ᵥ p) *ᵥ kRest) := by
        rw [hL2]
    _ = kRest := by rw [mulVec_mulVec, linv_left hL1, one_mulVec]

/-- **The Wigner rotation is a rotation:** `W(Λ, p) = diag(1, R)` with `Rᵀ R = 1`. -/
theorem wigner_rotation {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ) {p : Fin 4 → ℝ}
    (hp : p ∈ S) (hΛp : Λ *ᵥ p ∈ S) :
    W L Λ p = embed (spatial (W L Λ p)) ∧ (spatial (W L Λ p))ᵀ * spatial (W L Λ p) = 1 := by
  obtain ⟨⟨c0, c1, c2, c3⟩, ⟨r1, r2, r3⟩, horth⟩ :=
    rest_stabilizer (wigner_lorentz hL hΛ hp hΛp) (wigner_fixes hL Λ hp hΛp)
  refine ⟨?_, horth⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embed, spatial, c0, c1, c2, c3, r1, r2, r3] <;> rfl

/-- **The cocycle identity** `W(Λ₂Λ₁, p) = W(Λ₂, Λ₁p) W(Λ₁, p)`. -/
theorem cocycle (Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ) {p : Fin 4 → ℝ} (hΛ₁p : Λ₁ *ᵥ p ∈ S) :
    W L (Λ₂ * Λ₁) p = W L Λ₂ (Λ₁ *ᵥ p) * W L Λ₁ p := by
  unfold W
  rw [← mulVec_mulVec]
  have h := linv_right (hL _ hΛ₁p).1
  calc linv (L (Λ₂ *ᵥ (Λ₁ *ᵥ p))) * (Λ₂ * Λ₁) * L p
      = linv (L (Λ₂ *ᵥ (Λ₁ *ᵥ p))) * Λ₂ * (L (Λ₁ *ᵥ p) * linv (L (Λ₁ *ᵥ p))) * Λ₁ * L p := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc _ Λ₂ Λ₁]
    _ = linv (L (Λ₂ *ᵥ (Λ₁ *ᵥ p))) * Λ₂ * L (Λ₁ *ᵥ p) * (linv (L (Λ₁ *ᵥ p)) * Λ₁ * L p) := by
        simp only [Matrix.mul_assoc]

/-- The induced action on `ℂ^d`-valued wave functions. -/
noncomputable def U {d : ℕ} (D : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℝ) → Fin d → ℂ) (p : Fin 4 → ℝ) : Fin d → ℂ :=
  D (W L Λ (linv Λ *ᵥ p)) *ᵥ ψ (linv Λ *ᵥ p)

omit hL in
lemma U_def {d : ℕ} (D : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℝ) → Fin d → ℂ) (p : Fin 4 → ℝ) :
    U (L := L) D Λ ψ p = D (W L Λ (linv Λ *ᵥ p)) *ᵥ ψ (linv Λ *ᵥ p) := rfl

/-- **The induced representation is a representation:** `U(Λ₂)U(Λ₁) = U(Λ₂Λ₁)`, for every
multiplicative `D`. -/
theorem induced_rep_mul {d : ℕ} (D : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hD : ∀ A B, D (A * B) = D A * D B) {Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h₁ : IsLorentz Λ₁) (ψ : (Fin 4 → ℝ) → Fin d → ℂ) (p : Fin 4 → ℝ)
    (hp' : linv Λ₂ *ᵥ p ∈ S) :
    U (L := L) D Λ₂ (U (L := L) D Λ₁ ψ) p = U (L := L) D (Λ₂ * Λ₁) ψ p := by
  set p' := linv Λ₂ *ᵥ p
  set p'' := linv Λ₁ *ᵥ p'
  have hback : Λ₁ *ᵥ p'' = p' := by
    simp only [p'', mulVec_mulVec, linv_right h₁, one_mulVec]
  have hpt : linv (Λ₂ * Λ₁) *ᵥ p = p'' := by
    simp only [p'', p', linv_mul, mulVec_mulVec]
  rw [U_def, U_def, U_def, hpt, cocycle hL Λ₁ Λ₂ (hback ▸ hp'), hback, hD, mulVec_mulVec]

omit hL in
/-- Standard boosts exist: `boostX φ` carries the rest momentum to `(cosh φ, sinh φ, 0, 0)`;
so `L q = boostX (arsinh q₁)` satisfies the hypotheses on the momenta along `x`. -/
theorem boostX_standard (φ : ℝ) : boostX φ *ᵥ kRest = ![Real.cosh φ, Real.sinh φ, 0, 0] := by
  ext i; fin_cases i <;> simp [boostX, kRest, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

omit hL in
theorem standard_boosts_x :
    let S : Set (Fin 4 → ℝ) := Set.range fun φ : ℝ => ![Real.cosh φ, Real.sinh φ, 0, 0]
    let L : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun q => boostX (Real.arsinh (q 1))
    ∀ q ∈ S, IsLorentz (L q) ∧ L q *ᵥ kRest = q := by
  rintro S L q ⟨φ, rfl⟩
  refine ⟨boostX_lorentz _, ?_⟩
  simp only [L]
  rw [boostX_standard]
  simp [Real.arsinh_sinh]

end FormalPhys.InducedRep
