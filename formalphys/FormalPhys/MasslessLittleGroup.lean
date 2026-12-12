import FormalPhys.Helicity
import FormalPhys.InducedRep

/-!
# The massless little group is exactly `E(2)` (up to one reflection)

For the light-like momentum `k = (1, 0, 0, 1)`, `Helicity.lean` shows that every
`E(θ, α, β) = S(α, β) R(θ)` is a Lorentz transformation fixing `k`. Here the converse:

* `null_stabilizer`: **every Lorentz matrix fixing `k` is `E(θ, α, β)` or
  `E(θ, α, β) P`**, with `P = diag(1, 1, −1, 1)` the reflection `y ↦ −y`; the parameters are
  read off as `α = Λ₁₀`, `β = Λ₂₀`, `(cos θ, sin θ) = (Λ₁₁, Λ₂₁)`;
* `null_stabilizer_proper`: if moreover `det Λ = 1`, then **`Λ = E(θ, α, β)`**: the proper
  massless little group is the Euclidean group `E(2)`, which is why massless particles are
  classified by Wigner's helicity characters (`det S = 1` follows from `S = S(α/2, β/2)²` and
  `det² = 1` for Lorentz matrices);
* `wigner_null`: for proper standard transformations `L(q) k = q` on light-like momenta, **every
  massless Wigner rotation `W(Λ, p) = L(Λp)⁻¹ Λ L(p)` of a proper `Λ` lies in `E(2)`**;
* `chi`, `chi_E`: the helicity character `(W₁₁ + iW₂₁)^h = e^{ihθ}` read off the matrix;
* `helicity_cocycle`: **`χ_h(W(Λ₂Λ₁, p)) = χ_h(W(Λ₂, Λ₁p)) χ_h(W(Λ₁, p))`**, with unit modulus
  (`chi_wigner_abs`);
* `Uh_mul`: **Wigner's massless representation of helicity `h`,
  `(U(Λ)ψ)(p) = χ_h(W(Λ, Λ⁻¹p)) ψ(Λ⁻¹p)`, obeys the group law `U(Λ₂)U(Λ₁) = U(Λ₂Λ₁)`**; its
  unitarity on `L²(d³p/|p|)` is `InducedUnitary.inner_preserved` with these unit phases.
-/

open Matrix Real

namespace FormalPhys.MasslessLittleGroup

open FormalPhys.Lorentz4 FormalPhys.LittleGroup FormalPhys.Helicity

/-- The reflection `y ↦ −y`. -/
def Py : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- `E(θ, α, β)` written out (`c = cos θ`, `s = sin θ`, `ζ = (α² + β²)/2`). -/
noncomputable def Eexp (c s α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + (α ^ 2 + β ^ 2) / 2, α * c + β * s, -α * s + β * c, -((α ^ 2 + β ^ 2) / 2);
     α, c, -s, -α;
     β, s, c, -β;
     (α ^ 2 + β ^ 2) / 2, α * c + β * s, -α * s + β * c, 1 - (α ^ 2 + β ^ 2) / 2]

theorem E_eq (θ α β : ℝ) : E θ α β = Eexp (cos θ) (sin θ) α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, S, rotZ, Eexp, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead,
      Matrix.vecTail]

theorem E_Py_eq (θ α β : ℝ) : E θ α β * Py = Eexp (cos θ) (sin θ) α β * Py := by rw [E_eq]

theorem Eexp_Py (c s α β : ℝ) : Eexp c s α β * Py =
    !![1 + (α ^ 2 + β ^ 2) / 2, α * c + β * s, -(-α * s + β * c), -((α ^ 2 + β ^ 2) / 2);
       α, c, s, -α;
       β, s, -c, -β;
       (α ^ 2 + β ^ 2) / 2, α * c + β * s, -(-α * s + β * c), 1 - (α ^ 2 + β ^ 2) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Eexp, Py, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]

theorem stab_eqs {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ) (i j : Fin 4) :
    Λ 0 i * Λ 0 j - Λ 1 i * Λ 1 j - Λ 2 i * Λ 2 j - Λ 3 i * Λ 3 j = η4 i j := by
  have := congrFun (congrFun hΛ i) j
  rw [lorentz_entry, Fin.sum_univ_four] at this
  simp at this
  linarith

/-- **The massless little group:** a Lorentz matrix fixing `k = (1,0,0,1)` is `E(θ, α, β)`
or `E(θ, α, β) P`. -/
theorem null_stabilizer {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ)
    (hfix : Λ *ᵥ kNull = kNull) :
    ∃ θ α β : ℝ, Λ = E θ α β ∨ Λ = E θ α β * Py := by
  have fx : ∀ i, Λ i 0 + Λ i 3 = kNull i := fun i => by
    have := congrFun hfix i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, kNull] using this
  have f0 : Λ 0 3 = 1 - Λ 0 0 := by have := fx 0; simp [kNull] at this; linarith
  have f1 : Λ 1 3 = -Λ 1 0 := by have := fx 1; simp [kNull] at this; linarith
  have f2 : Λ 2 3 = -Λ 2 0 := by have := fx 2; simp [kNull] at this; linarith
  have f3 : Λ 3 3 = 1 - Λ 3 0 := by have := fx 3; simp [kNull] at this; linarith
  have L00 := stab_eqs hΛ 0 0
  have L03 := stab_eqs hΛ 0 3
  have L10 := stab_eqs hΛ 1 0
  have L13 := stab_eqs hΛ 1 3
  have L20 := stab_eqs hΛ 2 0
  have L23 := stab_eqs hΛ 2 3
  have L11 := stab_eqs hΛ 1 1
  have L22 := stab_eqs hΛ 2 2
  have L12 := stab_eqs hΛ 1 2
  have ed : ∀ i j : Fin 4, i ≠ j → η4 i j = 0 := fun i j h => diagonal_apply_ne _ h
  have e0 : η4 0 0 = 1 := by simp [η4]
  have e1 : η4 1 1 = -1 := by rw [η4, diagonal_apply_eq, if_neg (by decide)]
  have e2 : η4 2 2 = -1 := by rw [η4, diagonal_apply_eq, if_neg (by decide)]
  rw [e0] at L00
  rw [e1] at L11
  rw [e2] at L22
  rw [ed _ _ (by decide)] at L03 L10 L13 L20 L23 L12
  rw [f0, f1, f2, f3] at L03 L13 L23
  set α := Λ 1 0
  set β := Λ 2 0
  set c := Λ 1 1
  set s := Λ 2 1
  set d := Λ 1 2
  set e := Λ 2 2
  have F3 : Λ 0 0 - Λ 3 0 = 1 := by linear_combination L03 + L00
  have F1 : Λ 0 1 = Λ 3 1 := by linear_combination L13 + L10
  have F2 : Λ 0 2 = Λ 3 2 := by linear_combination L23 + L20
  have u0 : Λ 0 0 = 1 + (α ^ 2 + β ^ 2) / 2 := by
    linear_combination (1 / 2) * L00 - (1 / 2) * (Λ 0 0 + Λ 3 0) * F3 + (1 / 2) * F3
  have u3 : Λ 3 0 = (α ^ 2 + β ^ 2) / 2 := by linear_combination u0 - F3
  have c1 : Λ 0 1 = α * c + β * s := by linear_combination L10 - Λ 0 1 * F3 - Λ 3 0 * F1
  have c2 : Λ 0 2 = α * d + β * e := by linear_combination L20 - Λ 0 2 * F3 - Λ 3 0 * F2
  have n1 : c ^ 2 + s ^ 2 = 1 := by linear_combination -L11 + (Λ 0 1 + Λ 3 1) * F1
  have n2 : d ^ 2 + e ^ 2 = 1 := by linear_combination -L22 + (Λ 0 2 + Λ 3 2) * F2
  have o12 : c * d + s * e = 0 := by linear_combination -L12 + Λ 0 1 * F2 + Λ 3 2 * F1
  set l := e * c - d * s with hl
  have hd : d = -l * s := by linear_combination (-d) * n1 + c * o12
  have he : e = l * c := by linear_combination (-e) * n1 + s * o12
  have hl2 : l ^ 2 = 1 := by linear_combination (d ^ 2 + e ^ 2) * n1 + n2 - (c * d + s * e) * o12
  obtain ⟨θ, hθ⟩ := (Complex.abs_eq_one_iff (⟨c, s⟩ : ℂ)).1 (by
    rw [Complex.abs_apply, Complex.normSq_mk, Real.sqrt_eq_one]; linear_combination n1)
  have hcos : cos θ = c := by
    have := congrArg Complex.re hθ
    rw [Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hsin : sin θ = s := by
    have := congrArg Complex.im hθ
    rw [Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  refine ⟨θ, α, β, ?_⟩
  have hl' : l = 1 ∨ l = -1 := by
    have : (l - 1) * (l + 1) = 0 := by linear_combination hl2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hl' with h1 | h1
  · left
    rw [h1] at hd he
    rw [E_eq, hcos, hsin]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Eexp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_fin_const] <;>
      first
      | rfl
      | linear_combination u0
      | linear_combination u3
      | linear_combination c1
      | linear_combination -F1 + c1
      | linear_combination c2 + α * hd + β * he
      | linear_combination -F2 + c2 + α * hd + β * he
      | linear_combination hd
      | linear_combination he
      | linear_combination f0 - u0
      | linear_combination f1
      | linear_combination f2
      | linear_combination f3 - u3
  · right
    rw [h1] at hd he
    rw [E_Py_eq, hcos, hsin, Eexp_Py]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_fin_const] <;>
      first
      | rfl
      | linear_combination u0
      | linear_combination u3
      | linear_combination c1
      | linear_combination -F1 + c1
      | linear_combination c2 + α * hd + β * he
      | linear_combination -F2 + c2 + α * hd + β * he
      | linear_combination hd
      | linear_combination he
      | linear_combination f0 - u0
      | linear_combination f1
      | linear_combination f2
      | linear_combination f3 - u3

/-! ### Determinants and the proper little group -/

theorem det_Py : Py.det = -1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Py, Matrix.vecHead, Matrix.vecTail]

theorem det_η4' : η4.det = -1 := by
  simp [η4, det_diagonal, Fin.prod_univ_four]

/-- A Lorentz matrix has `det² = 1`. -/
theorem det_sq_of_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (h : IsLorentz Λ) : Λ.det ^ 2 = 1 := by
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_η4'] at this
  linear_combination -this

theorem det_S (α β : ℝ) : (S α β).det = 1 := by
  have hsq : S α β = S (α / 2) (β / 2) * S (α / 2) (β / 2) := by
    rw [null_add]; congr 1 <;> ring
  have hnn : 0 ≤ (S α β).det := by rw [hsq, det_mul]; exact mul_self_nonneg _
  have h2 := det_sq_of_lorentz (null_lorentz α β)
  nlinarith

theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 := by
  have h := sin_sq_add_cos_sq θ
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, rotZ, Matrix.vecHead, Matrix.vecTail]
  linear_combination h

theorem det_E (θ α β : ℝ) : (E θ α β).det = 1 := by
  rw [E, det_mul, det_S, det_rotZ, one_mul]

/-- **The proper massless little group is `E(2)`:** a Lorentz matrix of determinant `1` fixing
`k = (1,0,0,1)` is `E(θ, α, β)`. -/
theorem null_stabilizer_proper {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ)
    (hfix : Λ *ᵥ kNull = kNull) (hdet : Λ.det = 1) : ∃ θ α β : ℝ, Λ = E θ α β := by
  obtain ⟨θ, α, β, h | h⟩ := null_stabilizer hΛ hfix
  · exact ⟨θ, α, β, h⟩
  · rw [h, det_mul, det_E, det_Py] at hdet; norm_num at hdet

/-! ### Massless Wigner rotations and the helicity cocycle -/

open FormalPhys.Poincare FormalPhys.InducedRep

theorem det_linv (M : Matrix (Fin 4) (Fin 4) ℝ) : (linv M).det = M.det := by
  rw [linv, det_mul, det_mul, det_transpose, det_η4']; ring

variable {L : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {C : Set (Fin 4 → ℝ)}

/-- **Massless Wigner rotations lie in `E(2)`:** for proper standard transformations
`L q k = q` on a set `C` of light-like momenta, `W(Λ, p) = L(Λp)⁻¹ Λ L(p) = E(θ, α, β)`. -/
theorem wigner_null (hL : ∀ q ∈ C, IsLorentz (L q) ∧ (L q).det = 1 ∧ L q *ᵥ kNull = q)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ) (hdet : Λ.det = 1) {p : Fin 4 → ℝ}
    (hp : p ∈ C) (hΛp : Λ *ᵥ p ∈ C) : ∃ θ α β : ℝ, W L Λ p = E θ α β := by
  obtain ⟨h1, h2, h3⟩ := hL _ hΛp
  obtain ⟨g1, g2, g3⟩ := hL _ hp
  apply null_stabilizer_proper
  · exact isLorentz_mul (isLorentz_mul (isLorentz_inv h1) hΛ) g1
  · unfold W
    rw [← mulVec_mulVec, g3, ← mulVec_mulVec]
    calc linv (L (Λ *ᵥ p)) *ᵥ (Λ *ᵥ p) = linv (L (Λ *ᵥ p)) *ᵥ (L (Λ *ᵥ p) *ᵥ kNull) := by
          rw [h3]
      _ = kNull := by rw [mulVec_mulVec, linv_left h1, one_mulVec]
  · rw [W, det_mul, det_mul, det_linv, h2, hdet, g2]; norm_num

theorem wigner_cocycle (hL : ∀ q ∈ C, IsLorentz (L q)) (Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ)
    {p : Fin 4 → ℝ} (hΛ₁p : Λ₁ *ᵥ p ∈ C) :
    W L (Λ₂ * Λ₁) p = W L Λ₂ (Λ₁ *ᵥ p) * W L Λ₁ p := by
  unfold W
  rw [← mulVec_mulVec]
  have h := linv_right (hL _ hΛ₁p)
  calc linv (L (Λ₂ *ᵥ (Λ₁ *ᵥ p))) * (Λ₂ * Λ₁) * L p
      = linv (L (Λ₂ *ᵥ (Λ₁ *ᵥ p))) * Λ₂ * (L (Λ₁ *ᵥ p) * linv (L (Λ₁ *ᵥ p))) * Λ₁ * L p := by
        rw [h, Matrix.mul_one, Matrix.mul_assoc _ Λ₂ Λ₁]
    _ = linv (L (Λ₂ *ᵥ (Λ₁ *ᵥ p))) * Λ₂ * L (Λ₁ *ᵥ p) * (linv (L (Λ₁ *ᵥ p)) * Λ₁ * L p) := by
        simp only [Matrix.mul_assoc]

/-- The helicity character read off a little-group matrix: `(Λ₁₁ + iΛ₂₁)^h = e^{ihθ}`. -/
noncomputable def chi (h : ℤ) (M : Matrix (Fin 4) (Fin 4) ℝ) : ℂ :=
  ((M 1 1 : ℂ) + (M 2 1 : ℂ) * Complex.I) ^ h

theorem chi_E (h : ℤ) (θ α β : ℝ) : chi h (E θ α β) = helicity h θ := by
  rw [E_eq, chi, helicity, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Eexp, Matrix.vecHead, Matrix.vecTail]

theorem chi_mul_E (h : ℤ) (θ₁ α₁ β₁ θ₂ α₂ β₂ : ℝ) :
    chi h (E θ₁ α₁ β₁ * E θ₂ α₂ β₂) = chi h (E θ₁ α₁ β₁) * chi h (E θ₂ α₂ β₂) := by
  rw [E_mul, chi_E, chi_E, chi_E, helicity_mul]

/-- **The helicity cocycle:** `χ_h(W(Λ₂Λ₁, p)) = χ_h(W(Λ₂, Λ₁p)) χ_h(W(Λ₁, p))`. -/
theorem helicity_cocycle (h : ℤ)
    (hL : ∀ q ∈ C, IsLorentz (L q) ∧ (L q).det = 1 ∧ L q *ᵥ kNull = q)
    {Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ} (h₁ : IsLorentz Λ₁) (d₁ : Λ₁.det = 1)
    (h₂ : IsLorentz Λ₂) (d₂ : Λ₂.det = 1) {p : Fin 4 → ℝ} (hp : p ∈ C)
    (hp₁ : Λ₁ *ᵥ p ∈ C) (hp₂ : Λ₂ *ᵥ (Λ₁ *ᵥ p) ∈ C) :
    chi h (W L (Λ₂ * Λ₁) p) = chi h (W L Λ₂ (Λ₁ *ᵥ p)) * chi h (W L Λ₁ p) := by
  rw [wigner_cocycle (fun q hq => (hL q hq).1) Λ₁ Λ₂ hp₁]
  obtain ⟨θ₂, α₂, β₂, e₂⟩ := wigner_null hL h₂ d₂ hp₁ hp₂
  obtain ⟨θ₁, α₁, β₁, e₁⟩ := wigner_null hL h₁ d₁ hp hp₁
  rw [e₁, e₂, chi_mul_E]

/-- The helicity phases of Wigner rotations have modulus one. -/
theorem chi_wigner_abs (h : ℤ)
    (hL : ∀ q ∈ C, IsLorentz (L q) ∧ (L q).det = 1 ∧ L q *ᵥ kNull = q)
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ) (hdet : Λ.det = 1) {p : Fin 4 → ℝ}
    (hp : p ∈ C) (hΛp : Λ *ᵥ p ∈ C) : Complex.abs (chi h (W L Λ p)) = 1 := by
  obtain ⟨θ, α, β, e⟩ := wigner_null hL hΛ hdet hp hΛp
  rw [e, chi_E]; exact helicity_unitary h θ

/-- Wigner's massless representation of helicity `h`:
`(U(Λ)ψ)(p) = χ_h(W(Λ, Λ⁻¹p)) ψ(Λ⁻¹p)`. -/
noncomputable def Uh (L : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (h : ℤ)
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) : ℂ :=
  chi h (W L Λ (linv Λ *ᵥ p)) * ψ (linv Λ *ᵥ p)

/-- **The massless helicity representation obeys the group law** `U(Λ₂)U(Λ₁) = U(Λ₂Λ₁)`. -/
theorem Uh_mul (h : ℤ) (hL : ∀ q ∈ C, IsLorentz (L q) ∧ (L q).det = 1 ∧ L q *ᵥ kNull = q)
    {Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ} (h₁ : IsLorentz Λ₁) (d₁ : Λ₁.det = 1)
    (h₂ : IsLorentz Λ₂) (d₂ : Λ₂.det = 1) (ψ : (Fin 4 → ℝ) → ℂ) {p : Fin 4 → ℝ}
    (hp : p ∈ C) (hp' : linv Λ₂ *ᵥ p ∈ C) (hp'' : linv (Λ₂ * Λ₁) *ᵥ p ∈ C) :
    Uh L h Λ₂ (Uh L h Λ₁ ψ) p = Uh L h (Λ₂ * Λ₁) ψ p := by
  set p' := linv Λ₂ *ᵥ p
  have hpt : linv (Λ₂ * Λ₁) *ᵥ p = linv Λ₁ *ᵥ p' := by
    simp only [p', linv_mul, mulVec_mulVec]
  have hback : Λ₁ *ᵥ (linv Λ₁ *ᵥ p') = p' := by
    rw [mulVec_mulVec, linv_right h₁, one_mulVec]
  have hback2 : Λ₂ *ᵥ p' = p := by
    simp only [p', mulVec_mulVec, linv_right h₂, one_mulVec]
  rw [hpt] at hp''
  simp only [Uh]
  rw [hpt, helicity_cocycle h hL h₁ d₁ h₂ d₂ hp'' (by rw [hback]; exact hp')
    (by rw [hback, hback2]; exact hp), hback]
  ring

end FormalPhys.MasslessLittleGroup
