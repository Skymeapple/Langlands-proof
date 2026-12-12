import Mathlib

/-!
# Maxwell's equations in differential-form language (Minkowski space, components)

On `ℝ⁴` with `η = diag(1, −1, −1, −1)`:

* the Levi-Civita symbol `ε` (computable, from the inversion count) and the **Hodge star** on
  2-forms, `(⋆F)_{μν} = ½ ε_{μνρσ} F^{ρσ}`;
* `⋆⋆F = −F` for every antisymmetric `F` (`hodge_hodge`), the Lorentzian sign;
* with `F_{0i} = Eᵢ`, `F_{ij} = −ε_{ijk}B_k`, the dual exchanges the fields,
  `(⋆F)_{0i} = −Bᵢ` (`dual_electric`): electric–magnetic duality;
* the two Lorentz invariants `½F_{μν}F^{μν} = B² − E²` and `¼F_{μν}(⋆F)^{μν} = E·B`
  (`invariant_FF`, `invariant_FdualF`);
* **inhomogeneous equations and charge conservation:** if `J^ν = ∂_μ F^{μν}` (the component
  form of `d⋆F = ⋆J`) for a `C²` antisymmetric field, then `∂_ν J^ν = 0`
  (`charge_conservation`). This is `d(⋆J) = dd⋆F = 0`, from the symmetry of second
  derivatives. The homogeneous equations `dF = 0` are `Gauge.bianchi`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace FormalPhys.MaxwellForms

open Finset

/-- Minkowski metric (diagonal). -/
def η (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

/-- Levi-Civita symbol: `0` on repeated indices, else the sign `(−1)^{inversions}`. -/
def εZ (a b c d : Fin 4) : ℤ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0 else
    (-1) ^ ((if b < a then 1 else 0) + (if c < a then 1 else 0) + (if d < a then 1 else 0) +
      (if c < b then 1 else 0) + (if d < b then 1 else 0) + (if d < c then 1 else 0) : ℕ)

def ε (a b c d : Fin 4) : ℝ := εZ a b c d

/-- Raise both indices. -/
def up (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ := η μ * η ν * F μ ν

/-- Hodge dual of a 2-form. -/
def hodge (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1/2 : ℝ) * ∑ ρ, ∑ σ, ε μ ν ρ σ * up F ρ σ

/-- The field-strength tensor built from `E` and `B`. -/
def Fm (E B : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  !![0, E 0, E 1, E 2;
     -E 0, 0, -B 2, B 1;
     -E 1, B 2, 0, -B 0;
     -E 2, -B 1, B 0, 0]

set_option maxHeartbeats 4000000 in
/-- **Electric–magnetic duality:** `⋆F(E, B) = F(−B, E)`. -/
theorem hodge_Fm (E B : Fin 3 → ℝ) : hodge (Fm E B) = Fm (-B) E := by
  funext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [hodge, Fin.sum_univ_four, ε, εZ, up, η, Fm] <;> ring

/-- Every antisymmetric `F` is `Fm E B` for its electric and magnetic components. -/
theorem eq_Fm (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F μ ν = -F ν μ) :
    F = Fm ![F 0 1, F 0 2, F 0 3] ![F 3 2, F 1 3, F 2 1] := by
  have hd : ∀ μ, F μ μ = 0 := fun μ => by linarith [hF μ μ]
  funext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [Fm, hd] <;> linarith [hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3]

/-- **`⋆⋆ = −1` on 2-forms in Lorentzian signature.** -/
theorem hodge_hodge (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F μ ν = -F ν μ) :
    hodge (hodge F) = fun μ ν => -F μ ν := by
  rw [eq_Fm F hF, hodge_Fm, hodge_Fm]
  funext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [Fm]

/-- The dual's electric part is minus the magnetic field. -/
theorem dual_electric (E B : Fin 3 → ℝ) :
    hodge (Fm E B) 0 1 = -B 0 ∧ hodge (Fm E B) 0 2 = -B 1 ∧ hodge (Fm E B) 0 3 = -B 2 := by
  rw [hodge_Fm]; simp [Fm]

/-- **First invariant:** `½ F_{μν}F^{μν} = B² − E²`. -/
theorem invariant_FF (E B : Fin 3 → ℝ) :
    (1/2 : ℝ) * ∑ μ, ∑ ν, Fm E B μ ν * up (Fm E B) μ ν =
      (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) - (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) := by
  simp [Fin.sum_univ_four, Fm, up, η]; ring

/-- **Second invariant:** `¼ F_{μν}(⋆F)^{μν} = E·B`. -/
theorem invariant_FdualF (E B : Fin 3 → ℝ) :
    (1/4 : ℝ) * ∑ μ, ∑ ν, Fm E B μ ν * up (hodge (Fm E B)) μ ν =
      E 0 * B 0 + E 1 * B 1 + E 2 * B 2 := by
  rw [hodge_Fm]
  simp [Fin.sum_univ_four, Fm, up, η]; ring

/-! ### Inhomogeneous equations and charge conservation -/

/-- Partial derivative `∂_μ`. -/
def pd (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

theorem pd_differentiable {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4) :
    Differentiable ℝ (pd μ f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (h1.differentiable le_rfl).clm_apply (differentiable_const _)

/-- **Mixed partials commute** for `C²` functions. -/
theorem pd_comm {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    pd ν (pd μ f) x = pd μ (pd ν f) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) := h1.differentiable le_rfl
  have hf1 : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    ((hf.differentiable (by norm_num)) y).hasFDerivAt
  have hx := (hd x).hasFDerivAt
  have key : ∀ α β, pd β (pd α f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single β 1) (Pi.single α 1) := by
    intro α β
    have := hx.clm_apply (hasFDerivAt_const (Pi.single α (1 : ℝ)) x)
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single α 1)) x (Pi.single β 1) = _
    rw [this.fderiv]
    simp
  rw [key, key]
  exact second_derivative_symmetric hf1 hx _ _

theorem pd_neg (μ : Fin 4) (g : (Fin 4 → ℝ) → ℝ) :
    pd μ (fun z => -g z) = fun y => -pd μ g y := by
  funext y; simp [pd, fderiv_neg]

/-- **Charge conservation from `d² = 0`.** If the current is defined by the inhomogeneous
Maxwell equations `J^ν = ∂_μ F^{μν}` for a `C²` antisymmetric field, it is conserved:
`∂_ν J^ν = 0`. -/
theorem charge_conservation (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hF : ∀ μ ν, ContDiff ℝ 2 fun x => F x μ ν) (hanti : ∀ x μ ν, F x μ ν = -F x ν μ)
    (x : Fin 4 → ℝ) :
    ∑ ν, pd ν (fun y => ∑ μ, pd μ (fun z => F z μ ν) y) x = 0 := by
  have hsum : ∀ ν, pd ν (fun y => ∑ μ, pd μ (fun z => F z μ ν) y) x =
      ∑ μ, pd ν (pd μ (fun z => F z μ ν)) x := by
    intro ν
    show fderiv ℝ (fun y => ∑ μ ∈ Finset.univ, pd μ (fun z => F z μ ν) y) x (Pi.single ν 1) =
      ∑ μ, fderiv ℝ (pd μ (fun z => F z μ ν)) x (Pi.single ν 1)
    rw [fderiv_sum (fun μ _ => (pd_differentiable (hF μ ν) μ) x)]
    simp [ContinuousLinearMap.sum_apply]
  simp only [hsum]
  have hneg : ∀ μ ν, (fun z => F z μ ν) = fun z => -F z ν μ := fun μ ν =>
    funext fun z => hanti z μ ν
  set S := ∑ ν, ∑ μ, pd ν (pd μ (fun z => F z μ ν)) x with hS
  have : S = -S := by
    calc S = ∑ ν, ∑ μ, pd μ (pd ν (fun z => F z μ ν)) x := by
            rw [hS]; congr 1; ext ν; congr 1; ext μ; exact pd_comm (hF μ ν) μ ν x
      _ = ∑ μ, ∑ ν, pd μ (pd ν (fun z => F z μ ν)) x := Finset.sum_comm
      _ = ∑ μ, ∑ ν, -pd μ (pd ν (fun z => F z ν μ)) x := by
            congr 1; ext μ; congr 1; ext ν
            rw [hneg μ ν, pd_neg, pd_neg]
      _ = -S := by rw [hS]; simp [Finset.sum_neg_distrib]
  linarith

end FormalPhys.MaxwellForms

end
