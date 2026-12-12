import Mathlib

/-!
# Weyl character orthonormality for `U(n)`, every `n`

On the maximal torus `Tⁿ = (ℝ/2πℤ)ⁿ` of `U(n)`, the Weyl character of the highest weight `λ`
is `χ_λ = a_{λ+ρ}/a_ρ`, where `a_α(x) = Σ_σ sgn σ ∏ᵢ e^{i α_{σ(i)} xᵢ}` is the alternant and
`ρ = (n − 1, …, 1, 0)`. The Weyl integration formula weights the torus with
`|a_ρ|²/(n!(2π)ⁿ)`, so `∫ χ_λ χ̄_μ dμ_Weyl = (n!(2π)ⁿ)⁻¹ ∫ a_{λ+ρ} ā_{μ+ρ}`. This module proves,
for **every rank `n`**:

* `integral_fourier`: `∫_{𝕋} e^{ikx} dx = 2π δ_{k0}`;
* `alt_mul_conj`: `a_α ā_β = Σ_{σ,τ} sgn σ sgn τ ∏ᵢ e^{i(α_{σ i} − β_{τ i})xᵢ}`;
* `perm_rigid`: for strictly decreasing `α`, `β`, `α ∘ σ = β ∘ τ` forces `α = β`, `σ = τ`;
* `alt_orthogonality`: **`∫_{Tⁿ} a_α ā_β = n!(2π)ⁿ δ_{αβ}`** for strictly decreasing `α`, `β`;
* `dominant_strictAnti`, `weyl_orthonormal`: for dominant weights `λ, μ` (weakly decreasing),
  `(n!(2π)ⁿ)⁻¹ ∫ a_{λ+ρ} ā_{μ+ρ} = δ_{λμ}`: **the Weyl characters of `U(n)` are orthonormal for
  the Weyl integration measure**.
-/

open Complex MeasureTheory Equiv

noncomputable section

namespace FormalPhys.WeylUn

instance factTwoPi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The circle `ℝ/2πℤ`. -/
abbrev 𝕋 := AddCircle (2 * Real.pi)

/-- **Circle integral of a character:** `∫ e^{ikx} = 2π δ_{k0}`. -/
theorem integral_fourier (k : ℤ) :
    ∫ x : 𝕋, fourier k x = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  simp_rw [fourier_coe_apply]
  have e : ∀ x : ℝ, 2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ)
      = ((k : ℂ) * I) * x := by
    intro x
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp; ring
  simp_rw [e]
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * I * ((0 + 2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * I * ((0 + 2 * Real.pi : ℝ) : ℂ) = k * (2 * Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

variable {n : ℕ}

/-- The alternant `a_α(x) = Σ_σ sgn σ ∏ᵢ e^{i α_{σ(i)} xᵢ}`. -/
def alt (α : Fin n → ℤ) (x : Fin n → 𝕋) : ℂ :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℂ) * ∏ i, fourier (α (σ i)) (x i)

/-- The monomial `∏ᵢ e^{i kᵢ xᵢ}`. -/
def mono (k : Fin n → ℤ) (x : Fin n → 𝕋) : ℂ := ∏ i, fourier (k i) (x i)

theorem alt_mul_conj (α β : Fin n → ℤ) (x : Fin n → 𝕋) :
    alt α x * (starRingEnd ℂ) (alt β x) = ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
      ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) *
        mono (fun i => α (σ i) - β (τ i)) x := by
  unfold alt mono
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_prod, map_intCast]
  have : ∀ i, fourier (α (σ i) - β (τ i)) (x i)
      = fourier (α (σ i)) (x i) * (starRingEnd ℂ) (fourier (β (τ i)) (x i)) := fun i => by
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
  simp_rw [this, Finset.prod_mul_distrib]
  ring

theorem continuous_mono (k : Fin n → ℤ) : Continuous (mono k) :=
  continuous_finset_prod _ fun i _ => (fourier (k i)).continuous.comp (continuous_apply i)

theorem integrable_mono (k : Fin n → ℤ) : Integrable (mono k) :=
  (continuous_mono k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `∫_{Tⁿ} ∏ e^{i kᵢ xᵢ} = (2π)ⁿ δ_{k0}`. -/
theorem integral_mono (k : Fin n → ℤ) :
    ∫ x, mono k x = if k = 0 then ((2 * Real.pi : ℝ) : ℂ) ^ n else 0 := by
  unfold mono
  rw [integral_fintype_prod_eq_prod (Fin n) (fun i (y : 𝕋) => fourier (k i) y)]
  simp_rw [integral_fourier]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact propext ⟨fun h => funext fun i => h i (Finset.mem_univ _), fun h i _ => congrFun h i⟩

/-- **Rigidity:** for strictly decreasing `α, β`, `α ∘ σ = β ∘ τ` forces `α = β` and `σ = τ`. -/
theorem perm_rigid {α β : Fin n → ℤ} (hα : StrictAnti α) (hβ : StrictAnti β)
    {σ τ : Perm (Fin n)} (h : ∀ i, α (σ i) = β (τ i)) : α = β ∧ σ = τ := by
  set π : Perm (Fin n) := τ.symm.trans σ
  have hb : ∀ j, β j = α (π j) := fun j => by
    have := h (τ.symm j); simp only [Equiv.apply_symm_apply] at this
    simp [π, this]
  have hmono : StrictMono π := fun j k hjk => by
    have := hβ hjk
    rw [hb, hb] at this
    exact hα.lt_iff_lt.1 this
  haveI : WellFoundedLT (Fin n) := Finite.to_wellFoundedLT
  have hid : (π : Fin n → Fin n) = id :=
    (hmono.range_inj strictMono_id).1 (by simp [Set.range_iff_surjective.2 π.surjective])
  have hαβ : α = β := funext fun j => by rw [hb j, hid]; rfl
  refine ⟨hαβ, ?_⟩
  ext i
  have := congrFun hid (τ i)
  simp [π] at this
  rw [this]

/-- **Weyl orthogonality of alternants:** `∫_{Tⁿ} a_α ā_β = n!(2π)ⁿ δ_{αβ}`. -/
theorem alt_orthogonality {α β : Fin n → ℤ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    ∫ x, alt α x * (starRingEnd ℂ) (alt β x)
      = if α = β then (n.factorial : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n else 0 := by
  simp_rw [alt_mul_conj]
  rw [integral_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ =>
    (integrable_mono _).const_mul _]
  simp_rw [integral_finset_sum _ fun _ _ => (integrable_mono _).const_mul _,
    integral_mul_left, integral_mono]
  have key : ∀ σ τ : Perm (Fin n), ((fun i => α (σ i) - β (τ i)) = 0) ↔ (α = β ∧ σ = τ) := by
    intro σ τ
    constructor
    · intro h0
      exact perm_rigid hα hβ fun i => sub_eq_zero.1 (congrFun h0 i)
    · rintro ⟨rfl, rfl⟩; funext i; simp
  simp_rw [key]
  split_ifs with hab
  · simp only [hab, true_and, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hs : ∀ σ : Perm (Fin n),
        ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n
          = ((2 * Real.pi : ℝ) : ℂ) ^ n := fun σ => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    simp_rw [hs]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · simp [hab]

/-- The Weyl vector `ρ = (n − 1, …, 1, 0)`. -/
def ρ (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - i

theorem dominant_strictAnti {lam : Fin n → ℤ} (hl : Antitone lam) :
    StrictAnti (fun i => lam i + ρ n i) := fun i j hij => by
  have h1 := hl hij.le
  have h2 : (i : ℤ) < j := by exact_mod_cast hij
  simp only [ρ]; linarith

/-- **The Weyl characters of `U(n)` are orthonormal** for the Weyl integration measure:
`(n!(2π)ⁿ)⁻¹ ∫ a_{λ+ρ} ā_{μ+ρ} = δ_{λμ}` for dominant weights `λ, μ`. -/
theorem weyl_orthonormal {lam mu : Fin n → ℤ} (hl : Antitone lam) (hm : Antitone mu) :
    ((n.factorial : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      ∫ x, alt (fun i => lam i + ρ n i) x * (starRingEnd ℂ) (alt (fun i => mu i + ρ n i) x)
      = if lam = mu then 1 else 0 := by
  rw [alt_orthogonality (dominant_strictAnti hl) (dominant_strictAnti hm)]
  have hne : (n.factorial : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero)
      (pow_ne_zero _ (ofReal_ne_zero.2 (by positivity)))
  have hiff : ((fun i => lam i + ρ n i) = fun i => mu i + ρ n i) ↔ lam = mu :=
    ⟨fun h => funext fun i => by simpa using congrFun h i, fun h => by rw [h]⟩
  by_cases h : lam = mu
  · rw [if_pos (hiff.2 h), if_pos h, inv_mul_cancel₀ hne]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]

end FormalPhys.WeylUn
