import Mathlib

/-!
# Orthogonality of SU(2) characters via the Weyl integration formula

Every element of `SU(2)` is conjugate to `diag(e^{iφ}, e^{−iφ})` with `φ ∈ [0, π]`, and
the Weyl integration formula turns the Haar integral of a class function into
`(2/π) ∫₀^π f(φ) sin²φ dφ`. The character of the spin-`n/2` representation is
`χ_n(φ) = sin((n+1)φ)/sin φ` (Weyl's formula, `WeylCharacter.lean`).

* `integral_cos_int`: `∫₀^π cos(kφ) dφ = 0` for every nonzero integer `k`;
* `integral_sin_sin`: `∫₀^π sin(aφ) sin(bφ) dφ = (π/2) δ_{ab}` for positive integers;
* `orthogonality`: **Schur orthogonality of the irreducible characters**,
  `(2/π) ∫₀^π χ_n χ_m sin²φ dφ = δ_{nm}`;
* `invariants`: `(2/π) ∫₀^π χ_n sin²φ dφ` is the number of invariant vectors,
  `1` for `n = 0` and `0` for every nontrivial irreducible representation.
-/

open Real intervalIntegral

namespace FormalPhys.CharacterOrthogonality

/-- The SU(2) character of the `(n+1)`-dimensional irreducible representation. -/
noncomputable def χ (n : ℕ) (φ : ℝ) : ℝ := sin ((n + 1) * φ) / sin φ

theorem integral_cos_int {k : ℤ} (hk : k ≠ 0) : ∫ φ in (0 : ℝ)..π, cos (k * φ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos]
  simp [Real.sin_int_mul_pi]

lemma sin_mul_sin (a b φ : ℝ) :
    sin (a * φ) * sin (b * φ) = (cos ((a - b) * φ) - cos ((a + b) * φ)) / 2 := by
  rw [sub_mul, add_mul, cos_sub, cos_add]; ring

/-- `∫₀^π sin(aφ) sin(bφ) dφ = (π/2) δ_{ab}`. -/
theorem integral_sin_sin (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∫ φ in (0 : ℝ)..π, sin (a * φ) * sin (b * φ) = if a = b then π / 2 else 0 := by
  simp_rw [sin_mul_sin]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hsum : ∫ φ in (0 : ℝ)..π, cos (((a : ℝ) + b) * φ) = 0 := by
    have := integral_cos_int (k := (a + b : ℤ)) (by omega)
    simpa using this
  rw [hsum]
  split_ifs with hab
  · subst hab; simp
  · have := integral_cos_int (k := (a - b : ℤ)) (by omega)
    push_cast at this
    rw [this]; ring

lemma sin_eq_zero_on {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ π) (hs : sin φ = 0) : φ = 0 ∨ φ = π := by
  rcases h0.lt_or_eq with h0 | h0
  · rcases hπ.lt_or_eq with hπ | hπ
    · exact absurd hs (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
    · exact Or.inr hπ
  · exact Or.inl h0.symm

lemma integrand_eq (n m : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ π) :
    χ n φ * χ m φ * sin φ ^ 2 = sin (((n + 1 : ℕ) : ℝ) * φ) * sin (((m + 1 : ℕ) : ℝ) * φ) := by
  unfold χ
  push_cast
  by_cases hs : sin φ = 0
  · rcases sin_eq_zero_on h0 hπ hs with rfl | rfl
    · simp
    · have h1 : sin ((n + 1) * π) = 0 := by exact_mod_cast sin_nat_mul_pi (n + 1)
      simp [h1, hs]
  · field_simp
    left; ring

/-- **Orthogonality of the irreducible characters of SU(2).** -/
theorem orthogonality (n m : ℕ) :
    2 / π * ∫ φ in (0 : ℝ)..π, χ n φ * χ m φ * sin φ ^ 2 = if n = m then 1 else 0 := by
  rw [intervalIntegral.integral_congr (g := fun φ =>
      sin (((n + 1 : ℕ) : ℝ) * φ) * sin (((m + 1 : ℕ) : ℝ) * φ))]
  · rw [integral_sin_sin (n + 1) (m + 1) (by omega) (by omega)]
    by_cases h : n = m
    · subst h; simp; field_simp
    · simp [h]
  · intro φ hφ
    rw [Set.uIcc_of_le pi_pos.le] at hφ
    exact integrand_eq n m hφ.1 hφ.2

/-- Invariant vectors: the trivial representation contains one, the others none. -/
theorem invariants (n : ℕ) :
    2 / π * ∫ φ in (0 : ℝ)..π, χ n φ * χ 0 φ * sin φ ^ 2 = if n = 0 then 1 else 0 :=
  orthogonality n 0

end FormalPhys.CharacterOrthogonality
