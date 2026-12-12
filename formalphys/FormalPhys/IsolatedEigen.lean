import FormalPhys.SpectralGap

/-!
# Isolated points of the spectrum are eigenvalues

For an unbounded self-adjoint `T`, suppose `σ(T)` meets the window `[d₁, c₂]` cut out by two
gaps (`SpectralGap.Gaps`) at most in the single point `λ`.  Then the spectral projection
`P = 1_{[d₁, c₂]}(T)` (`SpectralGap.proj`) satisfies:

* `proj_eq_resolvent`: `P = (λ + i)(T + i)⁻¹ P`, because `(x − λ)/(x + i) · τ(x)` vanishes on
  `σ(T)`;
* `range_eigen`: **every `Pψ` lies in the domain of `T` and `T(Pψ) = λ Pψ`**: the range of the
  spectral projection consists of eigenvectors;
* `isolated_is_eigenvalue`: if moreover `λ ∈ σ(T)`, then `λ` is an **eigenvalue**: there is a
  nonzero `y ∈ dom T` with `T y = λ y`.

So the discrete part of the spectrum of every self-adjoint Hamiltonian consists of eigenvalues
(bound states), with the spectral projection onto them.
-/

noncomputable section

open Complex ContinuousLinearMap Set

namespace FormalPhys.IsolatedEigen

open SAResolvent SpectralCalculus SpectralGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T)

theorem adm_const (c : ℂ) : Adm (fun _ => c) c := ⟨continuous_const, tendsto_const_nhds⟩

theorem fT_const (c : ℂ) : fT hS (fun _ => c) c = c • (1 : H →L[ℂ] H) := by
  unfold fT
  have : g (fun _ : ℝ => c) c = fun _ => c := by
    funext z; by_cases h : z = 1 <;> simp [g, h]
  rw [this, cfc_const c (U hS), Algebra.algebraMap_eq_smul_one]

variable {c₁ d₁ c₂ d₂ : ℝ}

/-- `P = (λ + i) R P` when `λ` is the only spectral point in the window. -/
theorem proj_eq_resolvent (hg : Gaps hS c₁ d₁ c₂ d₂) {lam : ℝ}
    (hlam : ∀ x ∈ spec hS, x ∈ Icc d₁ c₂ → x = lam) :
    proj hS c₁ d₁ c₂ d₂ = ((lam : ℂ) + I) • (R hS 1 * proj hS c₁ d₁ c₂ d₂) := by
  have ha := adm_τ hg.h1 hg.h2
  have hRP := adm_resolvent.mul ha
  have hc := (adm_const (-((lam : ℂ) + I))).mul hRP
  have hsum := ha.add hc
  have h0 : fT hS (fun x => τ c₁ d₁ c₂ d₂ x +
      (-((lam : ℂ) + I)) * (1 / ((x : ℂ) + I) * τ c₁ d₁ c₂ d₂ x))
      (0 + (-((lam : ℂ) + I)) * (0 * 0)) = fT hS (fun _ => 0) 0 := by
    rw [show (0 : ℂ) + (-((lam : ℂ) + I)) * (0 * 0) = 0 by ring]
    apply fT_congr
    intro x hx
    rcases τ_dichotomy hS hg hx with ⟨h, -⟩ | ⟨-, hm⟩
    · simp [h]
    · have hxl := hlam x hx hm
      subst hxl
      have hne : (x : ℂ) + I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      field_simp
      ring
  rw [fT_add hS ha hc, fT_mul hS (adm_const _) hRP, fT_mul hS adm_resolvent ha, fT_const,
    fT_resolvent] at h0
  have hz : fT hS (fun _ => (0 : ℂ)) 0 = 0 := by
    rw [fT_const, zero_smul]
  rw [hz, smul_mul_assoc, one_mul] at h0
  unfold SpectralGap.proj
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

/-- **The range of `P` consists of eigenvectors**: `T(Pψ) = λ Pψ`. -/
theorem range_eigen (hg : Gaps hS c₁ d₁ c₂ d₂) {lam : ℝ}
    (hlam : ∀ x ∈ spec hS, x ∈ Icc d₁ c₂ → x = lam) (ψ : H) :
    ∃ y : T.domain, (y : H) = proj hS c₁ d₁ c₂ d₂ ψ ∧
      T y = (lam : ℂ) • proj hS c₁ d₁ c₂ d₂ ψ := by
  set φ := proj hS c₁ d₁ c₂ d₂ ψ
  have hP := proj_eq_resolvent hS hg hlam
  have hφ : φ = ((lam : ℂ) + I) • R hS 1 φ := by
    have h := congrArg (fun A : H →L[ℂ] H => A ψ) hP
    simp only [smul_apply, mul_apply] at h
    have hidem := proj_idem hS hg
    have h2 : proj hS c₁ d₁ c₂ d₂ (proj hS c₁ d₁ c₂ d₂ ψ) = φ := by
      rw [← mul_apply, hidem]
    have h3 := congrArg (fun A : H →L[ℂ] H => A φ) hP
    simp only [smul_apply, mul_apply] at h3
    rw [h2] at h3
    exact h3
  refine ⟨((lam : ℂ) + I) • pre hS 1 φ, ?_, ?_⟩
  · rw [Submodule.coe_smul]; exact hφ.symm
  · rw [LinearPMap.map_smul]
    have hT := T_R hS (l := 1) one_ne_zero φ
    have hTx : T (pre hS 1 φ) = φ - I • R hS 1 φ := by
      rw [eq_sub_iff_add_eq]; simpa using hT
    rw [hTx, smul_sub, smul_smul]
    have e : ((lam : ℂ) + I) * I = I * ((lam : ℂ) + I) := mul_comm _ _
    rw [e, ← smul_smul, ← hφ]
    rw [show ((lam : ℂ) + I) • φ - I • φ = (lam : ℂ) • φ by rw [add_smul]; abel]

/-- **Isolated points of the spectrum are eigenvalues.** -/
theorem isolated_is_eigenvalue (hg : Gaps hS c₁ d₁ c₂ d₂) {lam : ℝ}
    (hlam : ∀ x ∈ spec hS, x ∈ Icc d₁ c₂ → x = lam) (hmem : lam ∈ spec hS)
    (hwin : lam ∈ Icc d₁ c₂) :
    ∃ y : T.domain, (y : H) ≠ 0 ∧ T y = (lam : ℂ) • (y : H) := by
  have hne : proj hS c₁ d₁ c₂ d₂ ≠ 0 := by
    intro h0
    exact (proj_eq_zero_iff hS hg).1 h0 lam hmem hwin
  obtain ⟨ψ, hψ⟩ : ∃ ψ, proj hS c₁ d₁ c₂ d₂ ψ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (ContinuousLinearMap.ext hall)
  obtain ⟨y, hy, hTy⟩ := range_eigen hS hg hlam ψ
  exact ⟨y, by rw [hy]; exact hψ, by rw [hTy, hy]⟩

end FormalPhys.IsolatedEigen
