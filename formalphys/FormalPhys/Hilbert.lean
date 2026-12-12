import Mathlib

/-!
# Quantum mechanics on arbitrary Hilbert spaces

`E` is any complex inner-product space (finite- or infinite-dimensional; completeness is
not even needed). Observables are symmetric (Hermitian) operators.

* eigenvalues of observables are real; eigenvectors for distinct eigenvalues are orthogonal;
* expectation values `⟪ψ, Tψ⟫` are real;
* the Robertson–Heisenberg uncertainty relation `|⟪ψ,[A,B]ψ⟫| ≤ 2‖Aψ‖‖Bψ‖`
  (applied to the centred operators `A − ⟨A⟩`, `B − ⟨B⟩` this is `ΔA ΔB ≥ |⟨[A,B]⟩|/2`);
* unitary evolution preserves transition amplitudes and probability;
* Born rule: measurement probabilities in an orthonormal basis sum to `‖ψ‖²`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace FormalPhys

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ E _ x y

/-- Observables have real eigenvalues. -/
theorem observable_eigenvalue_real {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue T μ) : conj μ = μ :=
  hT.conj_eigenvalue_eq_self hμ

/-- Eigenvectors of an observable with distinct eigenvalues are orthogonal. -/
theorem observable_eigenvectors_orthogonal {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    {μ ν : ℂ} (hμν : μ ≠ ν) {v w : E} (hv : T v = μ • v) (hw : T w = ν • w) :
    ⟪v, w⟫ = 0 := by
  have := hT.orthogonalFamily_eigenspaces hμν
    ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩ ⟨w, Module.End.mem_eigenspace_iff.mpr hw⟩
  simpa using this

/-- Expectation values of observables are real. -/
theorem expectation_real {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (ψ : E) :
    conj ⟪ψ, T ψ⟫ = ⟪ψ, T ψ⟫ := by
  rw [inner_conj_symm, hT ψ ψ]

/-- Robertson–Heisenberg uncertainty relation for symmetric `A`, `B`. -/
theorem robertson_uncertainty {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : E) : ‖⟪ψ, A (B ψ)⟫ - ⟪ψ, B (A ψ)⟫‖ ≤ 2 * ‖A ψ‖ * ‖B ψ‖ := by
  rw [← hA ψ (B ψ), ← hB ψ (A ψ)]
  calc ‖⟪A ψ, B ψ⟫ - ⟪B ψ, A ψ⟫‖ ≤ ‖⟪A ψ, B ψ⟫‖ + ‖⟪B ψ, A ψ⟫‖ := norm_sub_le _ _
    _ ≤ ‖A ψ‖ * ‖B ψ‖ + ‖B ψ‖ * ‖A ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * ‖A ψ‖ * ‖B ψ‖ := by ring

/-- Centring preserves symmetry: `A − ⟨A⟩·1` is an observable when `⟨A⟩` is real.
Combined with `robertson_uncertainty`, this gives `ΔA ΔB ≥ |⟨[A,B]⟩|/2`. -/
theorem centred_symmetric {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (a : ℝ) :
    (A - (a : ℂ) • LinearMap.id).IsSymmetric := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hA x y]

/-- The commutator of centred observables equals the commutator of the originals. -/
theorem centred_commutator (A B : E →ₗ[ℂ] E) (a b : ℂ) (ψ : E) :
    (A - a • (LinearMap.id : E →ₗ[ℂ] E)) ((B - b • (LinearMap.id : E →ₗ[ℂ] E)) ψ) -
      (B - b • (LinearMap.id : E →ₗ[ℂ] E)) ((A - a • (LinearMap.id : E →ₗ[ℂ] E)) ψ) = A (B ψ) - B (A ψ) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul,
    smul_sub, smul_smul]
  rw [mul_comm b a]
  abel

/-- Unitary evolution preserves transition amplitudes and total probability. -/
theorem unitary_preserves (U : E ≃ₗᵢ[ℂ] E) (φ ψ : E) :
    ⟪U φ, U ψ⟫ = ⟪φ, ψ⟫ ∧ ‖U ψ‖ = ‖ψ‖ :=
  ⟨U.inner_map_map φ ψ, U.norm_map ψ⟩

/-- Born rule: in any orthonormal basis, the outcome probabilities `|⟪bᵢ, ψ⟫|²` sum to
`‖ψ‖²` (so to 1 for a normalized state). -/
theorem born_rule {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (ψ : E) :
    ∑ i, ‖⟪b i, ψ⟫‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [← b.repr.norm_map ψ, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [b.repr_apply_apply]

end FormalPhys
