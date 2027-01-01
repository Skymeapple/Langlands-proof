import PhysChem.HohenbergKohn
import PhysChem.CoherentState

/-!
# Fermionic states with finite energy exist

For every `N` and every `q ≥ 1`: a Vandermonde determinant in the first coordinates of the particles,
times a Gaussian. So the infima of `DensityFunctional` are taken over non-empty sets.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Set
open scoped SchwartzMap InnerProductSpace Real ENNReal

variable {N q : ℕ}

/-- `Π_{i<j} (x_j - x_i)` in first coordinates. -/
noncomputable def vand (x : Config N) : ℂ := (Matrix.vandermonde fun i : Fin N => ((x (i, 0) : ℝ) : ℂ)).det

theorem vand_swap (σ : Equiv.Perm (Fin N)) (x : Config N) :
    vand (swapIso σ x) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * vand x := by
  have h := Matrix.det_permute σ.symm (Matrix.vandermonde fun i : Fin N => ((x (i, 0) : ℝ) : ℂ))
  rw [show Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ from Equiv.Perm.sign_symm σ] at h
  exact h

theorem proj_temperate (p : Fin N × Fin 3) :
    (fun x : Config N => ((x p : ℝ) : ℂ)).HasTemperateGrowth :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj p : Config N →L[ℝ] ℝ)).hasTemperateGrowth

theorem prod_temperate {ι : Type*} (s : Finset ι) {f : ι → Config N → ℂ}
    (hf : ∀ i, (f i).HasTemperateGrowth) : (fun x => ∏ i ∈ s, f i x).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have e : (fun x => ∏ i ∈ insert i s, f i x) = fun x => f i x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert hi]
    rw [e]; exact (hf i).mul ih

theorem term_temperate (σ : Equiv.Perm (Fin N)) :
    (fun x : Config N => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin N, ((x (σ i, 0) : ℝ) : ℂ) ^ (i : ℕ)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const _).mul (prod_temperate _ fun i => (proj_temperate (σ i, 0)).pow i)

theorem vand_temperate : (vand (N := N)).HasTemperateGrowth := by
  have e : vand (N := N) = fun x => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, ((x (σ i, 0) : ℝ) : ℂ) ^ (i : ℕ) := by
    funext x; rw [vand, Matrix.det_apply']; rfl
  rw [e]
  exact Function.HasTemperateGrowth.sum fun σ _ => term_temperate σ

/-- The antisymmetric trial function. -/
noncomputable def slater : 𝓢(Config N, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ vand (gaussS one_pos (0 : Config N) 0)

theorem slater_apply (x : Config N) : slater x = vand x * gaussS one_pos (0 : Config N) 0 x := by
  rw [slater, SchwartzMap.smulLeftCLM_apply_apply vand_temperate, smul_eq_mul]

theorem gauss_swap (σ : Equiv.Perm (Fin N)) (x : Config N) :
    gaussS one_pos (0 : Config N) 0 (swapIso σ x) = gaussS one_pos (0 : Config N) 0 x := by
  change Complex.exp (cexpo 1 0 0 _) = Complex.exp (cexpo 1 0 0 _)
  simp [cexpo]

theorem slater_ne_zero : toL2 (slater (N := N)) ≠ 0 := by
  intro h
  have h1 : (slater : Config N → ℂ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [toL2_coe (slater (N := N)), Lp.coeFn_zero ℂ 2 (volume : Measure (Config N))]
      with x h1 h2
    rw [← h1, h, h2]; rfl
  have h2 := (Continuous.ae_eq_iff_eq volume slater.continuous continuous_const).mp h1
  have h3 := congrFun h2 (WithLp.toLp 2 fun p => ((p.1 : ℕ) : ℝ))
  rw [slater_apply, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · rw [vand] at h3
    refine Matrix.det_vandermonde_ne_zero_iff.mpr (fun i j hij => ?_) h3
    simpa [Fin.ext_iff] using hij
  · exact Complex.exp_ne_zero _ h3

/-- **Non-vacuity.** -/
theorem exists_fermi (N : ℕ) {q : ℕ} (hq : 0 < q) {g : ℝ} (hg : 0 ≤ g) :
    ∃ ψ : Wave N q, IsFermi ψ ∧ internal g ψ ≠ ⊤ := by
  have ha : Antisym (fun _ : Fin N → Fin q => toL2 (slater (N := N))) := by
    intro σ _
    refine Lp.ext ?_
    have h1 := (swapIso σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (toL2_coe (slater (N := N)))
    filter_upwards [swapL_coe σ (toL2 (slater (N := N))), h1, toL2_coe (slater (N := N)),
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (toL2 (slater (N := N)))] with x h2 h3 h4 h5
    simp only [Function.comp_apply] at h3
    rw [h2, h3, h5, Pi.smul_apply, h4, slater_apply, slater_apply, vand_swap, gauss_swap, smul_eq_mul,
      mul_assoc]
  obtain ⟨c, hc, -⟩ := exists_normalized ha ⟨fun _ => ⟨0, hq⟩, slater_ne_zero⟩
  refine ⟨_, hc, (internal_ne_top hg).mpr fun s => ?_⟩
  have hk : kin (toL2 (slater (N := N))) ≠ ⊤ := by
    have h := kin_domain ⟨toL2 (slater (N := N)), _, (schwartz_isState 1 slater).kin⟩
    exact ne_of_eq_of_ne h ENNReal.ofReal_ne_top
  rw [kin_smul]; exact ENNReal.mul_ne_top (by simp) hk

/-- The functional is finite for at least one density, which has total mass `N`. -/
theorem exists_levyLieb_finite (N : ℕ) {q : ℕ} (hq : 0 < q) {g : ℝ} (hg : 0 ≤ g) :
    ∃ ρ : Measure R3, ρ univ = N ∧ levyLieb N q g ρ ≠ ⊤ := by
  obtain ⟨ψ, h, hi⟩ := exists_fermi N hq hg
  exact ⟨dens ψ, dens_univ h, ne_top_of_le_ne_top hi (levyLieb_le g h)⟩

end PhysChem.Quantum
