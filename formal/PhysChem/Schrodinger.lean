import PhysChem.FreeEvolution
import PhysChem.LinearFlow

/-!
# The Schrödinger equation with a smooth bounded potential

`iħ ψ' = -(ħ²/2) Δψ + V ψ`, with `V` smooth and all its derivatives bounded.

The state carried along is `(ψ, Xψ, Pψ, -Δψ)`. In the interaction picture it solves a linear equation
with bounded coefficients, so the solution exists for all times and keeps finite position and
momentum spread. This replaces Stone's theorem.

* `exists_state`: the evolution of the full state.
* `IsSolution`, `State.isSolution`, `IsSolution.unique`: strong solutions; existence and uniqueness.
-/

namespace PhysChem.Quantum

open MeasureTheory TemperedDistribution FourierTransform Filter Topology LineDeriv Finset
open scoped SchwartzMap InnerProductSpace Laplacian Real ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Smooth bounded functions -/

/-- Smooth, with every derivative bounded. -/
structure SmoothBounded (V : E → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) V
  bdd : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n V x‖ ≤ C

theorem SmoothBounded.deriv {V : E → ℝ} (h : SmoothBounded V) (v : E) :
    SmoothBounded fun x => fderiv ℝ V x v := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ V) := h.smooth.fderiv_right (by simp)
  let T : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  refine ⟨T.contDiff.comp h1, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.bdd (n + 1)
  refine ⟨‖T‖ * C, fun x => ?_⟩
  refine (T.norm_iteratedFDeriv_comp_left (h1.contDiffAt (x := x)) (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem SmoothBounded.temperate {V : E → ℝ} (h : SmoothBounded V) : V.HasTemperateGrowth :=
  ⟨h.smooth, fun n => by obtain ⟨C, hC⟩ := h.bdd n; exact ⟨0, C, fun x => by simpa using hC x⟩⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smooth bounded function as a multiplier. -/
noncomputable def SmoothBounded.mult {V : E → ℝ} (h : SmoothBounded V) : Mult E where
  toFun x := (V x : ℂ)
  temp := Complex.hasTemperateGrowth_ofReal.comp h.temperate
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd 0
    exact ⟨C, fun x => by simpa using hC x⟩

theorem SmoothBounded.fderiv_mult {V : E → ℝ} (h : SmoothBounded V) (v x : E) :
    fderiv ℝ h.mult.toFun x v = (h.deriv v).mult.toFun x := by
  have h1 : HasFDerivAt h.mult.toFun _ x := Complex.ofRealCLM.hasFDerivAt.comp x
    ((h.smooth.differentiable (by simp)) x).hasFDerivAt
  rw [h1.fderiv]; rfl

theorem SmoothBounded.symm {V : E → ℝ} (h : SmoothBounded V) (f g : L2 E) :
    ⟪h.mult.op f, g⟫_ℂ = ⟪f, h.mult.op g⟫_ℂ := h.mult.symm (fun _ => Complex.conj_ofReal _) f g

/-! ## States with position, momentum and kinetic energy -/

variable (E) in
/-- `(ψ, Xψ, Pψ, -Δψ)`, before the relations between the components are imposed. -/
abbrev Pre := L2 E × (Fin (Module.finrank ℝ E) → L2 E) × (Fin (Module.finrank ℝ E) → L2 E) × L2 E

/-- Shorthand for the basis of coordinates. -/
noncomputable abbrev bas (i : Fin (Module.finrank ℝ E)) : E := stdOrthonormalBasis ℝ E i

structure IsState (ħ : ℝ) (z : Pre E) : Prop where
  pos : ∀ i, IsPos (bas i) z.1 (z.2.1 i)
  mom : ∀ i, IsMom ħ (bas i) z.1 (z.2.2.1 i)
  kin : IsKin z.1 z.2.2.2

theorem distr_continuous : Continuous (distr (E := E)) :=
  (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous

variable (E) in
/-- The space of states. -/
def States (ħ : ℝ) : Submodule ℂ (Pre E) where
  carrier := {z | IsState ħ z}
  add_mem' {z w} hz hw := by
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · have h1 := hz.pos i; have h2 := hw.pos i
      unfold IsPos at h1 h2 ⊢
      change distr (z.2.1 i + w.2.1 i) = smulLeftCLM ℂ _ (distr (z.1 + w.1))
      rw [distr_add, distr_add, map_add, h1, h2]
    · have h1 := hz.mom i; have h2 := hw.mom i
      unfold IsMom at h1 h2 ⊢
      change distr (z.2.2.1 i + w.2.2.1 i) = _ • ∂_{_} (distr (z.1 + w.1))
      rw [distr_add, distr_add, lineDerivOp_add, h1, h2, smul_add]
    · have h1 := hz.kin; have h2 := hw.kin
      unfold IsKin at h1 h2 ⊢
      change distr (z.2.2.2 + w.2.2.2) = -Δ (distr (z.1 + w.1))
      rw [distr_add, distr_add, laplacian_add', h1, h2, neg_add]
  zero_mem' := by
    have h0 : distr (0 : L2 E) = 0 := map_zero (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · change distr (0 : L2 E) = smulLeftCLM ℂ _ (distr (0 : L2 E))
      rw [h0, map_zero]
    · change distr (0 : L2 E) = _ • ∂_{_} (distr (0 : L2 E))
      rw [h0, show ∂_{(bas i : E)} (0 : 𝓢'(E, ℂ)) = 0 from
        (lineDerivOpCLM ℂ 𝓢'(E, ℂ) (bas i : E)).map_zero]
      exact (smul_zero (A := 𝓢'(E, ℂ)) (-(ħ * Complex.I) : ℂ)).symm
    · change distr (0 : L2 E) = -Δ (distr (0 : L2 E))
      rw [h0, ← laplacianCLM_apply, map_zero, neg_zero]
  smul_mem' c z hz := by
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · have h1 := hz.pos i
      unfold IsPos at h1 ⊢
      change distr (c • z.2.1 i) = smulLeftCLM ℂ _ (distr (c • z.1))
      rw [distr_smul, distr_smul, map_smul, h1]
    · have h1 := hz.mom i
      unfold IsMom at h1 ⊢
      change distr (c • z.2.2.1 i) = _ • ∂_{_} (distr (c • z.1))
      rw [distr_smul, distr_smul, lineDerivOp_smul, h1, smul_comm]
    · have h1 := hz.kin
      unfold IsKin at h1 ⊢
      change distr (c • z.2.2.2) = -Δ (distr (c • z.1))
      rw [distr_smul, distr_smul, laplacian_smul', h1, smul_neg]

theorem mem_States {ħ : ℝ} {z : Pre E} : z ∈ States E ħ ↔ IsState ħ z := Iff.rfl

theorem States_closed (ħ : ℝ) : IsClosed (States E ħ : Set (Pre E)) := by
  have hd := distr_continuous (E := E)
  have e : (States E ħ : Set (Pre E)) =
      (⋂ i, {z | distr (z.2.1 i) = smulLeftCLM ℂ (fun x : E => ((⟪x, bas i⟫_ℝ : ℝ) : ℂ)) (distr z.1)}) ∩
      ((⋂ i, {z | distr (z.2.2.1 i) = (-(ħ * Complex.I)) • lineDerivOpCLM ℂ 𝓢'(E, ℂ) (bas i) (distr z.1)}) ∩
      {z | distr z.2.2.2 = -LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ) (distr z.1)}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, laplacianCLM_apply]
    exact ⟨fun h => ⟨h.pos, h.mom, h.kin⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  have hf : Continuous fun z : Pre E => distr z.1 := hd.comp continuous_fst
  refine (isClosed_iInter fun i => isClosed_eq ?_ ?_).inter
    ((isClosed_iInter fun i => isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_))
  · exact hd.comp (by fun_prop)
  · exact (smulLeftCLM ℂ _).continuous.comp hf
  · exact hd.comp (by fun_prop)
  · exact ((lineDerivOpCLM ℂ 𝓢'(E, ℂ) (bas i)).continuous.comp hf).const_smul (-(ħ * Complex.I) : ℂ)
  · exact hd.comp (by fun_prop)
  · exact ((LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)).continuous.comp hf).neg

noncomputable def pf : Pre E →L[ℂ] L2 E := ContinuousLinearMap.fst ℂ _ _
noncomputable def pg (i : Fin (Module.finrank ℝ E)) : Pre E →L[ℂ] L2 E :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
noncomputable def ph' (i : Fin (Module.finrank ℝ E)) : Pre E →L[ℂ] L2 E :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℂ _ _).comp
    ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))
noncomputable def pk : Pre E →L[ℂ] L2 E :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))

/-- Free evolution of states. -/
noncomputable def freeS (ħ t : ℝ) : Pre E →L[ℂ] Pre E :=
  ((evol ħ t).comp pf).prod ((ContinuousLinearMap.pi fun i => (evol ħ t).comp (pg i + (t : ℂ) • ph' i)).prod
    ((ContinuousLinearMap.pi fun i => (evol ħ t).comp (ph' i)).prod ((evol ħ t).comp pk)))

theorem freeS_apply (ħ t : ℝ) (z : Pre E) : freeS ħ t z = (evol ħ t z.1,
    fun i => evol ħ t (z.2.1 i + (t : ℂ) • z.2.2.1 i), fun i => evol ħ t (z.2.2.1 i), evol ħ t z.2.2.2) :=
  rfl

theorem IsState.free {ħ : ℝ} {z : Pre E} (h : IsState ħ z) (t : ℝ) : IsState ħ (freeS ħ t z) :=
  ⟨fun i => (h.pos i).evol (h.mom i) t, fun i => (h.mom i).evol t, h.kin.evol t⟩

variable {V : E → ℝ}

/-- The potential acting on states. -/
noncomputable def potS (ħ : ℝ) (hV : SmoothBounded V) : Pre E →L[ℂ] Pre E :=
  (hV.mult.op.comp pf).prod ((ContinuousLinearMap.pi fun i => hV.mult.op.comp (pg i)).prod
    ((ContinuousLinearMap.pi fun i => hV.mult.op.comp (ph' i) -
      (ħ * Complex.I) • (hV.deriv (bas i)).mult.op.comp pf).prod
    (hV.mult.op.comp pk - ∑ i, ((2 * Complex.I / ħ) • (hV.deriv (bas i)).mult.op.comp (ph' i) +
      ((hV.deriv (bas i)).deriv (bas i)).mult.op.comp pf))))

theorem potS_apply (ħ : ℝ) (hV : SmoothBounded V) (z : Pre E) : potS ħ hV z = (hV.mult.op z.1,
    fun i => hV.mult.op (z.2.1 i),
    fun i => hV.mult.op (z.2.2.1 i) - (ħ * Complex.I) • (hV.deriv (bas i)).mult.op z.1,
    hV.mult.op z.2.2.2 - ∑ i, ((2 * Complex.I / ħ) • (hV.deriv (bas i)).mult.op (z.2.2.1 i) +
      ((hV.deriv (bas i)).deriv (bas i)).mult.op z.1)) := by
  simp only [potS, ContinuousLinearMap.prod_apply, _root_.sub_apply, _root_.sum_apply]
  rfl

theorem distr_sum {ι : Type*} (s : Finset ι) (f : ι → L2 E) :
    distr (∑ i ∈ s, f i) = ∑ i ∈ s, distr (f i) :=
  map_sum (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) _ _

theorem IsState.pot {ħ : ℝ} (hħ : ħ ≠ 0) {z : Pre E} (h : IsState ħ z) (hV : SmoothBounded V) :
    IsState ħ (potS ħ hV z) := by
  rw [potS_apply]
  refine ⟨fun i => (h.pos i).mul _, fun i => (h.mom i).mul _ _ (hV.fderiv_mult _), ?_⟩
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  set F := distr z.1 with hF
  have hd : ∀ i, ∂_{(bas i : E)} F = (Complex.I / ħ) • distr (z.2.2.1 i) := fun i => by
    rw [h.mom i, smul_smul]
    have : Complex.I / ħ * -(ħ * Complex.I) = 1 := by
      field_simp; linear_combination -Complex.I_mul_I
    rw [this, one_smul]
  have hk : distr z.2.2.2 = -∑ i, ∂_{(bas i : E)} (∂_{(bas i : E)} F) := by
    rw [h.kin, laplacian_eq_sum (stdOrthonormalBasis ℝ E)]
  change distr (hV.mult.op z.2.2.2 - ∑ i, _) = -Δ (distr (hV.mult.op z.1))
  rw [distr_sub, distr_sum, laplacian_eq_sum (stdOrthonormalBasis ℝ E), Mult.distr, hk, map_neg,
    map_sum, ← neg_add', ← sum_add_distrib, Mult.distr]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [lineDeriv_smulLeft hV.mult.temp (hV.deriv (bas i)).mult.temp (hV.fderiv_mult _),
    lineDerivOp_add,
    lineDeriv_smulLeft hV.mult.temp (hV.deriv (bas i)).mult.temp (hV.fderiv_mult _),
    lineDeriv_smulLeft (hV.deriv (bas i)).mult.temp ((hV.deriv (bas i)).deriv (bas i)).mult.temp
      ((hV.deriv (bas i)).fderiv_mult _), distr_add, distr_smul, Mult.distr, Mult.distr, hd i,
      map_smul]
  have e2 : ∀ T : 𝓢'(E, ℂ), (2 * Complex.I / ħ : ℂ) • T =
      (Complex.I / ħ : ℂ) • T + (Complex.I / ħ : ℂ) • T := fun T => by
    rw [show (2 * Complex.I / ħ : ℂ) = Complex.I / ħ + Complex.I / ħ by ring]
    exact add_smul _ _ T
  rw [e2]
  abel

/-! ## The interaction picture -/

/-- Right-hand side in the interaction picture. -/
noncomputable def gen (ħ : ℝ) (hV : SmoothBounded V) (t : ℝ) : Pre E →L[ℂ] Pre E :=
  (-(Complex.I / ħ)) • (freeS ħ (-t)).comp ((potS ħ hV).comp (freeS ħ t))

theorem IsState.gen {ħ : ℝ} (hħ : ħ ≠ 0) {z : Pre E} (h : IsState ħ z) (hV : SmoothBounded V)
    (t : ℝ) : IsState ħ (gen ħ hV t z) :=
  (States E ħ).smul_mem _ (((h.free t).pot hħ hV).free (-t))

theorem freeS_continuous₂ {ħ : ℝ} {s : ℝ → ℝ} {z : ℝ → Pre E} (hs : Continuous s)
    (hz : Continuous z) : Continuous fun t => freeS ħ (s t) (z t) := by
  simp only [freeS_apply]
  refine (evol_continuous₂ hs (by fun_prop)).prodMk ((continuous_pi fun i => evol_continuous₂ hs ?_).prodMk
    ((continuous_pi fun i => evol_continuous₂ hs (by fun_prop)).prodMk (evol_continuous₂ hs (by fun_prop))))
  have h1 : Continuous fun t => (z t).2.1 i := by fun_prop
  have h2 : Continuous fun t => (z t).2.2.1 i := by fun_prop
  exact h1.add ((Complex.continuous_ofReal.comp hs).smul h2)

theorem norm_freeS_le (ħ t : ℝ) (z : Pre E) : ‖freeS ħ t z‖ ≤ (1 + |t|) * ‖z‖ := by
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
  have h3 : ‖z.2.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have h4 : ‖z.2.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have ht : ‖z‖ ≤ (1 + |t|) * ‖z‖ := by nlinarith [mul_nonneg (abs_nonneg t) (norm_nonneg z)]
  have h0 : 0 ≤ (1 + |t|) * ‖z‖ := by positivity
  rw [freeS_apply]
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact ((norm_evol _ _ _).trans_le h1).trans ht
  · refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
    rw [norm_evol]
    have h5 := (norm_le_pi_norm z.2.1 i).trans h2
    have h6 := (norm_le_pi_norm z.2.2.1 i).trans h3
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg t)]
  · refine (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_
    rw [norm_evol]
    exact ((norm_le_pi_norm z.2.2.1 i).trans h3).trans ht
  · exact ((norm_evol _ _ _).trans_le h4).trans ht

/-- **Evolution of states**, for all times. -/
theorem exists_state {ħ : ℝ} (hħ : ħ ≠ 0) (hV : SmoothBounded V) {z₀ : Pre E} (h₀ : IsState ħ z₀) :
    ∃ Φ : ℝ → Pre E, Φ 0 = z₀ ∧ (∀ t, IsState ħ (Φ t)) ∧
      ∀ t, HasDerivAt Φ (gen ħ hV t (Φ t)) t := by
  have : CompleteSpace (States E ħ) := (States_closed ħ).completeSpace_coe
  let B : ℝ → States E ħ →L[ℝ] States E ħ := fun t =>
    (((gen ħ hV t).comp (States E ħ).subtypeL).codRestrict (States E ħ)
      fun z => z.2.gen hħ hV t).restrictScalars ℝ
  have hB : ∀ t (z : States E ħ), ((B t z : States E ħ) : Pre E) = gen ħ hV t z := fun _ _ => rfl
  have hc : ∀ z, Continuous fun t => B t z := fun z => by
    refine Continuous.subtype_mk (f := fun t => gen ħ hV t (z : Pre E)) ?_ _
    exact (freeS_continuous₂ continuous_neg ((potS ħ hV).continuous.comp
      (freeS_continuous₂ continuous_id continuous_const))).const_smul (-(Complex.I / ħ) : ℂ)
  suffices hb : ∀ T, ∃ K, ∀ t, |t| ≤ T → ‖B t‖ ≤ K by
    obtain ⟨α, h0, hα⟩ := exists_global_linear B hc hb ⟨z₀, h₀⟩
    refine ⟨fun t => α t, congrArg Subtype.val h0, fun t => (α t).2, fun t => ?_⟩
    exact ((States E ħ).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hα t)
  · intro T
    refine ⟨‖(-(Complex.I / ħ) : ℂ)‖ * ((1 + |T|) * (‖potS (E := E) ħ hV‖ * (1 + |T|))), fun t ht => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have ht' : 1 + |t| ≤ 1 + |T| := by linarith [le_abs_self T]
    change ‖gen ħ hV t (z : Pre E)‖ ≤ _ * ‖(z : Pre E)‖
    change ‖(-(Complex.I / ħ) : ℂ) • freeS ħ (-t) (potS ħ hV (freeS ħ t (z : Pre E)))‖ ≤ _
    rw [norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc _ ≤ (1 + |-t|) * ‖potS ħ hV (freeS ħ t (z : Pre E))‖ := norm_freeS_le _ _ _
      _ ≤ (1 + |T|) * (‖potS (E := E) ħ hV‖ * ((1 + |T|) * ‖(z : Pre E)‖)) := by
        rw [abs_neg]
        refine mul_le_mul ht' ?_ (norm_nonneg _) (by positivity)
        refine ((potS ħ hV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_freeS_le _ _ _).trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
      _ = _ := by ring

/-! ## Strong solutions -/

/-- Strong solution: `-Δψ(t) ∈ L²` and `iħ ψ' = -(ħ²/2) Δψ + V ψ`, with the derivative in `L²`. -/
def IsSolution (ħ : ℝ) (hV : SmoothBounded V) (ψ : ℝ → L2 E) : Prop :=
  ∀ t, ∃ k, IsKin (ψ t) k ∧
    HasDerivAt ψ ((-(Complex.I / ħ)) • ((ħ ^ 2 / 2 : ℂ) • k + hV.mult.op (ψ t))) t

/-- Product rule for `U(t) φ(t)`. -/
theorem evol_hasDerivAt₂ {ħ : ℝ} {φ : ℝ → L2 E} {φ' k : L2 E} {t : ℝ} (h : HasDerivAt φ φ' t)
    (hk : IsKin (φ t) k) :
    HasDerivAt (fun s => evol ħ s (φ s)) (evol ħ t φ' + (-(ħ / 2 * Complex.I)) • evol ħ t k) t := by
  have h1 : HasDerivAt (fun s => evol ħ s (φ s - φ t)) (evol ħ t φ') t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h2 := hasDerivAt_iff_tendsto_slope.mp h
    have h3 : Tendsto (fun s => ‖evol ħ s (slope φ t s - φ')‖) (𝓝[≠] t) (𝓝 0) := by
      simp only [norm_evol]
      exact tendsto_iff_norm_sub_tendsto_zero.mp h2
    have h4 : Tendsto (fun s => evol ħ s φ') (𝓝[≠] t) (𝓝 (evol ħ t φ')) :=
      ((evol_continuous ħ φ').tendsto t).mono_left nhdsWithin_le_nhds
    have h5 := (tendsto_zero_iff_norm_tendsto_zero.mpr h3).add h4
    rw [zero_add] at h5
    refine h5.congr fun s => ?_
    rw [← map_add, sub_add_cancel, slope_def_module, slope_def_module, sub_self, map_zero, sub_zero]
    exact ((evol ħ s).restrictScalars ℝ).map_smul _ _
  refine (h1.add (evol_hasDerivAt (ħ := ħ) hk t)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  change evol ħ s (φ s) = evol ħ s (φ s - φ t) + evol ħ s (φ t)
  rw [← map_add, sub_add_cancel]

theorem isSolution_of_state {ħ : ℝ} (hħ : ħ ≠ 0) {hV : SmoothBounded V} {Φ : ℝ → Pre E}
    (hs : ∀ t, IsState ħ (Φ t)) (hd : ∀ t, HasDerivAt Φ (gen ħ hV t (Φ t)) t) :
    IsSolution ħ hV fun t => evol ħ t (Φ t).1 := by
  intro t
  have hc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  refine ⟨evol ħ t (Φ t).2.2.2, (hs t).kin.evol t, ?_⟩
  have h1 : HasDerivAt (fun s => (Φ s).1)
      ((-(Complex.I / ħ)) • evol ħ (-t) (hV.mult.op (evol ħ t (Φ t).1))) t := (hd t).fst
  refine (evol_hasDerivAt₂ (ħ := ħ) h1 (hs t).kin).congr_deriv ?_
  rw [map_smul, evol_evol_neg, smul_add, smul_smul, add_comm]
  congr 2
  field_simp

theorem IsKin.symm {f k f' k' : L2 E} (h : IsKin f k) (h' : IsKin f' k') : ⟪k, f'⟫_ℂ = ⟪f, k'⟫_ℂ := by
  have e : ∀ {f k : L2 E} (h : IsKin f k), freeHamiltonian E ⟨f, k, h⟩ = k := fun {f k} h =>
    distr_injective ((distr_freeHamiltonian ⟨f, k, h⟩).trans (Eq.symm h))
  have := freeHamiltonian_isSymm (E := E) ⟨f, k, h⟩ ⟨f', k', h'⟩
  rwa [e h, e h'] at this

theorem hasDerivAt_norm_sq' {a : ℝ → L2 E} {a' : L2 E} {t : ℝ} (h : HasDerivAt a a' t) :
    HasDerivAt (fun s => ‖a s‖ ^ 2) (2 * (⟪a t, a'⟫_ℂ).re) t := by
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.inner ℂ h)
  have e : (fun s => ‖a s‖ ^ 2) = fun s => Complex.reCLM ⟪a s, a s⟫_ℂ := by
    funext s
    rw [inner_self_eq_norm_sq_to_K, Complex.reCLM_apply]
    exact_mod_cast rfl
  rw [e]
  refine h1.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.add_re, ← inner_conj_symm a' (a t), Complex.conj_re]
  ring

/-- The antisymmetric part `-(i/ħ) S` with `S` symmetric does not change norms. -/
theorem re_inner_neg_I {a s : L2 E} (c : ℝ) (h : ⟪s, a⟫_ℂ = ⟪a, s⟫_ℂ) :
    (⟪a, (-(Complex.I / c)) • s⟫_ℂ).re = 0 := by
  have h1 : (⟪a, s⟫_ℂ).im = 0 := by
    have := congrArg Complex.im (inner_conj_symm a s)
    rw [h, Complex.conj_im] at this
    linarith
  rw [inner_smul_right, show (-(Complex.I / c) : ℂ) = ((-c⁻¹ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, mul_assoc, Complex.re_ofReal_mul]
  simp [h1]

/-- The solution with given initial state is unique. -/
theorem IsSolution.unique {ħ : ℝ} {hV : SmoothBounded V} {ψ ψ' : ℝ → L2 E} (h : IsSolution ħ hV ψ)
    (h' : IsSolution ħ hV ψ') (h0 : ψ 0 = ψ' 0) : ψ = ψ' := by
  have hd : ∀ t, HasDerivAt (fun s => ‖ψ s - ψ' s‖ ^ 2) 0 t := by
    intro t
    obtain ⟨k, hk, h1⟩ := h t
    obtain ⟨k', hk', h1'⟩ := h' t
    have hK : IsKin (ψ t - ψ' t) (k - k') := by
      unfold IsKin at hk hk' ⊢
      rw [distr_sub, distr_sub, hk, hk', ← laplacianCLM_apply, ← laplacianCLM_apply,
        ← laplacianCLM_apply, map_sub]
      abel
    refine (hasDerivAt_norm_sq' (h1.fun_sub h1')).congr_deriv ?_
    rw [← smul_sub]
    have e : (ħ ^ 2 / 2 : ℂ) • k + hV.mult.op (ψ t) - ((ħ ^ 2 / 2 : ℂ) • k' + hV.mult.op (ψ' t)) =
        ((ħ ^ 2 / 2 : ℝ) : ℂ) • (k - k') + hV.mult.op (ψ t - ψ' t) := by
      rw [map_sub, smul_sub]; push_cast; abel
    rw [e, re_inner_neg_I, mul_zero]
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hK.symm hK, hV.symm]
  funext t
  have h2 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [h0, sub_self, norm_zero] at h2
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using h2))

/-- Norms are conserved. -/
theorem IsSolution.norm_eq {ħ : ℝ} {hV : SmoothBounded V} {ψ : ℝ → L2 E} (h : IsSolution ħ hV ψ)
    (t : ℝ) : ‖ψ t‖ = ‖ψ 0‖ := by
  have hd : ∀ t, HasDerivAt (fun s => ‖ψ s‖ ^ 2) 0 t := by
    intro t
    obtain ⟨k, hk, h1⟩ := h t
    refine (hasDerivAt_norm_sq' h1).congr_deriv ?_
    rw [show (ħ ^ 2 / 2 : ℂ) = ((ħ ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl, re_inner_neg_I, mul_zero]
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hk.symm hk, hV.symm]
  have h2 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

end PhysChem.Quantum
