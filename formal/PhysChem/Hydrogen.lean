import PhysChem.CoulombBound
import PhysChem.CoherentState
import PhysChem.RayleighRitz

/-!
# Hydrogen-like atoms: the exact ground state energy

* `expS`: `exp(-u)` is a Schwartz function if `u` has temperate growth and grows at least linearly.
* `trial_kin`: its kinetic energy is `∫ |∇u|² exp(-2u) = ∫ (Δu - |∇u|²) exp(-2u)`, so energies of such
  trial functions follow from pointwise identities, without computing integrals.
* `hydrogenic_ground`: `N` electrons without repulsion around a nucleus of charge `Z > 0` have ground
  state energy exactly `-N Z² / 4`; for one electron this is the hydrogen-like atom.

The trial functions are `exp(-(Z/2) Σ_i √(|x_i - R|² + ε))`, `ε → 0`. That the infimum is attained (by
`ε = 0`) is not proved here.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Set
open scoped SchwartzMap LineDeriv InnerProductSpace Laplacian Real ENNReal NNReal

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-(a * r)) ≤ m.factorial / a ^ m * Real.exp a := by
  have h1 : (a * (1 + r)) ^ m / m.factorial ≤ Real.exp (a * (1 + r)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  have h2 : (1 + r) ^ m ≤ m.factorial / a ^ m * Real.exp (a * (1 + r)) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem fderiv_temperate {u : E → ℝ} (hu : u.HasTemperateGrowth) : (fderiv ℝ u).HasTemperateGrowth := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hu.1).2, fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hu.2 (n + 1)
  exact ⟨k, C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact h x⟩

/-- `exp(-u)` as a Schwartz function. -/
noncomputable def expS (u : E → ℝ) (hu : u.HasTemperateGrowth)
    (hg : ∃ a b : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ - b ≤ u x) : 𝓢(E, ℂ) where
  toFun x := Complex.exp (-(u x : ℂ))
  smooth' := (Complex.ofRealCLM.contDiff.comp hu.1).neg.cexp
  decay' k n := by
    obtain ⟨a, b, ha, h⟩ := hg
    have hd : Differentiable ℝ u := hu.1.differentiable (by simp)
    let L : E → E →L[ℝ] ℂ := fun y => -(Complex.ofRealCLM ∘L fderiv ℝ u y)
    have hL : L.HasTemperateGrowth :=
      (((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).hasTemperateGrowth).comp
        (fderiv_temperate hu)).neg
    obtain ⟨j, C, hC, hb⟩ := exp_deriv_bound (Ψ := fun y => -(u y : ℂ)) hL
      (Complex.ofRealCLM.contDiff.comp hu.1).neg.cexp
      (fun y => by
        have h1 : HasFDerivAt (fun y => -((u y : ℝ) : ℂ)) (L y) y :=
          (Complex.ofRealCLM.hasFDerivAt.comp y (hd y).hasFDerivAt).neg
        exact h1.cexp.fderiv) n
    refine ⟨C * (((k + j).factorial / a ^ (k + j) * Real.exp a) * Real.exp b), fun y => ?_⟩
    have h2 : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    have h3 : ‖Complex.exp (-(u y : ℂ))‖ ≤ Real.exp (-(a * ‖y‖)) * Real.exp b := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := h y
      simp; linarith
    calc _ ≤ (1 + ‖y‖) ^ k * (C * (1 + ‖y‖) ^ j * ‖Complex.exp (-(u y : ℂ))‖) :=
          mul_le_mul h2 (hb n le_rfl y) (norm_nonneg _) (by positivity)
      _ ≤ (1 + ‖y‖) ^ k * (C * (1 + ‖y‖) ^ j * (Real.exp (-(a * ‖y‖)) * Real.exp b)) := by gcongr
      _ = C * (((1 + ‖y‖) ^ (k + j) * Real.exp (-(a * ‖y‖))) * Real.exp b) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_mul_exp_neg_le ha _ (norm_nonneg y)) (Real.exp_pos b).le) hC

variable {u : E → ℝ} (hu : u.HasTemperateGrowth) (hg : ∃ a b : ℝ, 0 < a ∧ ∀ x, a * ‖x‖ - b ≤ u x)

theorem expS_apply (x : E) : expS u hu hg x = Complex.exp (-(u x : ℂ)) := rfl

theorem expS_deriv {e x : E} {d : ℝ} (hd : HasDerivAt (fun t : ℝ => u (x + t • e)) d 0) :
    ∂_{e} (expS u hu hg) x = -(d • expS u hu hg x) := by
  have h1 : HasDerivAt (fun t : ℝ => expS u hu hg (x + t • e)) (∂_{e} (expS u hu hg) x) 0 := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (SchwartzMap.hasFDerivAt (expS u hu hg) x).hasLineDerivAt e
  have h2 := (hd.ofReal_comp.fun_neg).cexp
  rw [h1.unique h2, expS_apply]
  simp [mul_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem expS_ne_zero : toL2 (expS u hu hg) ≠ 0 := by
  intro h
  have h1 : (expS u hu hg : E → ℂ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [toL2_coe (expS u hu hg), Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h2
    rw [← h1, h, h2]; rfl
  have h2 := (Continuous.ae_eq_iff_eq volume (expS u hu hg).continuous continuous_const).mp h1
  exact Complex.exp_ne_zero _ (congrFun h2 0)

theorem toL2_norm_sq (f : 𝓢(E, ℂ)) : ‖toL2 f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [toL2_coe f] with x hx
  rw [hx]

theorem integrable_sq (f : 𝓢(E, ℂ)) : Integrable fun x => ‖f x‖ ^ 2 :=
  (integrable_inner f f).congr (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

theorem schwartz_mem (f : 𝓢(E, ℂ)) : toL2 f ∈ (freeHamiltonian E).domain := ⟨-toL2 (Δ f), by
  rw [distr_neg, distr_toL2, distr_toL2, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]⟩

theorem kin_ne_top (f : 𝓢(E, ℂ)) : kin (toL2 f) ≠ ⊤ :=
  ne_of_eq_of_ne (kin_domain ⟨toL2 f, schwartz_mem f⟩) ENNReal.ofReal_ne_top

/-- Kinetic energy of `exp(-u)`: with `F_j = ∂_j u` and `D_j = ∂_j F_j`, both `∫ Σ F_j² |f|²` and
`∫ Σ (D_j - F_j²) |f|²`. -/
theorem trial_kin {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {F D : ι → E → ℝ}
    (hF : ∀ j, (F j).HasTemperateGrowth)
    (h1 : ∀ j x, HasDerivAt (fun t : ℝ => u (x + t • b j)) (F j x) 0)
    (h2 : ∀ j x, HasDerivAt (fun t : ℝ => F j (x + t • b j)) (D j x) 0) :
    Integrable (fun x => (∑ j, F j x ^ 2) * ‖expS u hu hg x‖ ^ 2) ∧
    Integrable (fun x => (∑ j, D j x) * ‖expS u hu hg x‖ ^ 2) ∧
    (kin (toL2 (expS u hu hg))).toReal = ∫ x, (∑ j, F j x ^ 2) * ‖expS u hu hg x‖ ^ 2 ∧
    (kin (toL2 (expS u hu hg))).toReal =
      (∫ x, (∑ j, D j x) * ‖expS u hu hg x‖ ^ 2) - ∫ x, (∑ j, F j x ^ 2) * ‖expS u hu hg x‖ ^ 2 := by
  set f := expS u hu hg with hf
  choose i1 i2 hid using fun j => field_identity (hF j) (h2 j) f
  have i3 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i1 j
  have i4 : Integrable fun x => (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i2 j
  have hk : (kin (toL2 f)).toReal = ∑ j, ∫ x, ⟪∂_{b j} f x, ∂_{b j} f x⟫_ℝ := by
    rw [kin_schwartz b, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      real_inner_self_nonneg)]
  have hd : ∀ j x, ∂_{b j} f x = -(F j x • f x) := fun j x => expS_deriv hu hg (h1 j x)
  have e1 : (kin (toL2 f)).toReal = ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := by
    simp only [hk, Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => i2 j]
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hd, real_inner_self_eq_norm_sq, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e2 : ∫ x, (∑ j, D j x) * ‖f x‖ ^ 2 = 2 * ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := by
    have h3 : ∀ j, ∫ x, D j x * ‖f x‖ ^ 2 =
        (∫ x, ⟪∂_{b j} f x, ∂_{b j} f x⟫_ℝ) + ∫ x, F j x ^ 2 * ‖f x‖ ^ 2 := fun j => by
      have h4 := hid j
      have h5 : ∀ x, ‖∂_{b j} f x + F j x • f x‖ ^ 2 = 0 := fun x => by rw [hd]; simp
      simp only [h5, integral_zero] at h4
      linarith
    have h6 : ∫ x, (∑ j, D j x) * ‖f x‖ ^ 2 = ∑ j, ∫ x, D j x * ‖f x‖ ^ 2 := by
      simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i1 j
    have h7 : ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 = ∑ j, ∫ x, F j x ^ 2 * ‖f x‖ ^ 2 := by
      simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i2 j
    rw [h6, Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_add_distrib, ← hk, e1, h7]; ring
  exact ⟨i4, i3, e1, by rw [e2, ← e1]; ring⟩

end General

variable {N M : ℕ}

/-! ## Upper bounds from Schwartz functions -/

theorem vint_toL2 (W : Config N → ℝ) (f : 𝓢(Config N, ℂ)) : vint W (toL2 f) = ∫ x, W x * ‖f x‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [toL2_coe f] with x hx
  rw [hx]

/-- A Schwartz trial function gives an upper bound for the ground state energy. -/
theorem groundEnergy_le_schwartz (Z : Fin M → ℝ) (R : Fin M → R3) (g : ℝ) {f : 𝓢(Config N, ℂ)}
    (hf : toL2 f ≠ 0) {e : ℝ}
    (h : (kin (toL2 f)).toReal + vint (fullPot g (nuclear Z R)) (toL2 f) ≤ e * ‖toL2 f‖ ^ 2) :
    groundEnergy (molecularHamiltonian N Z R g) ≤ e := by
  let w : (molecularHamiltonian N Z R g).domain := ⟨toL2 f, schwartz_mem f⟩
  have hw : w ≠ 0 := fun h0 => hf (congrArg Subtype.val h0)
  refine (groundEnergy_le_energy (molecular_boundedBelow Z R g) hw).trans ?_
  rw [energy, operator_energy, div_le_iff₀ (by have := norm_pos_iff.mpr hf; positivity)]
  exact h

theorem le_groundEnergy {Z : Fin M → ℝ} {R : Fin M → R3} {g c : ℝ}
    (h : ∀ u : (molecularHamiltonian N Z R g).domain, c * ‖(u : L2 (Config N))‖ ^ 2 ≤
      (⟪(u : L2 (Config N)), molecularHamiltonian N Z R g u⟫_ℂ).re) :
    c ≤ groundEnergy (molecularHamiltonian N Z R g) := by
  let f : 𝓢(Config N, ℂ) := gaussS one_pos 0 0
  have hf : toL2 f ≠ 0 := gaussS_ne_zero one_pos 0 0
  have : Nonempty {u : (molecularHamiltonian N Z R g).domain // u ≠ 0} :=
    ⟨⟨⟨toL2 f, schwartz_mem f⟩, fun h0 => hf (congrArg Subtype.val h0)⟩⟩
  refine le_ciInf fun u => ?_
  have hu : 0 < ‖((u : (molecularHamiltonian N Z R g).domain) : L2 (Config N))‖ :=
    norm_pos_iff.mpr fun h0 => u.2 (Subtype.ext h0)
  rw [energy, le_div_iff₀ (by positivity)]
  exact h u

/-- Two bodies coincide only on a null set. -/
theorem pos_ne_ae (i : Fin N) (R : R3) : ∀ᵐ x : Config N, pos x i ≠ R := by
  let L : Config N →ₗ[ℝ] ℝ := (EuclideanSpace.proj (i, (0 : Fin 3)) : Config N →L[ℝ] ℝ)
  let p : Config N := EuclideanSpace.single (i, 0) (R 0)
  let A : AffineSubspace ℝ (Config N) := AffineSubspace.mk' p L.ker
  have hA : A ≠ ⊤ := by
    intro h
    have h1 : p + EuclideanSpace.single (i, 0) 1 ∈ A := by rw [h]; trivial
    have h2 := AffineSubspace.mem_mk'.mp h1
    simp [L] at h2
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_affineSubspace volume A hA)
  have h3 : pos x i = R := by simpa using hx
  refine AffineSubspace.mem_mk'.mpr ?_
  have h4 : x (i, 0) = R 0 := congrFun (congrArg WithLp.ofLp h3) 0
  simp [L, p, h4]

/-! ## The trial function -/

/-- `√(|x_i - R|² + ε)`. -/
noncomputable def rad (ε : ℝ) (i : Fin N) (R : R3) (x : Config N) : ℝ := (‖pos x i - R‖ ^ 2 + ε) * qi ε i R x

theorem rad_eq {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    rad ε i R x = √(‖pos x i - R‖ ^ 2 + ε) := by
  rw [rad, qi, ← div_eq_mul_inv, Real.div_sqrt]

theorem rad_temperate {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) : (rad ε i R).HasTemperateGrowth :=
  (((Function.hasTemperateGrowth_norm_sq R3).comp (diff_temperate i R)).add
    (Function.HasTemperateGrowth.const ε)).mul (qi_temperate hε i R)

theorem rad_deriv {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (c : Fin 3) (x : Config N) :
    HasDerivAt (fun t : ℝ => rad ε i R (x + t • cb N (i, c))) (dir ε i R c x) 0 := by
  have h1 := (qi_deriv hε i R c x).fun_inv (by simpa using (qi_pos hε i R x).ne')
  have e : (fun t : ℝ => rad ε i R (x + t • cb N (i, c))) =
      fun t => (qi ε i R (x + t • cb N (i, c)))⁻¹ := by
    funext t; rw [rad_eq hε, qi, inv_inv]
  rw [e]
  refine h1.congr_deriv ?_
  have := (qi_pos hε i R x).ne'
  simp only [zero_smul, add_zero, dir]
  field_simp

theorem rad_line_ne {ε : ℝ} {i k : Fin N} (h : k ≠ i) (R : R3) (c : Fin 3) (x : Config N) (t : ℝ) :
    rad ε k R (x + t • cb N (i, c)) = rad ε k R x := by
  rw [rad, rad, qi, qi, pos_line_ne x t h]

theorem norm_le_rad {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    ‖pos x i‖ - ‖R‖ ≤ rad ε i R x := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [rad_eq hε]
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem norm_le_sum_pos (x : Config N) : ‖x‖ ≤ ∑ i, ‖pos x i‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h1 : ‖x‖ ^ 2 = ∑ i, ‖pos x i‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  rw [h1]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

/-- `a Σ_i √(|x_i - R|² + ε)`. -/
noncomputable def radSum (a ε : ℝ) (R : R3) (x : Config N) : ℝ := a * ∑ i, rad ε i R x

theorem radSum_temperate (a : ℝ) {ε : ℝ} (hε : 0 < ε) (R : R3) :
    (radSum (N := N) a ε R).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const a).mul
    (Function.HasTemperateGrowth.sum fun i _ => rad_temperate hε i R)

theorem radSum_growth {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (R : R3) :
    ∃ a' b : ℝ, 0 < a' ∧ ∀ x : Config N, a' * ‖x‖ - b ≤ radSum a ε R x := by
  refine ⟨a, a * (N * ‖R‖), ha, fun x => ?_⟩
  have h1 : ∑ i, (‖pos x i‖ - ‖R‖) ≤ ∑ i, rad ε i R x := Finset.sum_le_sum fun i _ => norm_le_rad hε i R x
  rw [Finset.sum_sub_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [radSum, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_le_sum_pos x]) ha.le

theorem radSum_deriv (a : ℝ) {ε : ℝ} (hε : 0 < ε) (R : R3) (j : Fin N × Fin 3) (x : Config N) :
    HasDerivAt (fun t : ℝ => radSum a ε R (x + t • cb N j)) (a * dir ε j.1 R j.2 x) 0 := by
  have h1 : ∀ k : Fin N, HasDerivAt (fun t : ℝ => rad ε k R (x + t • cb N j))
      (if k = j.1 then dir ε j.1 R j.2 x else 0) 0 := by
    intro k
    by_cases h : k = j.1
    · rw [if_pos h, h]; exact rad_deriv hε j.1 R j.2 x
    · rw [if_neg h]
      have e : (fun t : ℝ => rad ε k R (x + t • cb N j)) = fun _ => rad ε k R x := by
        funext t; exact rad_line_ne h R j.2 x t
      rw [e]; exact hasDerivAt_const _ _
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h1 k).const_mul a
  refine h2.congr_deriv ?_
  simp

/-- The trial function `exp(-a Σ_i √(|x_i - R|² + ε))`. -/
noncomputable def slaterS (N : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (R : R3) : 𝓢(Config N, ℂ) :=
  expS (radSum a ε R) (radSum_temperate a hε R) (radSum_growth ha hε R)

theorem sum_dir_sq {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (x : Config N) :
    ∑ c, dir ε i R c x ^ 2 = 1 - ε * qi ε i R x ^ 2 := by
  have h1 : ∑ c, (pos x i - R) c ^ 2 = ‖pos x i - R‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [dir, mul_pow, ← Finset.sum_mul, h1]
  linarith [qi_sq hε i R x]

/-- `∫ |f|²/(|x_i - R|² + ε) ≤ 4 · kinetic energy`. -/
theorem qi_sq_le {ε : ℝ} (hε : 0 < ε) (i : Fin N) (R : R3) (f : 𝓢(Config N, ℂ)) :
    Integrable (fun x => qi ε i R x ^ 2 * ‖f x‖ ^ 2) ∧
    ∫ x, qi ε i R x ^ 2 * ‖f x‖ ^ 2 ≤ 4 * (kin (toL2 f)).toReal := by
  let v : Fin 3 → Config N := fun c => cb N (i, c)
  have hv : Orthonormal ℝ v := (cb N).orthonormal.comp _ fun _ _ h => congrArg Prod.snd h
  have e : ∀ x, qi ε i R x ^ 2 = reg v (fun c => R c) ε x := fun x => by
    have h1 : rho v (fun c => R c) x = ‖pos x i - R‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, rho]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [coord, v, cb, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp [pos]
    rw [reg, h1, qi, inv_pow, Real.sq_sqrt (by positivity)]
  have h2 := hardy_reg (a := fun c => R c) hv hε f
  have h3 : ∑ c, ∫ x, ⟪∂_{v c} f x, ∂_{v c} f x⟫_ℝ ≤ (kin (toL2 f)).toReal := by
    rw [kin_schwartz (cb N), ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      real_inner_self_nonneg), Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun i' => ∑ c, ∫ x, ⟪∂_{cb N (i', c)} f x, ∂_{cb N (i', c)} f x⟫_ℝ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => real_inner_self_nonneg)
      (Finset.mem_univ i)
  simp only [e]
  refine ⟨?_, by linarith⟩
  refine (integrable_inner (SchwartzMap.smulLeftCLM ℂ (reg v (fun c => R c) ε) f) f).congr
    (Eventually.of_forall fun x => ?_)
  simp only [SchwartzMap.smulLeftCLM_apply_apply (reg_temperate hε), real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- Energy of the trial function without repulsion: `-N Z²/4` up to `O(√ε)`. -/
theorem slaterS_energy {Z ε : ℝ} (hZ : 0 < Z) (hε : 0 < ε) (hε1 : ε ≤ 1) (R : R3) :
    (kin (toL2 (slaterS N (half_pos hZ) hε R))).toReal -
        vint (attraction (fun _ : Fin 1 => Z) fun _ => R) (toL2 (slaterS N (half_pos hZ) hε R)) ≤
      (-(N * Z ^ 2 / 4) + √ε * ((Z + Z ^ 2) * (N * (N * Z ^ 2)))) *
        ‖toL2 (slaterS N (half_pos hZ) hε R)‖ ^ 2 := by
  let F : Fin N × Fin 3 → Config N → ℝ := fun j x => Z / 2 * dir ε j.1 R j.2 x
  let D : Fin N × Fin 3 → Config N → ℝ := fun j x =>
    Z / 2 * (qi ε j.1 R x - (pos x j.1 - R) j.2 ^ 2 * qi ε j.1 R x ^ 3)
  obtain ⟨i1, i2, k1, k2⟩ := trial_kin (radSum_temperate (Z / 2) hε R) (radSum_growth (half_pos hZ) hε R)
    (cb N) (F := F) (D := D)
    (fun j => (Function.HasTemperateGrowth.const _).mul (dir_temperate hε j.1 R j.2))
    (fun j x => radSum_deriv (Z / 2) hε R j x) (fun j x => (dir_deriv hε j.1 R j.2 x).const_mul _)
  set f := slaterS N (half_pos hZ) hε R with hf
  change Integrable fun x => (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 at i1
  change Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 at i2
  change (kin (toL2 f)).toReal = ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 at k1
  change (kin (toL2 f)).toReal = (∫ x, (∑ j, D j x) * ‖f x‖ ^ 2) - ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 at k2
  have hF : ∀ x, ∑ j, F j x ^ 2 = Z ^ 2 / 4 * ∑ i, (1 - ε * qi ε i R x ^ 2) := fun x => by
    simp only [F, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, sum_dir_sq hε]; ring
  have hD : ∀ x, ∑ j, D j x = Z / 2 * ∑ i, (2 * qi ε i R x + ε * qi ε i R x ^ 3) := fun x => by
    simp only [D, Fintype.sum_prod_type, ← Finset.mul_sum, sum_dir_deriv hε]
  have iq := fun i => (qi_sq_le hε i R f).1
  have iS : Integrable fun x => (∑ i, qi ε i R x ^ 2) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun i _ => iq i
  have hk : (kin (toL2 f)).toReal ≤ N * Z ^ 2 / 4 * ‖toL2 f‖ ^ 2 := by
    rw [k1, toL2_norm_sq, ← integral_const_mul]
    refine integral_mono i1 ((integrable_sq f).const_mul _) fun x =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hF]
    have : ∑ i, (1 - ε * qi ε i R x ^ 2) ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have := mul_nonneg hε.le (sq_nonneg (qi ε i R x)); linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    nlinarith [sq_nonneg Z]
  have hS : ∫ x, (∑ i, qi ε i R x ^ 2) * ‖f x‖ ^ 2 ≤ N * (N * Z ^ 2) * ‖toL2 f‖ ^ 2 := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => iq i]
    refine (Finset.sum_le_sum fun i _ => (qi_sq_le hε i R f).2).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ N * 4)
    linarith
  have iA : Integrable fun x => attraction (fun _ : Fin 1 => Z) (fun _ => R) x * ‖f x‖ ^ 2 := by
    refine ((attraction_formBdd (fun _ : Fin 1 => Z) fun _ => R).integrable (kin_ne_top f)).congr ?_
    filter_upwards [toL2_coe f] with x hx
    rw [hx]
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  have hpt : ∀ᵐ x : Config N, (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 -
      attraction (fun _ : Fin 1 => Z) (fun _ => R) x * ‖f x‖ ^ 2 ≤
      -(N * Z ^ 2 / 4) * ‖f x‖ ^ 2 + √ε * (Z + Z ^ 2) * ((∑ i, qi ε i R x ^ 2) * ‖f x‖ ^ 2) := by
    filter_upwards [ae_all_iff.mpr fun i => pos_ne_ae i R] with x hx
    rw [hF, hD, ← sub_mul, ← sub_mul, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e : -(N * Z ^ 2 / 4) = ∑ _i : Fin N, (-(Z ^ 2 / 4)) := by simp; ring
    rw [e]
    simp only [attraction, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr : 0 < ‖pos x i - R‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))
    have hq := qi_pos hε i R x
    have h1 : qi ε i R x ≤ 1 / ‖pos x i - R‖ := by
      rw [le_div_iff₀ hr, mul_comm]; exact norm_mul_qi_le hε i R x
    have h2 : √ε * qi ε i R x ≤ 1 := by
      have h3 : 0 < ‖pos x i - R‖ ^ 2 + ε := by positivity
      rw [qi, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr h3)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h4 : ε = √ε * √ε := (Real.mul_self_sqrt hε.le).symm
    have h5 : √ε ≤ 1 := Real.sqrt_le_one.mpr hε1
    have h6 : ε * qi ε i R x ^ 3 ≤ √ε * qi ε i R x ^ 2 := by
      have h12 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ √ε * qi ε i R x ^ 2)
      calc ε * qi ε i R x ^ 3 = √ε * √ε * qi ε i R x ^ 3 := by rw [← h4]
        _ = √ε * qi ε i R x * (√ε * qi ε i R x ^ 2) := by ring
        _ ≤ _ := h12.trans_eq (one_mul _)
    have h7 : ε * qi ε i R x ^ 2 ≤ √ε * qi ε i R x ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left h1 hZ.le
    have h9 := mul_le_mul_of_nonneg_left h6 hZ.le
    have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg Z)
    have h11 : 0 ≤ √ε * qi ε i R x ^ 2 := by positivity
    rw [mul_one_div] at h8
    linarith [mul_nonneg hZ.le h11, mul_nonneg (sq_nonneg Z) h11]
  have i5 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := i2.sub i1
  rw [vint_toL2, k2, ← integral_sub i2 i1, ← integral_sub i5 iA]
  have i6 : Integrable fun x => -(N * Z ^ 2 / 4) * ‖f x‖ ^ 2 +
      √ε * (Z + Z ^ 2) * ((∑ i, qi ε i R x ^ 2) * ‖f x‖ ^ 2) :=
    ((integrable_sq f).const_mul _).add (iS.const_mul _)
  refine (integral_mono_ae (i5.sub iA) i6 hpt).trans ?_
  rw [integral_add ((integrable_sq f).const_mul _) (iS.const_mul _), integral_const_mul,
    integral_const_mul, ← toL2_norm_sq]
  have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ √ε * (Z + Z ^ 2))
  linarith

theorem ground_of_no_repulsion {Z : ℝ} (hZ : 0 < Z) (R : R3) {g : ℝ} (hg : 0 ≤ g)
    (h0 : ∀ x : Config N, repulsion g x = 0) :
    groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => R) g) = -(N * Z ^ 2 / 4) := by
  refine le_antisymm ?_ (le_groundEnergy fun u => ?_)
  · have h1 : ∀ n : ℕ, groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => R) g) ≤
        -(N * Z ^ 2 / 4) + √(1 / ((n : ℝ) + 1)) * ((Z + Z ^ 2) * (N * (N * Z ^ 2))) := fun n => by
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      refine groundEnergy_le_schwartz _ _ _ (f := slaterS N (half_pos hZ) hε R) (expS_ne_zero _ _) ?_
      have h2 := slaterS_energy (N := N) hZ hε
        (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]) R
      have h3 : fullPot (N := N) g (nuclear (fun _ : Fin 1 => Z) fun _ => R) =
          fun x => -attraction (fun _ : Fin 1 => Z) (fun _ => R) x := by
        rw [fullPot_eq]; funext x; rw [h0]; ring
      have h4 : vint (fullPot (N := N) g (nuclear (fun _ : Fin 1 => Z) fun _ => R))
          (toL2 (slaterS N (half_pos hZ) hε R)) =
          -vint (attraction (fun _ : Fin 1 => Z) fun _ => R) (toL2 (slaterS N (half_pos hZ) hε R)) := by
        rw [h3, vint, vint, ← integral_neg]; simp only [neg_mul]
      rw [h4]; linarith
    have h5 : Tendsto (fun n : ℕ => -(N * Z ^ 2 / 4) +
        √(1 / ((n : ℝ) + 1)) * ((Z + Z ^ 2) * (N * (N * Z ^ 2)))) atTop (𝓝 (-(N * Z ^ 2 / 4))) := by
      have h6 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.sqrt_zero] at h6
      simpa using (h6.mul_const ((Z + Z ^ 2) * (N * (N * Z ^ 2)))).const_add (-(N * Z ^ 2 / 4))
    exact ge_of_tendsto' h5 h1
  · have h := molecular_ge (fun _ : Fin 1 => hZ.le) (fun _ => R) hg u
    simpa using h

/-- **Hydrogen-like atom**: one electron, nuclear charge `Z > 0`. -/
theorem hydrogen_ground {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    groundEnergy (molecularHamiltonian 1 (fun _ : Fin 1 => Z) (fun _ => R) 0) = -(Z ^ 2 / 4) := by
  have h := ground_of_no_repulsion (N := 1) hZ R le_rfl fun x => by simp [repulsion]
  simpa using h

/-- `N` electrons without repulsion and without the Pauli principle. -/
theorem hydrogenic_ground (N : ℕ) {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    groundEnergy (molecularHamiltonian N (fun _ : Fin 1 => Z) (fun _ => R) 0) = -(N * Z ^ 2 / 4) :=
  ground_of_no_repulsion hZ R le_rfl fun x => by simp [repulsion]

end PhysChem.Quantum
