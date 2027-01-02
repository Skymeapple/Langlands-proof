import Mathlib

/-!
# Hardy's inequality for one relative coordinate

`E` is the configuration space of any number of particles, `v₁, v₂, v₃` are orthonormal vectors in
`E` and `ρ x = Σ_j (⟪v_j, x⟫ - a_j)²` is the squared distance in those three directions (electron to
nucleus, or electron to electron). For Schwartz functions `∫ |f|² / ρ ≤ 4 ⟪f, -Δ f⟫`.

Proof: with `s = ρ + ε` and `F_j = (⟪v_j, x⟫ - a_j) / s`, expand `0 ≤ Σ_j ∫ |∂_j f + F_j f / 2|²`,
integrate by parts, and let `ε → 0`.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Finset
open scoped SchwartzMap LineDeriv Laplacian InnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Defs

variable (v : Fin 3 → E) (a : Fin 3 → ℝ)

def coord (j : Fin 3) (x : E) : ℝ := ⟪v j, x⟫_ℝ - a j

/-- Squared distance from `a` in the directions `v`. -/
def rho (x : E) : ℝ := ∑ j, coord v a j x ^ 2

noncomputable def reg (ε : ℝ) (x : E) : ℝ := (rho v a x + ε)⁻¹

noncomputable def field (ε : ℝ) (j : Fin 3) (x : E) : ℝ := coord v a j x * reg v a ε x

end Defs

variable {v : Fin 3 → E} {a : Fin 3 → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rho_nonneg (x : E) : 0 ≤ rho v a x := sum_nonneg fun _ _ => sq_nonneg _

theorem reg_pos {ε : ℝ} (hε : 0 < ε) (x : E) : 0 < reg v a ε x :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (rho_nonneg x) hε)

theorem coord_temperate (j : Fin 3) : (coord v a j).HasTemperateGrowth := by
  unfold coord; fun_prop

/-- The three relative coordinates, scaled by `c`. -/
noncomputable def rel (v : Fin 3 → E) (a : Fin 3 → ℝ) (c : ℝ) (x : E) : EuclideanSpace ℝ (Fin 3) :=
  ∑ j, (c * coord v a j x) • EuclideanSpace.single j (1 : ℝ)

theorem rel_temperate (c : ℝ) : (rel v a c).HasTemperateGrowth := by
  unfold rel
  refine Function.HasTemperateGrowth.sum fun j _ => ?_
  have h : (fun x => c * coord v a j x).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).mul (coord_temperate j)
  exact h.smul (Function.HasTemperateGrowth.const _)

theorem norm_rel_sq (c : ℝ) (x : E) : ‖rel v a c x‖ ^ 2 = c ^ 2 * rho v a x := by
  rw [EuclideanSpace.norm_sq_eq, rho, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : (rel v a c x) i = c * coord v a i x := by simp [rel, Pi.single_apply]
  rw [this, Real.norm_eq_abs, sq_abs, mul_pow]

theorem reg_temperate {ε : ℝ} (hε : 0 < ε) : (reg v a ε).HasTemperateGrowth := by
  have h1 : (fun x => (1 + ‖rel v a (√ε)⁻¹ x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin 3)) (-1)).comp
      (rel_temperate _)
  have h2 : reg v a ε = fun x => ε⁻¹ * (1 + ‖rel v a (√ε)⁻¹ x‖ ^ 2) ^ (-1 : ℝ) := by
    funext x
    rw [Real.rpow_neg_one, norm_rel_sq, inv_pow, Real.sq_sqrt hε.le, reg, ← mul_inv]
    congr 1
    field_simp
    ring
  rw [h2]
  exact (Function.HasTemperateGrowth.const _).mul h1

theorem field_temperate {ε : ℝ} (hε : 0 < ε) (j : Fin 3) : (field v a ε j).HasTemperateGrowth :=
  (coord_temperate j).mul (reg_temperate hε)

theorem hasLineDerivAt_coord (hv : Orthonormal ℝ v) (k j : Fin 3) (x : E) :
    HasDerivAt (fun t : ℝ => coord v a k (x + t • v j)) (if k = j then 1 else 0) 0 := by
  have h : (fun t : ℝ => coord v a k (x + t • v j)) =
      fun t => coord v a k x + t * (if k = j then 1 else 0) := by
    funext t
    simp only [coord, inner_add_right, real_inner_smul_right, orthonormal_iff_ite.mp hv k j]
    ring
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if k = j then (1 : ℝ) else 0)).const_add
    (coord v a k x)

/-- `∂_j F_j = 1/s - 2 y_j² / s²`. -/
theorem field_lineDeriv (hv : Orthonormal ℝ v) {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (x : E) :
    HasDerivAt (fun t : ℝ => field v a ε j (x + t • v j))
      (reg v a ε x - 2 * coord v a j x ^ 2 * reg v a ε x ^ 2) 0 := by
  have hs : rho v a x + ε ≠ 0 := (add_pos_of_nonneg_of_pos (rho_nonneg x) hε).ne'
  have hc := hasLineDerivAt_coord (a := a) hv
  have hr : HasDerivAt (fun t : ℝ => rho v a (x + t • v j)) (2 * coord v a j x) 0 := by
    have h := HasDerivAt.fun_sum (u := univ) fun k _ => (hc k j x).pow 2
    have h' : HasDerivAt (fun t : ℝ => rho v a (x + t • v j)) _ 0 := h
    refine h'.congr_deriv ?_
    simp [mul_ite]
  have h0 : x + (0 : ℝ) • v j = x := by simp
  have hreg : HasDerivAt (fun t : ℝ => reg v a ε (x + t • v j))
      (-(2 * coord v a j x) / (rho v a x + ε) ^ 2) 0 := by
    have h := (hr.add_const ε).fun_inv (by rw [h0]; exact hs)
    rw [h0] at h
    exact h
  have h := (hc j j x).fun_mul hreg
  rw [h0, if_pos rfl] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℝ => field v a ε j (x + t • v j)) h ?_
  simp only [reg]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_inner (f g : 𝓢(E, ℂ)) : Integrable fun x => ⟪f x, g x⟫_ℝ :=
  (SchwartzMap.pairing (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) f g).integrable

theorem integral_inner_deriv (f g : 𝓢(E, ℂ)) (w : E) :
    ∫ x, ⟪f x, ∂_{w} g x⟫_ℝ = -∫ x, ⟪∂_{w} f x, g x⟫_ℝ :=
  SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left f g
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) w

/-- The regularised inequality. -/
theorem hardy_reg (hv : Orthonormal ℝ v) {ε : ℝ} (hε : 0 < ε) (f : 𝓢(E, ℂ)) :
    1 / 4 * ∫ x, reg v a ε x * ‖f x‖ ^ 2 ≤ ∑ j, ∫ x, ⟪∂_{v j} f x, ∂_{v j} f x⟫_ℝ := by
  let g : Fin 3 → 𝓢(E, ℂ) := fun j => SchwartzMap.smulLeftCLM ℂ (field v a ε j) f
  have hg : ∀ j x, g j x = field v a ε j x • f x := fun j x =>
    SchwartzMap.smulLeftCLM_apply_apply (field_temperate hε j) f x
  let q : Fin 3 → E → ℝ := fun j x => ⟪∂_{v j} (g j) x, f x⟫_ℝ - ⟪g j x, ∂_{v j} f x⟫_ℝ
  have hq : ∀ j x, q j x = (reg v a ε x - 2 * coord v a j x ^ 2 * reg v a ε x ^ 2) * ‖f x‖ ^ 2 := by
    intro j x
    have h3 : ∂_{v j} (g j) x = field v a ε j x • ∂_{v j} f x +
        (reg v a ε x - 2 * coord v a j x ^ 2 * reg v a ε x ^ 2) • f x := by
      have h1 : HasDerivAt (fun t : ℝ => f (x + t • v j)) (∂_{v j} f x) 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact (SchwartzMap.hasFDerivAt f x).hasLineDerivAt (v j)
      have h2 : HasDerivAt (fun t : ℝ => g j (x + t • v j)) (∂_{v j} (g j) x) 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact (SchwartzMap.hasFDerivAt (g j) x).hasLineDerivAt (v j)
      have h4 := (field_lineDeriv (a := a) hv hε j x).fun_smul h1
      simp only [hg] at h2
      have h5 := h2.unique h4
      simpa using h5
    simp only [q]
    rw [h3, hg, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm (f x) (∂_{v j} f x)]
    ring
  have hqi : ∀ j, Integrable (q j) := fun j => (integrable_inner _ _).sub (integrable_inner _ _)
  -- one direction
  have one : ∀ j, ∫ x, (1 / 2 * q j x - 1 / 4 * ⟪g j x, g j x⟫_ℝ) ≤
      ∫ x, ⟪∂_{v j} f x, ∂_{v j} f x⟫_ℝ := by
    intro j
    have h1 : ∫ x, q j x = -2 * ∫ x, ⟪g j x, ∂_{v j} f x⟫_ℝ := by
      simp only [q]
      rw [integral_sub (integrable_inner _ _) (integrable_inner _ _)]
      linarith [integral_inner_deriv (g j) f (v j)]
    have h2 : 0 ≤ ∫ x, (⟪∂_{v j} f x, ∂_{v j} f x⟫_ℝ + ⟪g j x, ∂_{v j} f x⟫_ℝ +
        1 / 4 * ⟪g j x, g j x⟫_ℝ) := by
      refine integral_nonneg fun x => ?_
      have h3 := real_inner_self_nonneg (x := ∂_{v j} f x + (1 / 2 : ℝ) • g j x)
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (g j x) (∂_{v j} f x)] at h3
      change 0 ≤ _
      linarith
    have i1 : Integrable fun x => ⟪∂_{v j} f x, ∂_{v j} f x⟫_ℝ + ⟪g j x, ∂_{v j} f x⟫_ℝ :=
      (integrable_inner _ _).add (integrable_inner _ _)
    have i2 : Integrable fun x => 1 / 4 * ⟪g j x, g j x⟫_ℝ := (integrable_inner _ _).const_mul _
    rw [integral_add i1 i2, integral_add (integrable_inner _ _) (integrable_inner _ _)] at h2
    rw [integral_sub ((hqi j).const_mul _) ((integrable_inner _ _).const_mul _),
      integral_const_mul, integral_const_mul, h1]
    rw [integral_const_mul] at h2
    linarith
  refine le_trans ?_ (sum_le_sum fun j _ => one j)
  have hi : ∀ j ∈ (univ : Finset (Fin 3)),
      Integrable fun x => 1 / 2 * q j x - 1 / 4 * ⟪g j x, g j x⟫_ℝ := fun j _ =>
    ((hqi j).const_mul _).sub ((integrable_inner _ _).const_mul _)
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_mono ?_ (integrable_finsetSum _ hi) fun x => ?_
  · have h := integrable_inner (SchwartzMap.smulLeftCLM ℂ (reg v a ε) f) f
    refine (h.congr (Eventually.of_forall fun x => ?_)).const_mul _
    simp only [SchwartzMap.smulLeftCLM_apply_apply (reg_temperate hε), real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  · have h1 : ∑ j, (1 / 2 * q j x - 1 / 4 * ⟪g j x, g j x⟫_ℝ) =
        (3 / 2 * reg v a ε x - 5 / 4 * rho v a x * reg v a ε x ^ 2) * ‖f x‖ ^ 2 := by
      simp only [hq, hg, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        field, rho, Fin.sum_univ_three]
      ring
    have h2 : rho v a x * reg v a ε x ≤ 1 := by
      have := rho_nonneg (v := v) (a := a) x
      rw [reg, ← div_eq_mul_inv, div_le_one (by linarith)]; linarith
    change 1 / 4 * (reg v a ε x * ‖f x‖ ^ 2) ≤ ∑ j, (1 / 2 * q j x - 1 / 4 * ⟪g j x, g j x⟫_ℝ)
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h2 (reg_pos (v := v) (a := a) hε x).le]

/-- Three orthonormal directions carry at most the whole kinetic energy. -/
theorem sum_deriv_le_kinetic (hv : Orthonormal ℝ v) (f : 𝓢(E, ℂ)) :
    ∑ j, ∫ x, ⟪∂_{v j} f x, ∂_{v j} f x⟫_ℝ ≤ -∫ x, ⟪f x, Δ f x⟫_ℝ := by
  classical
  obtain ⟨u, b, hu, hb⟩ := hv.toSubtypeRange.exists_orthonormalBasis_extension
  let K : E → ℝ := fun w => ∫ x, ⟪∂_{w} f x, ∂_{w} f x⟫_ℝ
  have h1 : -∫ x, ⟪f x, Δ f x⟫_ℝ = ∑ i : u, K i := by
    have e : ∀ x, ⟪f x, Δ f x⟫_ℝ = ∑ i, ⟪f x, ∂_{b i} (∂_{b i} f) x⟫_ℝ := by
      intro x
      rw [SchwartzMap.laplacian_eq_sum b, _root_.sum_apply, inner_sum]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => integrable_inner _ _, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_inner_deriv, neg_neg, hb]
  rw [h1, sum_coe_sort u K, ← sum_image (f := K) (s := univ) (g := v) fun i _ j _ h =>
    hv.linearIndependent.injective h]
  refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ =>
    integral_nonneg fun x => real_inner_self_nonneg
  obtain ⟨j, -, rfl⟩ := mem_image.mp hw
  exact hu ⟨j, rfl⟩

/-- **Hardy's inequality** in the directions `v`. (Where `ρ = 0` the quotient is `0` in Lean; this
set is null.) -/
theorem hardy (hv : Orthonormal ℝ v) (f : 𝓢(E, ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / rho v a x) ≤
      ENNReal.ofReal (4 * -∫ x, ⟪f x, Δ f x⟫_ℝ) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hint : ∀ n, Integrable fun x => reg v a (ε n) x * ‖f x‖ ^ 2 := by
    intro n
    have h := integrable_inner (SchwartzMap.smulLeftCLM ℂ (reg v a (ε n)) f) f
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply (reg_temperate (hε n)), real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (reg v a (ε n) x * ‖f x‖ ^ 2) ≤
      ENNReal.ofReal (4 * -∫ x, ⟪f x, Δ f x⟫_ℝ) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall fun x =>
      mul_nonneg (reg_pos (hε n) x).le (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [hardy_reg (a := a) hv (hε n) f, sum_deriv_le_kinetic hv f]
  have hpt : ∀ x, ENNReal.ofReal (‖f x‖ ^ 2 / rho v a x) ≤
      liminf (fun n => ENNReal.ofReal (reg v a (ε n) x * ‖f x‖ ^ 2)) atTop := by
    intro x
    rcases (rho_nonneg (v := v) (a := a) x).eq_or_lt with h | h
    · rw [← h]; simp
    · refine le_of_eq (Tendsto.liminf_eq ?_).symm
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n => rho v a x + ε n) atTop (𝓝 (rho v a x)) := by
        simpa using tendsto_const_nhds.add hlim
      have h2 := (h1.inv₀ h.ne').mul_const (‖f x‖ ^ 2)
      rw [div_eq_inv_mul]
      exact h2
  calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (reg v a (ε n) x * ‖f x‖ ^ 2)) atTop :=
        lintegral_mono hpt
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (reg v a (ε n) x * ‖f x‖ ^ 2)) atTop :=
        lintegral_liminf_le' fun n => (hint n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbound n)

end PhysChem.Quantum
