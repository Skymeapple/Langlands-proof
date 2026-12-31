import Mathlib
import Modularity32.Form
import Modularity32.EtaCoeff

/-!
# The `q`-expansion of `η(4z)² η(8z)²`

Its coefficients, in the sense of Mathlib's `qExpansion`, are the integers `a n` of
`Challenge.lean`.
-/

namespace Modularity32

open UpperHalfPlane ModularForm Filter Topology Complex
open scoped Real

local notation "𝕢" => Function.Periodic.qParam

/-! ## The product on the unit disc -/

/-- `∏_{n ≥ 1} (1 − qⁿ)`. -/
noncomputable def Gfun (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

/-- `q ∏ (1 − q^{4n})² (1 − q^{8n})²` as a function of `q`. -/
noncomputable def Ffun (q : ℂ) : ℂ := q * (Gfun (q ^ 4) ^ 2 * Gfun (q ^ 8) ^ 2)

theorem Gfun_differentiableOn : DifferentiableOn ℂ Gfun (Metric.ball 0 1) :=
  differentiableOn_tprod_one_sub_pow

theorem pow_mapsTo_ball {k : ℕ} (hk : k ≠ 0) :
    Set.MapsTo (fun q : ℂ => q ^ k) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro q hq
  simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
  exact pow_lt_one₀ (norm_nonneg _) hq hk

theorem Ffun_differentiableOn : DifferentiableOn ℂ Ffun (Metric.ball 0 1) := by
  have h4 : DifferentiableOn ℂ (fun q : ℂ => Gfun (q ^ 4)) (Metric.ball 0 1) :=
    Gfun_differentiableOn.comp (by fun_prop) (pow_mapsTo_ball (by norm_num))
  have h8 : DifferentiableOn ℂ (fun q : ℂ => Gfun (q ^ 8)) (Metric.ball 0 1) :=
    Gfun_differentiableOn.comp (by fun_prop) (pow_mapsTo_ball (by norm_num))
  unfold Ffun
  exact differentiableOn_id.mul ((h4.pow 2).mul (h8.pow 2))

theorem Gfun_zero : Gfun 0 = 1 := by
  simp [Gfun]

theorem Ffun_zero : Ffun 0 = 0 := by
  simp [Ffun]

/-! ## `fFun` in terms of `q` -/

theorem qParam_one_mul (k : ℕ) (z : ℂ) : 𝕢 1 (k * z) = 𝕢 1 z ^ k := by
  simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem eta_eq (w : ℂ) : η w = 𝕢 24 w * Gfun (𝕢 1 w) := rfl

theorem fFun_eq_Ffun (z : ℍ) : fFun z = Ffun (𝕢 1 z) := by
  have h4 : 𝕢 1 (4 * (z : ℂ)) = 𝕢 1 z ^ 4 := by exact_mod_cast qParam_one_mul 4 z
  have h8 : 𝕢 1 (8 * (z : ℂ)) = 𝕢 1 z ^ 8 := by exact_mod_cast qParam_one_mul 8 z
  have hq : 𝕢 24 (4 * (z : ℂ)) ^ 2 * 𝕢 24 (8 * (z : ℂ)) ^ 2 = 𝕢 1 z := by
    simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold fFun Ffun
  rw [eta_eq, eta_eq, h4, h8, ← hq]
  ring

theorem norm_qParam_lt_one (z : ℍ) : ‖𝕢 1 (z : ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

/-- The product form of `η(4z)² η(8z)²`. -/
theorem fFun_eq_q_prod (z : ℍ) :
    fFun z = 𝕢 1 z *
      ∏' k : ℕ, ((1 - 𝕢 1 z ^ (4 * (k + 1))) ^ 2 * (1 - 𝕢 1 z ^ (8 * (k + 1))) ^ 2) := by
  rw [fFun_eq_Ffun, Ffun]
  congr 1
  have hq := norm_qParam_lt_one z
  have m4 : Multipliable fun n : ℕ => 1 - (𝕢 1 (z : ℂ) ^ 4) ^ (n + 1) :=
    multipliable_one_sub_pow (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num))
  have m8 : Multipliable fun n : ℕ => 1 - (𝕢 1 (z : ℂ) ^ 8) ^ (n + 1) :=
    multipliable_one_sub_pow (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num))
  unfold Gfun
  rw [← m4.tprod_pow 2, ← m8.tprod_pow 2, ← (m4.pow 2).tprod_mul (m8.pow 2)]
  simp only [pow_mul]

/-- `η(4z)² η(8z)²` tends to zero at `i∞`. -/
theorem fFun_isZeroAtImInfty : IsZeroAtImInfty fFun := by
  have hc : ContinuousAt Ffun 0 :=
    (Ffun_differentiableOn.differentiableAt
      (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have ht : Tendsto Ffun (𝓝 0) (𝓝 0) := by simpa [Ffun_zero] using hc.tendsto
  have hq : Tendsto (fun τ : ℍ => 𝕢 1 (τ : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  exact (ht.comp hq).congr fun z => (fFun_eq_Ffun z).symm

/-- The cusp function of `fFun` is `Ffun` on the unit disc. -/
theorem cuspFunction_fFun_eqOn : Set.EqOn (cuspFunction 1 fFun) Ffun (Metric.ball 0 1) := by
  intro q hq
  by_cases hq0 : q = 0
  · rw [hq0, Ffun_zero]
    exact Function.Periodic.cuspFunction_zero_of_zero_at_inf one_pos
      fFun_isZeroAtImInfty.zero_at_infty_comp_ofComplex
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    have h1 := fFun_eq_Ffun ⟨_, him⟩
    rw [show ((⟨_, him⟩ : ℍ) : ℂ) = Function.Periodic.invQParam 1 q from rfl,
      Function.Periodic.qParam_right_inv one_ne_zero hq0] at h1
    simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0,
      ofComplex_apply_of_im_pos him, h1]

/-! ## Partial products -/

open Polynomial in
/-- The partial product as a complex polynomial. -/
noncomputable def etaPolyC (m : ℕ) : ℂ[X] := (etaPoly m).map (Int.castRingHom ℂ)

/-- Partial products of `Gfun`. -/
noncomputable def Gpart (m : ℕ) (q : ℂ) : ℂ := ∏ i ∈ Finset.range m, (1 - q ^ (i + 1))

open Polynomial in
theorem etaPolyC_eval (m : ℕ) (x : ℂ) :
    (etaPolyC m).eval x = x * (Gpart m (x ^ 4) ^ 2 * Gpart m (x ^ 8) ^ 2) := by
  unfold etaPolyC etaPoly Gpart
  simp only [Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Polynomial.map_mul, eval_mul, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    ring

open Polynomial in
theorem etaPoly_coeff_succ {n m : ℕ} (h : n ≤ m) :
    (etaPoly (m + 1)).coeff n = (etaPoly m).coeff n := by
  have e : etaPoly (m + 1) = etaPoly m +
      X ^ (4 * (m + 1)) * (etaPoly m * ((X ^ (4 * (m + 1)) - 2) * (1 - X ^ (8 * (m + 1))) ^ 2
        + X ^ (4 * (m + 1)) * (X ^ (8 * (m + 1)) - 2))) := by
    unfold etaPoly
    rw [Finset.prod_Icc_succ_top (by omega)]
    rw [show (X : ℤ[X]) ^ (8 * (m + 1)) = (X ^ (4 * (m + 1))) ^ 2 by ring]
    ring
  rw [e, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem etaPoly_coeff_of_le {n m : ℕ} (h : n ≤ m) : (etaPoly m).coeff n = a n := by
  rw [a_eq_coeff]
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [etaPoly_coeff_succ hm, ih]

/-! ## Locally uniform convergence and Taylor coefficients -/

theorem tendstoLocallyUniformlyOn_const' {f : ℂ → ℂ} {s : Set ℂ} :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop s := by
  intro u hu x _
  exact ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

theorem Gpart_tendsto :
    TendstoLocallyUniformlyOn Gpart Gfun atTop (Metric.ball 0 1) := by
  have h := multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  exact h.tendstoLocallyUniformlyOn_finsetRange

open Polynomial in
theorem etaPolyC_tendsto :
    TendstoLocallyUniformlyOn (fun m x => (etaPolyC m).eval x) Ffun atTop (Metric.ball 0 1) := by
  have c4 : ContinuousOn (fun q : ℂ => Gfun (q ^ 4)) (Metric.ball 0 1) :=
    Gfun_differentiableOn.continuousOn.comp (by fun_prop) (pow_mapsTo_ball (by norm_num))
  have c8 : ContinuousOn (fun q : ℂ => Gfun (q ^ 8)) (Metric.ball 0 1) :=
    Gfun_differentiableOn.continuousOn.comp (by fun_prop) (pow_mapsTo_ball (by norm_num))
  have t4 : TendstoLocallyUniformlyOn (fun m (q : ℂ) => Gpart m (q ^ 4))
      (fun q => Gfun (q ^ 4)) atTop (Metric.ball 0 1) :=
    Gpart_tendsto.comp (fun q : ℂ => q ^ 4) (pow_mapsTo_ball (by norm_num)) (by fun_prop)
  have t8 : TendstoLocallyUniformlyOn (fun m (q : ℂ) => Gpart m (q ^ 8))
      (fun q => Gfun (q ^ 8)) atTop (Metric.ball 0 1) :=
    Gpart_tendsto.comp (fun q : ℂ => q ^ 8) (pow_mapsTo_ball (by norm_num)) (by fun_prop)
  have t44 := t4.mul₀ t4 c4 c4
  have t88 := t8.mul₀ t8 c8 c8
  have t48 := t44.mul₀ t88 (c4.mul c4) (c8.mul c8)
  have tid : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) => q) (fun q => q) atTop
      (Metric.ball 0 1) := tendstoLocallyUniformlyOn_const'
  have t := tid.mul₀ t48 continuousOn_id ((c4.mul c4).mul (c8.mul c8))
  refine (t.congr fun m x _ => ?_).congr_right fun x _ => ?_
  · simp only [Pi.mul_apply, etaPolyC_eval]; ring
  · simp only [Pi.mul_apply, Ffun]; ring

open Polynomial in
theorem iteratedDeriv_polynomial (n : ℕ) (p : ℂ[X]) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext x
    exact Polynomial.deriv _

open Polynomial in
theorem iteratedDeriv_tendsto (n : ℕ) :
    TendstoLocallyUniformlyOn (fun m => iteratedDeriv n (fun x => (etaPolyC m).eval x))
      (iteratedDeriv n Ffun) atTop (Metric.ball 0 1) := by
  induction n with
  | zero => simpa using etaPolyC_tendsto
  | succ n ih =>
    have h := ih.deriv (Eventually.of_forall fun m => by
      rw [iteratedDeriv_polynomial]
      exact (Polynomial.differentiable _).differentiableOn) Metric.isOpen_ball
    simp only [iteratedDeriv_succ]
    exact h

open Polynomial in
theorem iteratedDeriv_etaPolyC_zero {n m : ℕ} (h : n ≤ m) :
    iteratedDeriv n (fun x => (etaPolyC m).eval x) 0 = (n.factorial : ℂ) * (a n : ℂ) := by
  rw [iteratedDeriv_polynomial]
  simp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    etaPolyC, coeff_map, etaPoly_coeff_of_le h]
  simp

theorem iteratedDeriv_Ffun_zero (n : ℕ) :
    iteratedDeriv n Ffun 0 = (n.factorial : ℂ) * (a n : ℂ) := by
  have h1 := (iteratedDeriv_tendsto n).tendsto_at (Metric.mem_ball_self one_pos)
  have h2 : Tendsto (fun m => iteratedDeriv n (fun x => (etaPolyC m).eval x) 0) atTop
      (𝓝 ((n.factorial : ℂ) * (a n : ℂ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (iteratedDeriv_etaPolyC_zero hm).symm
  exact tendsto_nhds_unique h1 h2

/-- The `q`-expansion coefficients of `η(4z)² η(8z)²` are the `a n` of `Challenge.lean`. -/
theorem qExpansion_fFun_coeff (n : ℕ) : (qExpansion 1 fFun).coeff n = (a n : ℂ) := by
  have he : cuspFunction 1 fFun =ᶠ[𝓝 0] Ffun :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) cuspFunction_fFun_eqOn
  rw [qExpansion_coeff, he.iteratedDeriv_eq n, iteratedDeriv_Ffun_zero, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]

end Modularity32
