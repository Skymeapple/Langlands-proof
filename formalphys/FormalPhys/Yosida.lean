import FormalPhys.SAResolvent

/-!
# Yosida approximation of an unbounded self-adjoint operator

For a self-adjoint `T` and `l > 0`, with resolvents `R(±l) = (T ± il)⁻¹`, put

* `K l = (l / 2i) (R(−l) − R(l))`, i.e. `l²(T² + l²)⁻¹`, and
* `Tₗ = (l²/2) (R(l) + R(−l))`, i.e. `l² T (T² + l²)⁻¹`.

Then `‖K l‖ ≤ 1` (`norm_K`), `K l ψ → ψ` for every `ψ` when the domain is dense
(`K_tendsto`), each `Tₗ` is a bounded self-adjoint operator (`Tl_selfAdjoint`), the `Tₗ`
commute with each other (`Tl_commute`), and on the domain `Tₗ x = K l (T x) → T x`
(`Tl_dom`, `Tl_tendsto`).  These bounded approximants generate unitary groups
`e^{−itTₗ}` whose strong limit is `e^{−itT}` (`StoneExistence`).
-/

open Complex Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalPhys.Yosida

open FormalPhys.SAResolvent FormalPhys.UnboundedCayley

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem coeff_eq (l : ℝ) : (l : ℂ) / (2 * I) = -((l : ℂ) * I / 2) := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  ring_nf; rw [I_sq]; ring

theorem norm_coeff {l : ℝ} (hl : 0 < l) : ‖(l : ℂ) / (2 * I)‖ = l / 2 := by
  rw [coeff_eq, norm_neg, norm_div, norm_mul, Complex.norm_eq_abs, Complex.norm_eq_abs,
    Complex.norm_eq_abs, abs_I, abs_ofReal, abs_of_pos hl, mul_one, Complex.abs_two]

variable {T : H →ₗ.[ℂ] H} (hS : SA T)

include hS

/-- `K l = l²(T² + l²)⁻¹`. -/
def K (l : ℝ) : H →L[ℂ] H := ((l : ℂ) / (2 * I)) • (R hS (-l) - R hS l)

/-- The Yosida approximant `Tₗ = l² T (T² + l²)⁻¹`. -/
def Tl (l : ℝ) : H →L[ℂ] H := ((l ^ 2 / 2 : ℝ) : ℂ) • (R hS l + R hS (-l))

theorem norm_avg {l : ℝ} (hl : 0 < l) (z : H) :
    ‖R hS l z + R hS (-l) z‖ ≤ 2 * l⁻¹ * ‖z‖ := by
  have h1 := norm_R hS l z
  have h2 := norm_R hS (-l) z
  rw [abs_neg, abs_of_pos hl] at h2; rw [abs_of_pos hl] at h1
  calc _ ≤ ‖R hS l z‖ + ‖R hS (-l) z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- **`‖K l‖ ≤ 1`.** -/
theorem norm_K {l : ℝ} (hl : 0 < l) (ψ : H) : ‖K hS l ψ‖ ≤ ‖ψ‖ := by
  simp only [K, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, norm_smul,
    norm_coeff hl]
  have h1 := norm_R hS l ψ
  have h2 := norm_R hS (-l) ψ
  rw [abs_neg, abs_of_pos hl] at h2; rw [abs_of_pos hl] at h1
  calc l / 2 * ‖R hS (-l) ψ - R hS l ψ‖ ≤ l / 2 * (‖R hS (-l) ψ‖ + ‖R hS l ψ‖) := by
        gcongr; exact norm_sub_le _ _
    _ ≤ l / 2 * (l⁻¹ * ‖ψ‖ + l⁻¹ * ‖ψ‖) := by gcongr
    _ = ‖ψ‖ := by field_simp; ring

/-- On the domain, `K l y = y − ½(R(l) + R(−l)) T y`. -/
theorem K_dom {l : ℝ} (hl : 0 < l) (y : T.domain) :
    K hS l y = (y : H) - (1 / 2 : ℂ) • (R hS l (T y) + R hS (-l) (T y)) := by
  rw [R_T hS hl.ne' y, R_T hS (neg_ne_zero.mpr hl.ne') y]
  simp only [K, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, coeff_eq]
  push_cast
  module

theorem norm_K_sub {l : ℝ} (hl : 0 < l) (y : T.domain) :
    ‖K hS l y - y‖ ≤ l⁻¹ * ‖T y‖ := by
  rw [K_dom hS hl, sub_sub_cancel_left, norm_neg, norm_smul]
  have := norm_avg hS hl (T y)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h2]; nlinarith [norm_nonneg (R hS l (T y) + R hS (-l) (T y))]

/-- On the domain, `Tₗ x = K l (T x)`. -/
theorem Tl_dom {l : ℝ} (hl : 0 < l) (x : T.domain) : Tl hS l x = K hS l (T x) := by
  have e : (l : ℂ) / (2 * I) * ((l : ℂ) * I) = ((l ^ 2 / 2 : ℝ) : ℂ) := by
    rw [coeff_eq]; push_cast; ring_nf; rw [I_sq]; ring
  simp only [K, Tl, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply]
  rw [R_T hS hl.ne' x, R_T hS (neg_ne_zero.mpr hl.ne') x, ← e]
  push_cast
  module

/-- `Tₗ` is symmetric. -/
theorem Tl_symm {l : ℝ} (hl : 0 < l) (φ ψ : H) : ⟪Tl hS l φ, ψ⟫ = ⟪φ, Tl hS l ψ⟫ := by
  simp only [Tl, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_ofReal]
  rw [R_adjoint hS hl.ne', R_adjoint hS (neg_ne_zero.mpr hl.ne'), neg_neg]
  ring

/-- **`Tₗ` is a bounded self-adjoint operator.** -/
theorem Tl_selfAdjoint {l : ℝ} (hl : 0 < l) : IsSelfAdjoint (Tl hS l) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun φ ψ => Tl_symm hS hl φ ψ

theorem R_commute {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) : Commute (R hS l) (R hS m) :=
  ContinuousLinearMap.ext fun ψ => R_comm hS hl hm ψ

/-- **The Yosida approximants commute.** -/
theorem Tl_commute {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) : Commute (Tl hS l) (Tl hS m) := by
  have hl' : -l ≠ 0 := neg_ne_zero.mpr hl
  have hm' : -m ≠ 0 := neg_ne_zero.mpr hm
  have h : Commute (R hS l + R hS (-l)) (R hS m + R hS (-m)) :=
    Commute.add_left (Commute.add_right (R_commute hS hl hm) (R_commute hS hl hm'))
      (Commute.add_right (R_commute hS hl' hm) (R_commute hS hl' hm'))
  exact (h.smul_left _).smul_right _

variable (hd : Dense (T.domain : Set H))
include hd

/-- **`K l ψ → ψ`** as `l → ∞` (along `l = n + 1`). -/
theorem K_tendsto (ψ : H) :
    Tendsto (fun n : ℕ => K hS ((n : ℝ) + 1) ψ) atTop (𝓝 ψ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hψy⟩ := Metric.mem_closure_iff.mp (hd ψ) (ε / 3) (by positivity)
  set y' : T.domain := ⟨y, hy⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (‖T y'‖ / (ε / 3))
  refine ⟨N, fun n hn => ?_⟩
  have hl : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dist_eq_norm] at hψy ⊢
  have h1 : ‖K hS ((n : ℝ) + 1) (ψ - y)‖ ≤ ‖ψ - y‖ := norm_K hS hl _
  have h2 := norm_K_sub hS hl y'
  have h3 : ((n : ℝ) + 1)⁻¹ * ‖T y'‖ < ε / 3 := by
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [inv_mul_lt_iff hl]
    rw [div_lt_iff (by positivity)] at hN
    nlinarith
  have e : K hS ((n : ℝ) + 1) ψ - ψ =
      K hS ((n : ℝ) + 1) (ψ - y) + (K hS ((n : ℝ) + 1) y - y) - (ψ - y) := by
    rw [map_sub]; abel
  rw [e]
  calc _ ≤ ‖K hS ((n : ℝ) + 1) (ψ - y) + (K hS ((n : ℝ) + 1) y - y)‖ + ‖ψ - y‖ :=
        norm_sub_le _ _
    _ ≤ ‖K hS ((n : ℝ) + 1) (ψ - y)‖ + ‖K hS ((n : ℝ) + 1) y - y‖ + ‖ψ - y‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε := by
        have : ‖K hS ((n : ℝ) + 1) (y' : H) - y'‖ < ε / 3 := lt_of_le_of_lt h2 h3
        simp only [y'] at this
        linarith

/-- **On the domain `Tₗ x → T x`.** -/
theorem Tl_tendsto (x : T.domain) :
    Tendsto (fun n : ℕ => Tl hS ((n : ℝ) + 1) x) atTop (𝓝 (T x)) := by
  have := K_tendsto hS hd (T x)
  refine this.congr fun n => ?_
  rw [Tl_dom hS (by positivity)]

end FormalPhys.Yosida
