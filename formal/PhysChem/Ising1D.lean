import Mathlib

/-!
# The one-dimensional Ising model on a ring, solved exactly

`K = βJ`, `H = βh`.
-/

namespace PhysChem.Ising

open Finset Real Matrix

/-- Spin value of a state: `0 ↦ +1`, `1 ↦ -1`. -/
def spin (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- Partition function of the ring with `n + 1` sites (`i + 1` wraps around). -/
noncomputable def Z (K H : ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Fin (n + 1) → Fin 2,
    exp (∑ i, (K * spin (σ i) * spin (σ (i + 1)) + H * spin (σ i)))

/-- Transfer matrix. -/
noncomputable def T (K H : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => exp (K * spin a * spin b + H * (spin a + spin b) / 2)

theorem sum_paths {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ∀ (n : ℕ) (a b : ι), ∑ τ : Fin n → ι, ∏ i : Fin (n + 1),
      M ((Fin.cons a τ : Fin (n + 1) → ι) i) ((Fin.snoc τ b : Fin (n + 1) → ι) i) =
        (M ^ (n + 1)) a b := by
  intro n
  induction n with
  | zero => intro a b; simp [Fin.snoc]
  | succ n ih =>
    intro a b
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [← ih s b, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero, Fin.cons_succ]

theorem sum_cycles {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (n : ℕ) :
    ∑ σ : Fin (n + 1) → ι, ∏ i, M (σ i) (σ (i + 1)) = (M ^ (n + 1)).trace := by
  rw [Matrix.trace, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, ← sum_paths]
  refine sum_congr rfl fun τ _ => prod_congr rfl fun i _ => ?_
  congr 1
  simp only [Fin.consEquiv_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

theorem Z_eq_trace (K H : ℝ) (n : ℕ) : Z K H n = (T K H ^ (n + 1)).trace := by
  rw [← sum_cycles]
  refine sum_congr rfl fun σ _ => ?_
  simp only [T, Matrix.of_apply]
  rw [← exp_sum]
  congr 1
  have h : ∑ i, spin (σ (i + 1)) = ∑ i, spin (σ i) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (n + 1))) _ _ fun i => rfl
  simp only [sum_add_distrib, mul_add, add_div, ← mul_sum, ← sum_div, h]
  ring

/-- `√(e^{2K} sinh² H + e^{-2K})`. -/
noncomputable def disc (K H : ℝ) : ℝ := √(exp (2 * K) * sinh H ^ 2 + exp (-2 * K))

noncomputable def lamPlus (K H : ℝ) : ℝ := exp K * cosh H + disc K H
noncomputable def lamMinus (K H : ℝ) : ℝ := exp K * cosh H - disc K H

theorem disc_pos (K H : ℝ) : 0 < disc K H := sqrt_pos.mpr (by positivity)

theorem T_sq (K H : ℝ) :
    T K H ^ 2 = (lamPlus K H + lamMinus K H) • T K H - (lamPlus K H * lamMinus K H) • 1 := by
  have hd : disc K H ^ 2 = exp (2 * K) * sinh H ^ 2 + exp (-2 * K) := sq_sqrt (by positivity)
  have hp : lamPlus K H * lamMinus K H = exp K ^ 2 - exp (-K) ^ 2 := by
    have : lamPlus K H * lamMinus K H = exp K ^ 2 * cosh H ^ 2 - disc K H ^ 2 := by
      unfold lamPlus lamMinus; ring
    rw [this, hd, cosh_sq, ← exp_natCast_mul, ← exp_natCast_mul]; push_cast; ring_nf
  have hs : lamPlus K H + lamMinus K H = exp K * (exp H + exp (-H)) := by
    unfold lamPlus lamMinus; rw [cosh_eq]; ring
  have t00 : T K H 0 0 = exp K * exp H := by
    simp only [T, spin, Matrix.of_apply, ← exp_add]; norm_num
  have t01 : T K H 0 1 = exp (-K) := by simp [T, spin]
  have t10 : T K H 1 0 = exp (-K) := by simp [T, spin]
  have t11 : T K H 1 1 = exp K * exp (-H) := by
    simp only [T, spin, Matrix.of_apply, ← exp_add]; norm_num; ring
  have hH : exp H * exp (-H) = 1 := by rw [← exp_add]; simp
  rw [hp, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, t00, t01, t10, t11] <;>
    first | ring1 | linear_combination (-(exp K ^ 2)) * hH | linear_combination (exp K ^ 2) * hH

/-- **Exact solution**: `Z = λ₊^N + λ₋^N` for a ring of `N = n + 1` sites. -/
theorem Z_eq (K H : ℝ) (n : ℕ) :
    Z K H n = lamPlus K H ^ (n + 1) + lamMinus K H ^ (n + 1) := by
  rw [Z_eq_trace]
  have key : ∀ m, (T K H ^ m).trace = lamPlus K H ^ m + lamMinus K H ^ m ∧
      (T K H ^ (m + 1)).trace = lamPlus K H ^ (m + 1) + lamMinus K H ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [Matrix.trace_fin_two]; norm_num, ?_⟩
      have h1 : K * 1 * 1 + H * (1 + 1) / 2 = K + H := by ring
      have h2 : K * -1 * -1 + H * (-1 + -1) / 2 = K + -H := by ring
      simp only [Matrix.trace_fin_two, T, spin, lamPlus, lamMinus, cosh_eq, Matrix.of_apply,
        zero_add, pow_one, ite_true, one_ne_zero, ite_false, h1, h2, exp_add]
      ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have : T K H ^ (m + 1 + 1) = (lamPlus K H + lamMinus K H) • T K H ^ (m + 1)
          - (lamPlus K H * lamMinus K H) • T K H ^ m := by
        rw [show m + 1 + 1 = m + 2 by ring, pow_add, T_sq, mul_sub, mul_smul_comm, mul_smul_comm,
          mul_one, ← pow_succ]
      rw [this, trace_sub, trace_smul, trace_smul, ih.1, ih.2, smul_eq_mul, smul_eq_mul]
      ring
  exact (key n).2

theorem abs_lamMinus_lt (K H : ℝ) : |lamMinus K H| < lamPlus K H := by
  have h1 := disc_pos K H
  have h2 : 0 < exp K * cosh H := mul_pos (exp_pos K) (cosh_pos H)
  unfold lamMinus lamPlus
  rw [abs_lt]; constructor <;> linarith

/-- **Thermodynamic limit**: `(1/N) log Z_N → log λ₊`. -/
theorem tendsto_log_Z (K H : ℝ) :
    Filter.Tendsto (fun n : ℕ => log (Z K H n) / ((n : ℝ) + 1)) Filter.atTop
      (nhds (log (lamPlus K H))) := by
  have hlt := abs_lamMinus_lt K H
  have hp : 0 < lamPlus K H := lt_of_le_of_lt (abs_nonneg _) hlt
  set ρ := lamMinus K H / lamPlus K H
  have hρ : |ρ| < 1 := by rw [abs_div, abs_of_pos hp, div_lt_one hp]; exact hlt
  have hpow : Filter.Tendsto (fun n : ℕ => ρ ^ (n + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ)
  have hlog : Filter.Tendsto (fun n : ℕ => log (1 + ρ ^ (n + 1))) Filter.atTop (nhds 0) := by
    have := (hpow.const_add 1).log (by norm_num)
    simpa using this
  have hN : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := (hlog.div_atTop hN).const_add (log (lamPlus K H))
  rw [add_zero] at this
  refine this.congr fun n => ?_
  have h1 : |ρ ^ (n + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hρ (by omega)
  have h2 : 0 < 1 + ρ ^ (n + 1) := by linarith [(abs_lt.mp h1).1]
  have h3 : Z K H n = lamPlus K H ^ (n + 1) * (1 + ρ ^ (n + 1)) := by
    rw [Z_eq, mul_add, mul_one, ← mul_pow, mul_div_cancel₀ _ hp.ne']
  have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h3, log_mul (pow_pos hp _).ne' h2.ne', log_pow]
  push_cast
  field_simp

/-- **No phase transition in one dimension**: the limiting free energy is smooth jointly in
`(K, H)` at every point. -/
theorem contDiff_log_lamPlus :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => log (lamPlus p.1 p.2)) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => disc p.1 p.2) := by
    unfold disc
    refine ContDiff.sqrt ?_ fun p => by positivity
    have := (Real.contDiff_sinh (n := (⊤ : ℕ∞))).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    simp only [Function.comp_def] at this
    fun_prop
  have hc := (Real.contDiff_cosh (n := (⊤ : ℕ∞))).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  simp only [Function.comp_def] at hc
  unfold lamPlus
  refine ContDiff.log (by fun_prop) fun p => ?_
  exact (lt_of_le_of_lt (abs_nonneg _) (abs_lamMinus_lt p.1 p.2)).ne'

end PhysChem.Ising
