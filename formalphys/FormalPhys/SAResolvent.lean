import FormalPhys.SelfAdjointCriterion

/-!
# Resolvents of unbounded self-adjoint operators

For a symmetric operator `T` with `T* ⊆ T` (self-adjoint), and every real `l ≠ 0`:

* `T` is closed (`closed`);
* `‖(T + il)x‖² = ‖Tx‖² + l²‖x‖²` (`norm_A_sq`), so `T + il` is injective;
* `T + il` is onto (`surjective`): its range is closed and has trivial orthogonal complement;
* the resolvent `R l = (T + il)⁻¹` is a bounded operator with `‖R l‖ ≤ 1/|l|` (`norm_R`),
  adjoint `R l* = R (−l)` (`R_adjoint`), the resolvent identity (`resolvent_identity`), and
  resolvents commute (`R_comm`).

These are the inputs of the Yosida construction of `e^{−itT}`.
-/

open Complex Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalPhys.SAResolvent

open FormalPhys.UnboundedCayley FormalPhys.DeficiencyRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- A self-adjoint unbounded operator: symmetric, and `T* ⊆ T`. -/
structure SA (T : H →ₗ.[ℂ] H) : Prop where
  symm : Symmetric T
  adj : ∀ y w : H, (∀ z : T.domain, ⟪T z, y⟫ = ⟪(z : H), w⟫) →
    ∃ x : T.domain, (x : H) = y ∧ T x = w

variable {T : H →ₗ.[ℂ] H}

theorem A_sub (l : ℝ) (x y : T.domain) : A T l (x - y) = A T l x - A T l y := by
  simp only [A, LinearPMap.map_sub, Submodule.coe_sub, smul_sub]; abel

theorem A_add (l : ℝ) (x y : T.domain) : A T l (x + y) = A T l x + A T l y := by
  simp only [A, LinearPMap.map_add, Submodule.coe_add, smul_add]; abel

theorem A_smul (l : ℝ) (c : ℂ) (x : T.domain) : A T l (c • x) = c • A T l x := by
  simp only [A, LinearPMap.map_smul, Submodule.coe_smul, smul_add, smul_comm c]

variable (hS : SA T)
include hS

theorem norm_A_sq (x : T.domain) (l : ℝ) :
    ‖A T l x‖ ^ 2 = ‖T x‖ ^ 2 + l ^ 2 * ‖(x : H)‖ ^ 2 := by
  rw [A, @norm_add_sq ℂ, norm_smul]
  have hre : RCLike.re ⟪T x, ((l : ℂ) * I) • (x : H)⟫ = 0 := by
    rw [inner_smul_right, RCLike.re_to_complex]
    have h0 := inner_self_real hS.symm x
    simp [Complex.mul_re, h0]
  have hn : ‖(l : ℂ) * I‖ = |l| := by
    rw [norm_mul, Complex.norm_eq_abs, Complex.norm_eq_abs, abs_I, abs_ofReal, mul_one]
  rw [hre, hn, mul_pow, _root_.sq_abs]; ring

theorem lower (x : T.domain) (l : ℝ) : |l| * ‖(x : H)‖ ≤ ‖A T l x‖ := by
  have h := norm_A_sq hS x l
  have : (|l| * ‖(x : H)‖) ^ 2 ≤ ‖A T l x‖ ^ 2 := by
    rw [h, mul_pow, _root_.sq_abs]; nlinarith [sq_nonneg ‖T x‖]
  exact le_of_pow_le_pow_left two_ne_zero (norm_nonneg _) this

theorem injective {l : ℝ} (hl : l ≠ 0) {x y : T.domain} (h : A T l x = A T l y) : x = y := by
  have := lower hS (x - y) l
  rw [A_sub, h, sub_self, norm_zero] at this
  have hpos : 0 < |l| := abs_pos.mpr hl
  have h0 : ‖((x - y : T.domain) : H)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg ((x - y : T.domain) : H)]) (norm_nonneg _)
  rw [norm_eq_zero] at h0
  exact sub_eq_zero.mp (Subtype.ext h0)

/-- **A self-adjoint operator is closed.** -/
theorem closed : T.IsClosed := by
  rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]
  intro p q hp hq
  choose x hx using fun n => (LinearPMap.mem_graph_iff _).mp (hp n)
  have h1 : Tendsto (fun n => ((x n : T.domain) : H)) atTop (𝓝 q.1) :=
    ((continuous_fst.tendsto q).comp hq).congr fun n => by simp [(hx n).1]
  have h2 : Tendsto (fun n => T (x n)) atTop (𝓝 q.2) :=
    ((continuous_snd.tendsto q).comp hq).congr fun n => by simp [(hx n).2]
  obtain ⟨z, hz1, hz2⟩ := hS.adj q.1 q.2 fun z => by
    have ha : Tendsto (fun n => ⟪T z, ((x n : T.domain) : H)⟫) atTop (𝓝 ⟪T z, q.1⟫) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp h1
    have hb : Tendsto (fun n => ⟪(z : H), T (x n)⟫) atTop (𝓝 ⟪(z : H), q.2⟫) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp h2
    exact tendsto_nhds_unique ha (hb.congr fun n => (hS.symm z (x n)).symm)
  exact (LinearPMap.mem_graph_iff _).mpr ⟨z, hz1, hz2⟩

theorem range_closed' {l : ℝ} (hl : l ≠ 0) : IsClosed (Set.range (A T l)) := by
  have hpos : 0 < |l| := abs_pos.mpr hl
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose x hx using hu
  have hcu : CauchySeq u := hlim.cauchySeq
  have hcx : CauchySeq (fun n => (x n : H)) := by
    rw [Metric.cauchySeq_iff] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu (|l| * ε) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := lower hS (x m - x n) l
    rw [A_sub, hx, hx] at h1
    have h2 := hN m hm n hn
    rw [dist_eq_norm] at h2
    simp only [Submodule.coe_sub] at h1
    by_contra hc
    push_neg at hc
    nlinarith
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcx
  have hTx : Tendsto (fun n => T (x n)) atTop (𝓝 (y - ((l : ℂ) * I) • x₀)) := by
    have : ∀ n, T (x n) = u n - ((l : ℂ) * I) • (x n : H) := fun n => by
      rw [← hx n, A, add_sub_cancel_right]
    simp_rw [this]
    exact hlim.sub (hx₀.const_smul _)
  have hgraph : (x₀, y - ((l : ℂ) * I) • x₀) ∈ (T.graph : Set (H × H)) :=
    (closed hS).mem_of_tendsto (hx₀.prod_mk_nhds hTx)
      (Eventually.of_forall fun n => T.mem_graph (x n))
  obtain ⟨z, hz1, hz2⟩ := (T.mem_graph_iff).1 hgraph
  refine ⟨z, ?_⟩
  simp only at hz1 hz2
  rw [A, hz2, hz1, sub_add_cancel]

/-- `T + il` as a linear map on the domain. -/
def Alin (l : ℝ) : T.domain →ₗ[ℂ] H := T.toFun + ((l : ℂ) * I) • T.domain.subtype

/-- **`T + il` is onto** for every real `l ≠ 0`. -/
theorem surjective {l : ℝ} (hl : l ≠ 0) : Function.Surjective (A T l) := by
  set K := LinearMap.range (Alin (T := T) l)
  have hKs : (K : Set H) = Set.range (A T l) := by
    ext y; simp only [K, LinearMap.range_coe]; exact Iff.rfl
  have hK : IsClosed (K : Set H) := by rw [hKs]; exact range_closed' hS hl
  haveI : CompleteSpace K := hK.completeSpace_coe
  have hbot : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy' : ∀ z : T.domain, ⟪A T l z, y⟫ = 0 := fun z =>
      (Submodule.mem_orthogonal K y).mp hy _ ⟨z, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := hS.adj y (((l : ℂ) * I) • y) fun z => by
      have := hy' z
      simp only [A, inner_add_left, inner_smul_left, map_mul, conj_ofReal, conj_I] at this
      rw [inner_smul_right]
      linear_combination this
    have hr := inner_self_real hS.symm x
    rw [hx2, hx1, inner_smul_left] at hr
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, neg_mul, neg_im, mul_im, ofReal_re,
      I_re, mul_zero, ofReal_im, I_im, mul_one, zero_mul, add_zero, zero_add] at hr
    have h3 : (⟪y, y⟫).im = 0 := inner_self_im (𝕜 := ℂ) y
    have h4 : (⟪y, y⟫).re = ‖y‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [h3, h4] at hr
    have hr' : l * ‖y‖ ^ 2 = 0 := by
      simp only [mul_zero, zero_add, neg_eq_zero] at hr; exact hr
    have h2 : ‖y‖ ^ 2 = 0 := (mul_eq_zero.mp hr').resolve_left hl
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have htop := Submodule.orthogonal_eq_bot_iff.mp hbot
  intro ψ
  have : ψ ∈ K := by rw [htop]; trivial
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

/-! ### The resolvent -/

/-- The preimage of `ψ` under `T + il` (zero when `l = 0`). -/
def pre (l : ℝ) (ψ : H) : T.domain :=
  if hl : l ≠ 0 then (surjective hS hl ψ).choose else 0

theorem A_pre {l : ℝ} (hl : l ≠ 0) (ψ : H) : A T l (pre hS l ψ) = ψ := by
  rw [pre, dif_pos hl]; exact (surjective hS hl ψ).choose_spec

theorem pre_A {l : ℝ} (hl : l ≠ 0) (x : T.domain) : pre hS l (A T l x) = x :=
  injective hS hl (A_pre hS hl _)

theorem pre_add (l : ℝ) (ψ φ : H) : pre hS l (ψ + φ) = pre hS l ψ + pre hS l φ := by
  by_cases hl : l ≠ 0
  · exact injective hS hl (by rw [A_add, A_pre hS hl, A_pre hS hl, A_pre hS hl])
  · simp [pre, hl]

theorem pre_smul (l : ℝ) (c : ℂ) (ψ : H) : pre hS l (c • ψ) = c • pre hS l ψ := by
  by_cases hl : l ≠ 0
  · exact injective hS hl (by rw [A_smul, A_pre hS hl, A_pre hS hl])
  · simp [pre, hl]

theorem norm_pre (l : ℝ) (ψ : H) : ‖(pre hS l ψ : H)‖ ≤ |l|⁻¹ * ‖ψ‖ := by
  by_cases hl : l ≠ 0
  · have hpos : 0 < |l| := abs_pos.mpr hl
    have := lower hS (pre hS l ψ) l
    rw [A_pre hS hl] at this
    rw [le_inv_mul_iff₀ hpos]; exact this
  · simp only [pre, hl, ne_eq, not_true_eq_false, not_false_eq_true, dif_neg,
      ZeroMemClass.coe_zero, norm_zero]
    positivity

/-- The resolvent `R l = (T + il)⁻¹`. -/
def R (l : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ψ => (pre hS l ψ : H)
      map_add' := fun ψ φ => by
        show (pre hS l (ψ + φ) : H) = pre hS l ψ + pre hS l φ
        rw [pre_add]; rfl
      map_smul' := fun c ψ => by
        show (pre hS l (c • ψ) : H) = c • (pre hS l ψ : H)
        rw [pre_smul]; rfl }
    (|l|⁻¹) (norm_pre hS l)

theorem R_apply (l : ℝ) (ψ : H) : R hS l ψ = (pre hS l ψ : H) := rfl

theorem R_mem (l : ℝ) (ψ : H) : R hS l ψ ∈ T.domain := (pre hS l ψ).2

theorem norm_R (l : ℝ) (ψ : H) : ‖R hS l ψ‖ ≤ |l|⁻¹ * ‖ψ‖ := norm_pre hS l ψ

/-- `(T + il) R l ψ = ψ`. -/
theorem T_R {l : ℝ} (hl : l ≠ 0) (ψ : H) :
    T (pre hS l ψ) + ((l : ℂ) * I) • R hS l ψ = ψ := A_pre hS hl ψ

/-- `R l (T + il) x = x`. -/
theorem R_A {l : ℝ} (hl : l ≠ 0) (x : T.domain) :
    R hS l (T x + ((l : ℂ) * I) • (x : H)) = x := by
  rw [R_apply]; exact congrArg Subtype.val (pre_A hS hl x)

/-- `R l (T x) = x − il R l x` on the domain. -/
theorem R_T {l : ℝ} (hl : l ≠ 0) (x : T.domain) :
    R hS l (T x) = x - ((l : ℂ) * I) • R hS l x := by
  have := R_A hS hl x
  rw [map_add, map_smul] at this
  rw [eq_sub_iff_add_eq]; exact this

/-- **Adjoint of the resolvent**: `⟪R l φ, ψ⟫ = ⟪φ, R (−l) ψ⟫`. -/
theorem R_adjoint {l : ℝ} (hl : l ≠ 0) (φ ψ : H) : ⟪R hS l φ, ψ⟫ = ⟪φ, R hS (-l) ψ⟫ := by
  have hl' : -l ≠ 0 := neg_ne_zero.mpr hl
  have ha : T (pre hS l φ) + ((l : ℂ) * I) • ((pre hS l φ : T.domain) : H) = φ := A_pre hS hl φ
  have hb : T (pre hS (-l) ψ) + ((-l : ℝ) * I : ℂ) • ((pre hS (-l) ψ : T.domain) : H) = ψ :=
    A_pre hS hl' ψ
  rw [R_apply, R_apply]
  generalize pre hS l φ = a at ha ⊢
  generalize pre hS (-l) ψ = b at hb ⊢
  subst ha hb
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_mul,
    conj_ofReal, conj_I, hS.symm a b, ofReal_neg]
  ring

/-- **Resolvent identity**: `R l − R m = i(m − l) R l R m`. -/
theorem resolvent_identity {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) (ψ : H) :
    R hS l ψ - R hS m ψ = (((m - l : ℝ) : ℂ) * I) • R hS l (R hS m ψ) := by
  set y := pre hS m ψ
  have hy : T y + ((m : ℂ) * I) • (y : H) = ψ := A_pre hS hm ψ
  have h1 : R hS l ψ = R hS l (T y + ((l : ℂ) * I) • (y : H)) +
      R hS l ((((m - l : ℝ) : ℂ) * I) • (y : H)) := by
    rw [← map_add, ← hy]; congr 1; push_cast; rw [add_assoc, ← add_smul]; congr 2; ring
  rw [h1, R_A hS hl, map_smul]
  simp [R_apply, y]

/-- **Resolvents commute.** -/
theorem R_comm {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) (ψ : H) :
    R hS l (R hS m ψ) = R hS m (R hS l ψ) := by
  by_cases h : l = m
  · rw [h]
  have h1 := resolvent_identity hS hl hm ψ
  have h2 := resolvent_identity hS hm hl ψ
  have hne : (((m - l : ℝ) : ℂ) * I) ≠ 0 := by
    refine mul_ne_zero ?_ I_ne_zero
    exact_mod_cast sub_ne_zero.mpr (Ne.symm h)
  have : (((m - l : ℝ) : ℂ) * I) • R hS l (R hS m ψ) =
      (((m - l : ℝ) : ℂ) * I) • R hS m (R hS l ψ) := by
    rw [← h1]
    have e : (((m - l : ℝ) : ℂ) * I) = -(((l - m : ℝ) : ℂ) * I) := by push_cast; ring
    rw [e, neg_smul, ← h2]; abel
  exact smul_right_injective H hne this

end FormalPhys.SAResolvent
