import FormalPhys.Yosida
import FormalPhys.Stone
import FormalPhys.StoneUnique

/-!
# Stone's theorem: every self-adjoint operator generates a unitary group

Let `T` be a densely defined self-adjoint operator (`SA T`).  The Yosida approximants
`Tₙ = Tl (n+1)` are bounded, self-adjoint and commuting, so `Vₙ(t) = e^{−itTₙ}` are unitary
groups with `‖Vₙ(t)x − Vₘ(t)x‖ ≤ |t| ‖Tₙx − Tₘx‖` (`V_sub`).  On the domain `Tₙx → Tx`,
so `Vₙ(t)x` converges, uniformly for `t` in compact sets, for every `x` (by density and
unitarity).  The limit `U(t)` is a strongly continuous unitary group (`group`) whose
generator is exactly `T` (`gen_extends`, `gen_le`).

`stone_existence` and `stone_uniqueness` together with `StoneGenerator` give **Stone's
theorem**: `U ↦ (generator of U)` is a bijection from strongly continuous one-parameter
unitary groups onto densely defined self-adjoint operators.
-/

open Complex Filter Topology NormedSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalPhys.StoneExistence

open FormalPhys.SAResolvent FormalPhys.Yosida FormalPhys.StoneGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Bounded exponentials -/

theorem unitary_inner {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) (x y : H) :
    ⟪u x, u y⟫ = ⟪x, y⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.mul_apply, unitary.star_mul_self_of_mem hu,
    ContinuousLinearMap.one_apply]

theorem unitary_norm {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖u x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_inner ℂ, @norm_eq_sqrt_inner ℂ, unitary_inner hu]

theorem U_apply_deriv (D : H →L[ℂ] H) (x : H) (t : ℝ) :
    HasDerivAt (fun s => Stone.U D s x) (Stone.U D t ((-I) • D x)) t := by
  have h := Stone.schrodinger D t
  have := ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  convert this using 1
  rw [(Stone.H_comm_U D t).eq]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_smul]

theorem U_cont (D : H →L[ℂ] H) (x : H) : Continuous fun s => Stone.U D s x :=
  continuous_iff_continuousAt.mpr fun t => (U_apply_deriv D x t).continuousAt

/-- `‖e^{−itD}x − x‖ ≤ |t| ‖Dx‖` for bounded self-adjoint `D`. -/
theorem U_sub_le (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (t : ℝ) (x : H) :
    ‖Stone.U D t x - x‖ ≤ |t| * ‖D x‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Stone.U D s x) (f' := fun s => Stone.U D s ((-I) • D x)) (C := ‖D x‖)
    (s := Set.univ) (fun s _ => (U_apply_deriv D x s).hasDerivWithinAt)
    (fun s _ => by rw [unitary_norm (Stone.unitary_evolution D hD s), norm_smul]; simp)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simpa [Stone.U_zero, Real.norm_eq_abs, mul_comm] using h

/-- For commuting `A`, `B`: `e^{−itA} = e^{−itB} e^{−it(A−B)}`. -/
theorem U_factor {A B : H →L[ℂ] H} (h : Commute A B) (t : ℝ) :
    Stone.U A t = Stone.U B t * Stone.U (A - B) t := by
  simp only [Stone.U]
  rw [← exp_add_of_commute]
  · congr 1; rw [← smul_add, ← smul_add, add_sub_cancel]
  · exact ((((h.symm.sub_right (Commute.refl B)).smul_left (-I)).smul_left (t : ℂ)).smul_right
      (-I)).smul_right (t : ℂ)

/-! ### The approximating groups -/

variable {T : H →ₗ.[ℂ] H} (hS : SA T)

include hS

theorem lpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

/-- `Vₙ(t) = e^{−itTₙ}`. -/
def V (n : ℕ) (t : ℝ) : H →L[ℂ] H := Stone.U (Tl hS ((n : ℝ) + 1)) t

theorem V_unitary (n : ℕ) (t : ℝ) : V hS n t ∈ unitary (H →L[ℂ] H) :=
  Stone.unitary_evolution _ (Tl_selfAdjoint hS (lpos hS n)) t

theorem V_norm (n : ℕ) (t : ℝ) (x : H) : ‖V hS n t x‖ = ‖x‖ :=
  unitary_norm (V_unitary hS n t) x

theorem V_add (n : ℕ) (s t : ℝ) (x : H) : V hS n (s + t) x = V hS n s (V hS n t x) := by
  simp only [V, Stone.U_add, ContinuousLinearMap.mul_apply]

theorem V_zero (n : ℕ) (x : H) : V hS n 0 x = x := by
  simp [V, Stone.U_zero]

theorem V_sub (n m : ℕ) (t : ℝ) (x : H) :
    ‖V hS n t x - V hS m t x‖ ≤
      |t| * ‖Tl hS ((n : ℝ) + 1) x - Tl hS ((m : ℝ) + 1) x‖ := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hc : Commute (Tl hS ((n : ℝ) + 1)) (Tl hS ((m : ℝ) + 1)) := Tl_commute hS hn hm
  have hsa : IsSelfAdjoint (Tl hS ((n : ℝ) + 1) - Tl hS ((m : ℝ) + 1)) :=
    (Tl_selfAdjoint hS (by positivity)).sub (Tl_selfAdjoint hS (by positivity))
  have e : V hS n t x - V hS m t x =
      V hS m t (Stone.U (Tl hS ((n : ℝ) + 1) - Tl hS ((m : ℝ) + 1)) t x - x) := by
    rw [map_sub]
    congr 1
    show Stone.U (Tl hS ((n : ℝ) + 1)) t x =
      Stone.U (Tl hS ((m : ℝ) + 1)) t (Stone.U (Tl hS ((n : ℝ) + 1) - Tl hS ((m : ℝ) + 1)) t x)
    rw [U_factor hc t]; rfl
  rw [e, V_norm]
  exact U_sub_le _ hsa t x

variable (hd : Dense (T.domain : Set H))

include hd

/-- **Uniform Cauchy property** on compact time intervals, for every vector. -/
theorem uniform_cauchy (x : H) (L : ℝ) :
    UniformCauchySeqOn (fun n t => V hS n t x) atTop (Set.Icc (-L) L) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) (ε / 3) (by positivity)
  rw [dist_eq_norm] at hxy
  have hcs := (Tl_tendsto hS hd ⟨y, hy⟩).cauchySeq
  rw [Metric.cauchySeq_iff] at hcs
  obtain ⟨N, hN⟩ := hcs (ε / 3 / (|L| + 1)) (by positivity)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  have htL : |t| ≤ |L| := abs_le.mpr ⟨by linarith [le_abs_self L, ht.1], by linarith [le_abs_self L, ht.2]⟩
  have h1 := V_sub hS m n t y
  have h2 := hN m hm n hn
  rw [dist_eq_norm] at h2 ⊢
  have e : V hS m t x - V hS n t x =
      V hS m t (x - y) + (V hS m t y - V hS n t y) - V hS n t (x - y) := by
    simp only [map_sub]; abel
  rw [e]
  have h3 : |t| * ‖Tl hS ((m : ℝ) + 1) y - Tl hS ((n : ℝ) + 1) y‖ < ε / 3 := by
    calc _ ≤ (|L| + 1) * ‖Tl hS ((m : ℝ) + 1) y - Tl hS ((n : ℝ) + 1) y‖ := by
          gcongr; linarith
      _ < (|L| + 1) * (ε / 3 / (|L| + 1)) := by
          gcongr
          try simpa using h2
      _ = ε / 3 := by field_simp; ring
  calc _ ≤ ‖V hS m t (x - y) + (V hS m t y - V hS n t y)‖ + ‖V hS n t (x - y)‖ :=
        norm_sub_le _ _
    _ ≤ ‖V hS m t (x - y)‖ + ‖V hS m t y - V hS n t y‖ + ‖V hS n t (x - y)‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε := by rw [V_norm, V_norm]; linarith

theorem cauchy (t : ℝ) (x : H) : CauchySeq (fun n => V hS n t x) := by
  have := (uniform_cauchy hS hd x |t|).cauchySeq (x := t)
    ⟨by linarith [neg_abs_le t], le_abs_self t⟩
  exact this

/-- The limit `U(t)x = lim Vₙ(t)x`. -/
def Ulim (t : ℝ) (x : H) : H := limUnder atTop fun n => V hS n t x

theorem tendsto_Ulim (t : ℝ) (x : H) :
    Tendsto (fun n => V hS n t x) atTop (𝓝 (Ulim hS t x)) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchy hS hd t x)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem Ulim_norm (t : ℝ) (x : H) : ‖Ulim hS t x‖ = ‖x‖ := by
  have h := (tendsto_Ulim hS hd t x).norm
  simp only [V_norm] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

/-- `U(t)` as a bounded operator. -/
def Uop (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := Ulim hS t
      map_add' := fun x y => tendsto_nhds_unique (tendsto_Ulim hS hd t (x + y))
        (((tendsto_Ulim hS hd t x).add (tendsto_Ulim hS hd t y)).congr fun n => by
          simp only [map_add])
      map_smul' := fun c x => tendsto_nhds_unique (tendsto_Ulim hS hd t (c • x))
        (((tendsto_Ulim hS hd t x).const_smul c).congr fun n => by
          simp only [map_smul, RingHom.id_apply]) }
    1 (fun x => by simp [Ulim_norm hS hd])

theorem Uop_apply (t : ℝ) (x : H) : Uop hS hd t x = Ulim hS t x := rfl

theorem tendsto_Uop (t : ℝ) (x : H) :
    Tendsto (fun n => V hS n t x) atTop (𝓝 (Uop hS hd t x)) := tendsto_Ulim hS hd t x

theorem tendstoUniformlyOn (x : H) (L : ℝ) :
    TendstoUniformlyOn (fun n t => V hS n t x) (fun t => Uop hS hd t x) atTop
      (Set.Icc (-L) L) :=
  (uniform_cauchy hS hd x L).tendstoUniformlyOn_of_tendsto fun t _ => tendsto_Uop hS hd t x

theorem Uop_cont (x : H) : Continuous fun t => Uop hS hd t x := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hco : ContinuousOn (fun t => Uop hS hd t x) (Set.Icc (-(|t₀| + 1)) (|t₀| + 1)) :=
    (tendstoUniformlyOn hS hd x (|t₀| + 1)).continuousOn
      (Eventually.of_forall fun n => (U_cont _ x).continuousOn)
  exact hco.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t₀])
    (by linarith [le_abs_self t₀]))

/-- **The limit is a strongly continuous unitary group.** -/
def group : UGroup H where
  U := Uop hS hd
  add := fun s t x => by
    refine tendsto_nhds_unique (tendsto_Uop hS hd (s + t) x) ?_
    have h1 := tendsto_Uop hS hd t x
    have h2 := tendsto_Uop hS hd s (Uop hS hd t x)
    have key : Tendsto (fun n => V hS n s (V hS n t x) - V hS n s (Uop hS hd t x)) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := (tendsto_iff_norm_sub_tendsto_zero.mp h1)
      refine this.congr fun n => ?_
      rw [← map_sub, V_norm]
    have := key.add h2
    simp only [sub_add_cancel, zero_add] at this
    exact this.congr fun n => (V_add hS n s t x).symm
  zero := fun x => tendsto_nhds_unique (tendsto_Uop hS hd 0 x)
    (tendsto_const_nhds.congr fun n => (V_zero hS n x).symm)
  inner_eq := fun t x y => by
    have h := (tendsto_Uop hS hd t x).inner (𝕜 := ℂ) (tendsto_Uop hS hd t y)
    simp only [unitary_inner (V_unitary hS _ t)] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  cont := Uop_cont hS hd

theorem group_U : (group hS hd).U = Uop hS hd := rfl

/-! ### The generator of the limit group is `T` -/

theorem V_deriv (n : ℕ) (x : H) (s : ℝ) :
    HasDerivAt (fun r => V hS n r x) (V hS n s ((-I) • Tl hS ((n : ℝ) + 1) x)) s :=
  U_apply_deriv _ x s

theorem V_integral (n : ℕ) (x : H) (t : ℝ) :
    V hS n t x - x = ∫ s in (0 : ℝ)..t, V hS n s ((-I) • Tl hS ((n : ℝ) + 1) x) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => V_deriv hS hd n x s)
    ((U_cont _ _).intervalIntegrable _ _), V_zero]

theorem U_integral (x : T.domain) (t : ℝ) :
    Uop hS hd t x - x = ∫ s in (0 : ℝ)..t, Uop hS hd s ((-I) • T x) := by
  set z : H := (-I) • T x
  have hl : Tendsto (fun n => V hS n t x - x) atTop (𝓝 (Uop hS hd t x - x)) :=
    (tendsto_Uop hS hd t x).sub_const _
  have hT := Tl_tendsto hS hd x
  have hu := tendstoUniformlyOn hS hd z |t|
  have hr : Tendsto (fun n => ∫ s in (0 : ℝ)..t, V hS n s ((-I) • Tl hS ((n : ℝ) + 1) x))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, Uop hS hd s z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := ε / 2 / (|t| + 1) with hδ
    have hδpos : 0 < δ := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hT δ hδpos
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu δ hδpos)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_of_max_le_left hn
    have hn2 : N2 ≤ n := le_of_max_le_right hn
    have hi1 : IntervalIntegrable (fun s => V hS n s ((-I) • Tl hS ((n : ℝ) + 1) x))
        MeasureTheory.volume 0 t := (U_cont _ _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => Uop hS hd s z) MeasureTheory.volume 0 t :=
      (Uop_cont hS hd z).intervalIntegrable _ _
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hi1 hi2]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖V hS n s ((-I) • Tl hS ((n : ℝ) + 1) x) - Uop hS hd s z‖ ≤ 2 * δ := by
      intro s hs
      have hsI : s ∈ Set.Icc (-|t|) |t| := by
        rcases Set.mem_uIoc.mp hs with h | h
        · exact ⟨by linarith [abs_nonneg t], by linarith [le_abs_self t]⟩
        · exact ⟨by linarith [neg_abs_le t], by linarith [abs_nonneg t]⟩
      have e : V hS n s ((-I) • Tl hS ((n : ℝ) + 1) x) - Uop hS hd s z =
          V hS n s ((-I) • (Tl hS ((n : ℝ) + 1) x - T x)) + (V hS n s z - Uop hS hd s z) := by
        simp only [z, smul_sub, map_sub]; abel
      rw [e]
      calc _ ≤ ‖V hS n s ((-I) • (Tl hS ((n : ℝ) + 1) x - T x))‖ +
            ‖V hS n s z - Uop hS hd s z‖ := norm_add_le _ _
        _ ≤ δ + δ := by
            gcongr
            · rw [V_norm, norm_smul]
              have := hN1 n hn1
              rw [dist_eq_norm] at this
              simpa using this.le
            · have := hN2 n hn2 s hsI
              rw [dist_eq_norm, norm_sub_rev] at this
              exact this.le
        _ = 2 * δ := by ring
    calc _ ≤ 2 * δ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ < ε := by
          rw [sub_zero, hδ]
          have : 2 * (ε / 2 / (|t| + 1)) * |t| = ε * (|t| / (|t| + 1)) := by
            field_simp; ring
          rw [this]
          have h1 : |t| / (|t| + 1) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          nlinarith
  exact tendsto_nhds_unique hl (hr.congr fun n => (V_integral hS hd n x t).symm)

/-- **The generator of the limit group extends `T`**: `d/dt|₀ U(t)x = −iTx`. -/
theorem gen_extends (x : T.domain) :
    HasDerivAt (fun t => (group hS hd).U t x) ((-I) • T x) 0 := by
  have h := ((Uop_cont hS hd ((-I) • T x)).integral_hasStrictDerivAt 0 0).hasDerivAt
  have h0 : Uop hS hd 0 ((-I) • T x) = (-I) • T x := (group hS hd).zero _
  rw [h0] at h
  have := h.const_add (x : H)
  convert this using 1
  funext t
  rw [group_U, ← U_integral hS hd x t]; abel

/-- **The generator of the limit group is no larger than `T`** (self-adjoint operators are
maximal symmetric). -/
theorem gen_le {x v : H} (h : HasDerivAt (fun t => (group hS hd).U t x) v 0) :
    ∃ y : T.domain, (y : H) = x ∧ (-I) • T y = v := by
  have hsym := StoneGenerator.symmetric (group hS hd)
  obtain ⟨y, hy1, hy2⟩ := hS.adj x (I • v) fun z => by
    have hz := gen_extends hS hd z
    have := hsym ⟨(z : H), (-I) • T z, hz⟩ ⟨x, v, h⟩
    rw [gen_apply, gen_apply, vel_eq (G := group hS hd) (x := ⟨(z : H), _, hz⟩) hz,
      vel_eq (G := group hS hd) (x := ⟨x, v, h⟩) h, smul_smul] at this
    simpa using this
  refine ⟨y, hy1, ?_⟩
  rw [hy2, smul_smul]; simp

/-- **Stone's theorem, existence**: every densely defined self-adjoint operator `T` is the
generator of a strongly continuous unitary group `U(t) = e^{−itT}`. -/
theorem stone_existence : ∃ G : UGroup H,
    (∀ x : T.domain, HasDerivAt (fun t => G.U t x) ((-I) • T x) 0) ∧
    (∀ x v, HasDerivAt (fun t => G.U t x) v 0 → ∃ y : T.domain, (y : H) = x ∧ (-I) • T y = v) :=
  ⟨group hS hd, gen_extends hS hd, fun _ _ h => gen_le hS hd h⟩

/-- **Stone's theorem, uniqueness**: a strongly continuous unitary group whose generator
extends `T` is `e^{−itT}`. -/
theorem stone_uniqueness (G' : UGroup H)
    (h' : ∀ x : T.domain, HasDerivAt (fun t => G'.U t x) ((-I) • T x) 0) :
    G'.U = (group hS hd).U := by
  funext t
  refine (StoneUnique.stone_unique (group hS hd) G' (fun x v hx => ?_) t).symm
  obtain ⟨y, rfl, rfl⟩ := gen_le hS hd hx
  exact h' y

end FormalPhys.StoneExistence
