import FormalPhys.SelfAdjointCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-!
# Stone's theorem for strongly continuous unitary groups

Let `U : ℝ → H →L[ℂ] H` be a strongly continuous one-parameter unitary group on a complex
Hilbert space.  Its generator `T` is the unbounded operator
`T x = i · d/dt|₀ U(t) x` on the domain of those `x` for which the derivative exists.
We prove the part of Stone's theorem that goes from the group to the operator:

* `dense_domain`: the domain is dense (the averages `ε⁻¹ ∫₀^ε U(s) φ ds` lie in it);
* `symmetric`: `T` is symmetric;
* `isClosed`: `T` is closed;
* `surjective_add_I`: `T ± i` are onto, via a growth argument for `⟪U(t)x, y⟫`;
* `stone_selfAdjoint`: `T` is self-adjoint, i.e. `T* ⊆ T` (von Neumann's criterion).

The bounded case, with a norm-continuous group, is `StoneConverse`/`StoneContinuous`.
-/

open Complex Filter Topology intervalIntegral

noncomputable section

set_option linter.unusedSectionVars false

namespace FormalPhys.StoneGenerator

open FormalPhys.UnboundedCayley FormalPhys.DeficiencyRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- A strongly continuous one-parameter unitary group. -/
structure UGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : ℝ → H →L[ℂ] H
  add : ∀ s t x, U (s + t) x = U s (U t x)
  zero : ∀ x, U 0 x = x
  inner_eq : ∀ t x y, ⟪U t x, U t y⟫ = ⟪x, y⟫
  cont : ∀ x, Continuous fun t => U t x

variable (G : UGroup H)

namespace UGroup

theorem comm (s t : ℝ) (x : H) : G.U s (G.U t x) = G.U t (G.U s x) := by
  rw [← G.add, ← G.add, add_comm]

theorem inv (t : ℝ) (x : H) : G.U t (G.U (-t) x) = x := by
  rw [← G.add, add_neg_cancel, G.zero]

theorem adjoint (t : ℝ) (x y : H) : ⟪G.U t x, y⟫ = ⟪x, G.U (-t) y⟫ := by
  conv_lhs => rw [← G.inv t y]
  exact G.inner_eq t _ _

theorem norm_eq (t : ℝ) (x : H) : ‖G.U t x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_inner ℂ, @norm_eq_sqrt_inner ℂ, G.inner_eq]

end UGroup

/-- A complex-linear map, differentiated along a real curve. -/
theorem clm_deriv (L : H →L[ℂ] H) {f : ℝ → H} {f' : H} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => L (f s)) (L f') t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- The domain of the generator. -/
def dom : Submodule ℂ H where
  carrier := {x | ∃ v, HasDerivAt (fun t => G.U t x) v 0}
  add_mem' := by
    rintro x y ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v + w, by simpa using hv.add hw⟩
  zero_mem' := ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (0 : H)⟩
  smul_mem' := by
    rintro c x ⟨v, hv⟩
    exact ⟨c • v, by simpa using hv.const_smul c⟩

theorem mem_dom {x : H} : x ∈ dom G ↔ ∃ v, HasDerivAt (fun t => G.U t x) v 0 := Iff.rfl

/-- The derivative `d/dt|₀ U(t) x`. -/
def vel (x : dom G) : H := deriv (fun t => G.U t x) 0

theorem hasDerivAt_vel (x : dom G) : HasDerivAt (fun t => G.U t x) (vel G x) 0 := by
  obtain ⟨v, hv⟩ := x.2
  exact hv.differentiableAt.hasDerivAt

theorem vel_eq {x : dom G} {v : H} (h : HasDerivAt (fun t => G.U t x) v 0) : vel G x = v :=
  (hasDerivAt_vel G x).unique h

/-- The generator `T x = i · d/dt|₀ U(t) x`. -/
def gen : H →ₗ.[ℂ] H where
  domain := dom G
  toFun :=
    { toFun := fun x => I • vel G x
      map_add' := fun x y => by
        show I • vel G (x + y) = I • vel G x + I • vel G y
        rw [← smul_add]; congr 1
        exact vel_eq (G := G) (x := x + y) (by simpa using (hasDerivAt_vel G x).add (hasDerivAt_vel G y))
      map_smul' := fun c x => by
        show I • vel G (c • x) = c • (I • vel G x)
        rw [smul_comm c]; congr 1
        exact vel_eq (G := G) (x := c • x) (by simpa using (hasDerivAt_vel G x).const_smul c) }

theorem gen_apply (x : dom G) : gen G x = I • vel G x := rfl

theorem vel_eq_gen (x : dom G) : vel G x = (-I) • gen G x := by
  rw [gen_apply, smul_smul]; simp

/-- Off zero, the orbit of a domain vector is differentiable everywhere. -/
theorem hasDerivAt_orbit (x : dom G) (t : ℝ) :
    HasDerivAt (fun s => G.U s x) (G.U t (vel G x)) t := by
  have h1 : HasDerivAt (fun s => G.U (s - t) x) (vel G x) t :=
    HasDerivAt.comp_sub_const t t (by simpa using hasDerivAt_vel G x)
  have h2 := clm_deriv (G.U t) h1
  have e : (fun s => G.U s x) = fun s => G.U t (G.U (s - t) x) := by
    funext s; rw [← G.add, add_sub_cancel]
  rw [e]; exact h2

/-- The domain is invariant and the generator commutes with the group. -/
theorem orbit_mem (x : dom G) (t : ℝ) : G.U t x ∈ dom G :=
  ⟨G.U t (vel G x), by
    have := clm_deriv (G.U t) (hasDerivAt_vel G x)
    simpa [G.comm t] using this⟩

theorem vel_orbit (x : dom G) (t : ℝ) :
    vel G ⟨G.U t x, orbit_mem G x t⟩ = G.U t (vel G x) := by
  apply vel_eq
  have := clm_deriv (G.U t) (hasDerivAt_vel G x)
  simpa [G.comm t] using this

/-! ### Symmetry -/

theorem vel_skew (x y : dom G) : ⟪vel G x, (y : H)⟫ = -⟪(x : H), vel G y⟫ := by
  have h1 : HasDerivAt (fun t => ⟪G.U t x, (y : H)⟫) ⟪vel G x, (y : H)⟫ 0 := by
    simpa using (hasDerivAt_vel G x).inner ℂ (hasDerivAt_const (0 : ℝ) (y : H))
  have hneg : HasDerivAt (fun t => G.U (-t) y) (-vel G y) 0 := by
    have hv : HasDerivAt (fun t => G.U t y) (vel G y) (-0) := by simpa using hasDerivAt_vel G y
    have := hv.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun t => ⟪(x : H), G.U (-t) y⟫) ⟪(x : H), -vel G y⟫ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (x : H)).inner ℂ hneg
  have e : (fun t => ⟪G.U t x, (y : H)⟫) = fun t => ⟪(x : H), G.U (-t) y⟫ := by
    funext t; exact G.adjoint t _ _
  rw [e] at h1
  rw [h1.unique h2, inner_neg_right]

/-- **The generator is symmetric.** -/
theorem symmetric : Symmetric (gen G) := by
  intro x y
  rw [gen_apply, gen_apply, inner_smul_left, inner_smul_right, vel_skew, conj_I]
  ring

/-! ### Density of the domain -/

/-- `F φ ε = ∫₀^ε U(s) φ ds`. -/
def F (φ : H) (ε : ℝ) : H := ∫ s in (0 : ℝ)..ε, G.U s φ

theorem hasDerivAt_F (φ : H) (t : ℝ) : HasDerivAt (F G φ) (G.U t φ) t :=
  ((G.cont φ).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem U_F (φ : H) (t ε : ℝ) : G.U t (F G φ ε) = F G φ (t + ε) - F G φ t := by
  unfold F
  rw [← (G.U t).intervalIntegral_comp_comm ((G.cont φ).intervalIntegrable _ _)]
  simp_rw [← G.add]
  rw [intervalIntegral.integral_comp_add_left (fun s => G.U s φ) t, add_zero]
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((G.cont φ).intervalIntegrable _ _) ((G.cont φ).intervalIntegrable _ _)

theorem F_mem (φ : H) (ε : ℝ) : F G φ ε ∈ dom G := by
  refine ⟨G.U ε φ - G.U 0 φ, ?_⟩
  have h1 : HasDerivAt (fun t => F G φ (t + ε)) (G.U ε φ) 0 :=
    HasDerivAt.comp_add_const 0 ε (by simpa using hasDerivAt_F G φ ε)
  have := h1.sub (hasDerivAt_F G φ 0)
  simpa [U_F] using this

/-- **The domain of the generator is dense.** -/
theorem dense_domain : Dense (dom G : Set H) := by
  intro φ
  have h := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_F G φ 0))
  have hF0 : F G φ 0 = 0 := by simp [F]
  rw [G.zero] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun ε => ?_)
  simp only [slope_def_module, hF0, sub_zero, Set.mem_setOf_eq, SetLike.mem_coe]
  exact (dom G).smul_of_tower_mem _ (F_mem G φ ε)

/-- **Schrödinger's equation**: on the domain, `d/dt U(t)x = -i T U(t)x`. -/
theorem schrodinger (x : dom G) (t : ℝ) :
    HasDerivAt (fun s => G.U s x) ((-I) • gen G ⟨G.U t x, orbit_mem G x t⟩) t := by
  rw [← vel_eq_gen, vel_orbit]; exact hasDerivAt_orbit G x t

/-! ### Closedness -/

theorem integral_formula (x : dom G) (t : ℝ) :
    G.U t x - x = ∫ s in (0 : ℝ)..t, G.U s (vel G x) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_orbit G x s)
      ((G.cont _).intervalIntegrable _ _), G.zero]

/-- **The generator is closed.** -/
theorem isClosed : (gen G).IsClosed := by
  rw [LinearPMap.IsClosed, ← isSeqClosed_iff_isClosed]
  intro p q hp hq
  choose x hx using fun n => (LinearPMap.mem_graph_iff _).mp (hp n)
  have h1 : Tendsto (fun n => ((x n : dom G) : H)) atTop (𝓝 q.1) := by
    have := (continuous_fst.tendsto q).comp hq
    refine this.congr (fun n => ?_)
    simp [(hx n).1]
  have h2 : Tendsto (fun n => gen G (x n)) atTop (𝓝 q.2) := by
    have := (continuous_snd.tendsto q).comp hq
    refine this.congr (fun n => ?_)
    simp [(hx n).2]
  set v : H := (-I) • q.2 with hvdef
  have hv : Tendsto (fun n => vel G (x n)) atTop (𝓝 v) := by
    simp_rw [vel_eq_gen]; exact h2.const_smul _
  have key : ∀ t, G.U t q.1 - q.1 = ∫ s in (0 : ℝ)..t, G.U s v := by
    intro t
    have hl : Tendsto (fun n => G.U t (x n) - (x n : H)) atTop (𝓝 (G.U t q.1 - q.1)) :=
      (((G.U t).continuous.tendsto _).comp h1).sub h1
    have hr : Tendsto (fun n => ∫ s in (0 : ℝ)..t, G.U s (vel G (x n))) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, G.U s v)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n => ‖vel G (x n) - v‖ * |t - 0|)
        (fun n => norm_nonneg _) (fun n => ?_) ?_
      · rw [← intervalIntegral.integral_sub ((G.cont _).intervalIntegrable _ _)
          ((G.cont _).intervalIntegrable _ _)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
        rw [← map_sub, G.norm_eq]
      · have : Tendsto (fun n => ‖vel G (x n) - v‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hv
        simpa using this.mul_const |t - 0|
    exact tendsto_nhds_unique (hl.congr (fun n => integral_formula G (x n) t)) hr
  have hd : HasDerivAt (fun t => G.U t q.1) v 0 := by
    have := ((G.cont v).integral_hasStrictDerivAt 0 0).hasDerivAt.const_add q.1
    rw [G.zero] at this
    convert this using 1
    funext t; rw [← key t]; abel
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨q.1, v, hd⟩, rfl, ?_⟩
  show I • vel G ⟨q.1, v, hd⟩ = q.2
  rw [vel_eq (G := G) hd, hvdef, smul_smul]
  simp

/-! ### `T ± i` are onto -/

/-- A vector orthogonal to `ran(T + s i)` (`s = ±1`) is orthogonal to the domain:
`f(t) = ⟪U(t)x, y⟫` solves `f' = -s f` and is bounded, hence vanishes. -/
theorem orth_dom {s : ℝ} (hs : s ^ 2 = 1) {y : H}
    (hy : ∀ z : dom G, ⟪A (gen G) s z, y⟫ = 0) (x : dom G) : ⟪(x : H), y⟫ = 0 := by
  set f : ℝ → ℂ := fun t => ⟪G.U t x, y⟫ with hfdef
  have hf : ∀ t, HasDerivAt f (-(s : ℂ) * f t) t := by
    intro t
    have h1 : HasDerivAt f ⟪G.U t (vel G x), y⟫ t := by
      simpa using (hasDerivAt_orbit G x t).inner ℂ (hasDerivAt_const t y)
    convert h1 using 1
    have hz := hy ⟨G.U t x, orbit_mem G x t⟩
    rw [← vel_orbit, vel_eq_gen, inner_smul_left]
    simp only [A, inner_add_left, inner_smul_left, map_mul, conj_ofReal, conj_I] at hz
    simp only [map_neg, conj_I, neg_neg, hfdef]
    linear_combination (-I) * hz + (-(s : ℂ) * ⟪G.U t x, y⟫) * I_sq
  set g : ℝ → ℂ := fun t => (Real.exp (s * t) : ℂ) * f t with hgdef
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have he0 : HasDerivAt (fun t => Real.exp (s * t)) (Real.exp (s * t) * s) t := by
      simpa using ((hasDerivAt_id t).const_mul s).exp
    have he := he0.ofReal_comp
    convert he.mul (hf t) using 1
    push_cast; ring
  have hconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) t 0
  have g0 : g 0 = f 0 := by simp [hgdef]
  have hb : ∀ r : ℝ, ‖f 0‖ ≤ Real.exp (-r) * (‖(x : H)‖ * ‖y‖) := by
    intro r
    have e := hconst (-s * r)
    rw [g0] at e
    rw [← e, hgdef]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : s * (-s * r) = -r := by linear_combination (-r) * hs
    rw [this]
    gcongr
    calc ‖f (-s * r)‖ ≤ ‖G.U (-s * r) x‖ * ‖y‖ := norm_inner_le_norm _ _
      _ = _ := by rw [G.norm_eq]
  have h0 : ‖f 0‖ ≤ 0 := by
    have ht : Tendsto (fun r : ℝ => Real.exp (-r) * (‖(x : H)‖ * ‖y‖)) atTop
        (𝓝 (0 * (‖(x : H)‖ * ‖y‖))) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.mul_const _
    rw [zero_mul] at ht
    exact ge_of_tendsto' ht hb
  have : f 0 = ⟪(x : H), y⟫ := by simp [hfdef, G.zero]
  rw [← this]; exact norm_le_zero_iff.mp h0

/-- `T + s i` as a linear map on the domain. -/
def Alin (s : ℝ) : (gen G).domain →ₗ[ℂ] H := (gen G).toFun + ((s : ℂ) * I) • (gen G).domain.subtype

theorem Alin_apply (s : ℝ) (z : (gen G).domain) : Alin G s z = A (gen G) s z := rfl

/-- **`T ± i` are surjective.** -/
theorem surjective_A {s : ℝ} (hs : s ^ 2 = 1) : Function.Surjective (A (gen G) s) := by
  set K := LinearMap.range (Alin G s)
  have hKs : (K : Set H) = Set.range (A (gen G) s) := by
    ext y; simp only [K, LinearMap.range_coe]
    exact Iff.rfl
  have hK : IsClosed (K : Set H) := by
    rw [hKs]; exact range_closed (symmetric G) (isClosed G) s hs
  haveI : CompleteSpace K := hK.completeSpace_coe
  have hbot : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy' : ∀ z : dom G, ⟪A (gen G) s z, y⟫ = 0 := fun z =>
      (Submodule.mem_orthogonal K y).mp hy _ ⟨z, rfl⟩
    have hcl : closure (dom G : Set H) ⊆ {u | ⟪u, y⟫ = 0} :=
      closure_minimal (fun u hu => orth_dom G hs hy' ⟨u, hu⟩)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    have := hcl (dense_domain G y)
    exact inner_self_eq_zero.mp this
  have htop := Submodule.orthogonal_eq_bot_iff.mp hbot
  intro ψ
  have : ψ ∈ K := by rw [htop]; trivial
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

/-- **Stone's theorem** (group ⇒ generator): the generator of a strongly continuous unitary
group is self-adjoint: every `(y, w)` in the graph of `T*` lies in the graph of `T`. -/
theorem stone_selfAdjoint {y w : H} (hy : ∀ z : dom G, ⟪gen G z, y⟫ = ⟪(z : H), w⟫) :
    ∃ x : dom G, (x : H) = y ∧ gen G x = w :=
  SelfAdjointCriterion.self_adjoint (symmetric G) (surjective_A G (by norm_num))
    (surjective_A G (by norm_num)) hy

/-- Summary: densely defined, symmetric, closed and self-adjoint. -/
theorem stone :
    Dense (dom G : Set H) ∧ Symmetric (gen G) ∧ (gen G).IsClosed ∧
      ∀ y w : H, (∀ z : dom G, ⟪gen G z, y⟫ = ⟪(z : H), w⟫) →
        ∃ x : dom G, (x : H) = y ∧ gen G x = w :=
  ⟨dense_domain G, symmetric G, isClosed G, fun _ _ hy => stone_selfAdjoint G hy⟩

end FormalPhys.StoneGenerator
