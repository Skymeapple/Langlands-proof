import FormalPhys.SpectralGap

/-!
# Spectral projections of open intervals

`SpectralGap` builds the spectral projection `1_{[d₁, c₂]}(T)` of a self-adjoint operator only
when the spectrum has gaps around the endpoints, so that the indicator agrees on `σ(T)` with a
continuous function.  Here we drop the gap hypothesis.  For an arbitrary open interval
`(a, b)` the indicator `1_{(a,b)}` is the pointwise limit of an increasing sequence of tent
functions `tₙ` (`t`), each `1` on `[a + δₙ, b - δₙ]` and supported in `(a + δₙ₊₁, b - δₙ₊₁)`,
`δₙ = (b - a)/(n + 3)`.  We prove:

* positivity of the real functional calculus: `h ≥ 0 ⟹ ⟨h(T)ψ, ψ⟩ ≥ 0` (`op_nonneg`), and
  `‖h(T)ψ‖² ≤ ⟨h(T)ψ, ψ⟩` for `0 ≤ h ≤ 1` (`op_sq_le`);
* the sequence `tₙ(T)ψ` is Cauchy (`cauchy`), by monotone convergence of `⟨tₙ(T)ψ, ψ⟩`;
* its strong limit `P = 1_{(a,b)}(T)` (`P`, via Banach–Steinhaus) is an **orthogonal
  projection** (`P_idem`, `P_selfAdjoint`) that commutes with the whole functional calculus
  (`P_comm`) and the resolvent (`P_comm_resolvent`);
* `P = 0` when `σ(T) ∩ (a, b) = ∅` (`P_eq_zero`), and `P` absorbs every tent projection
  supported strictly inside `(a, b)` (`P_absorb`), so `1_{[d₁,c₂]}(T) ≤ 1_{(a,b)}(T)`;
* the finite projection-valued-measure laws: monotonicity `(a, b) ⊆ (c, d) ⟹ P_{cd} P_{ab} = P_{ab}`
  (`P_mono`) and orthogonality of disjoint intervals `P_{ab} P_{cd} = 0` (`P_disjoint`);
* **continuity from below**: `1_{(aₖ,bₖ)}(T) → 1_{(a,b)}(T)` strongly when `(aₖ, bₖ) ⊆ (a, b)`,
  `aₖ → a`, `bₖ → b` (`P_tendsto`), the σ-additivity of the spectral measure along exhausting
  intervals;
* the **Born rule** for energy measurements: `Prob(E ∈ (a, b)) = ⟨Pψ, ψ⟩ = ‖Pψ‖² ∈ [0, ‖ψ‖²]`
  (`born`).

This is the projection-valued measure of the spectral theorem evaluated on open intervals.
Extending it to all Borel sets (countable additivity) is not done here.
-/

open Complex ContinuousLinearMap Filter Topology Set

namespace FormalPhys.SpectralInterval

open SAResolvent SpectralCalculus SpectralGap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T)

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Real symbols vanishing at infinity -/

/-- Real admissible symbols with limit `0` at `±∞`. -/
structure RAdm (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  lim : Tendsto h (cocompact ℝ) (𝓝 0)

theorem RAdm.adm {h : ℝ → ℝ} (hh : RAdm h) : Adm (fun x => (h x : ℂ)) 0 :=
  ⟨continuous_ofReal.comp hh.cont, by simpa using (continuous_ofReal.tendsto 0).comp hh.lim⟩

theorem RAdm.sub {h k : ℝ → ℝ} (hh : RAdm h) (hk : RAdm k) : RAdm (fun x => h x - k x) :=
  ⟨hh.cont.sub hk.cont, by simpa using hh.lim.sub hk.lim⟩

theorem RAdm.mul {h k : ℝ → ℝ} (hh : RAdm h) (hk : RAdm k) : RAdm (fun x => h x * k x) :=
  ⟨hh.cont.mul hk.cont, by simpa using hh.lim.mul hk.lim⟩

theorem RAdm.sqrt {h : ℝ → ℝ} (hh : RAdm h) : RAdm (fun x => Real.sqrt (h x)) :=
  ⟨Real.continuous_sqrt.comp hh.cont, by simpa using (Real.continuous_sqrt.tendsto 0).comp hh.lim⟩

theorem radm_zero : RAdm (fun _ => 0) := ⟨continuous_const, tendsto_const_nhds⟩

/-- `h(T)` for a real symbol `h`. -/
def op (h : ℝ → ℝ) : H →L[ℂ] H := fT hS (fun x => (h x : ℂ)) 0

theorem op_mul {h k : ℝ → ℝ} (hh : RAdm h) (hk : RAdm k) :
    op hS (fun x => h x * k x) = op hS h * op hS k := by
  unfold op
  rw [← fT_mul hS hh.adm hk.adm, mul_zero]
  simp only [ofReal_mul]

theorem op_add {h k : ℝ → ℝ} (hh : RAdm h) (hk : RAdm k) :
    op hS (fun x => h x + k x) = op hS h + op hS k := by
  unfold op
  rw [← fT_add hS hh.adm hk.adm, add_zero]
  simp only [ofReal_add]

theorem op_sub {h k : ℝ → ℝ} (hh : RAdm h) (hk : RAdm k) :
    op hS (fun x => h x - k x) = op hS h - op hS k := by
  rw [eq_sub_iff_add_eq, ← op_add hS (hh.sub hk) hk]
  congr 1
  funext x
  simp

theorem op_zero : op hS (fun _ => 0) = 0 := by
  simpa using op_sub hS radm_zero radm_zero

theorem op_selfAdjoint (h : ℝ → ℝ) : IsSelfAdjoint (op hS h) :=
  fT_selfAdjoint hS (fun x => by simp) (by simp)

theorem op_symm (h : ℝ → ℝ) (ψ φ : H) : ⟪op hS h ψ, φ⟫ = ⟪ψ, op hS h φ⟫ :=
  (op_selfAdjoint hS h).isSymmetric ψ φ

theorem inner_op_op (h : ℝ → ℝ) (ψ : H) :
    ⟪op hS h (op hS h ψ), ψ⟫ = ⟪op hS h ψ, op hS h ψ⟫ :=
  op_symm hS h _ _

/-- **Positivity**: a nonnegative symbol gives a positive operator. -/
theorem op_nonneg {h : ℝ → ℝ} (hh : RAdm h) (h0 : ∀ x, 0 ≤ h x) (ψ : H) :
    0 ≤ RCLike.re ⟪op hS h ψ, ψ⟫ := by
  have hk := hh.sqrt
  have e : op hS h = op hS (fun x => Real.sqrt (h x)) * op hS (fun x => Real.sqrt (h x)) := by
    rw [← op_mul hS hk hk]
    congr 1
    funext x
    exact (Real.mul_self_sqrt (h0 x)).symm
  rw [e, mul_apply, inner_op_op]
  exact inner_self_nonneg

/-- For `0 ≤ h ≤ 1`: `‖h(T)ψ‖² ≤ ⟨h(T)ψ, ψ⟩`. -/
theorem op_sq_le {h : ℝ → ℝ} (hh : RAdm h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) (ψ : H) :
    ‖op hS h ψ‖ ^ 2 ≤ RCLike.re ⟪op hS h ψ, ψ⟫ := by
  have hd : RAdm (fun x => h x - h x * h x) := hh.sub (hh.mul hh)
  have e : op hS h = op hS (fun x => h x - h x * h x) + op hS h * op hS h := by
    rw [← op_mul hS hh hh, ← op_add hS hd (hh.mul hh)]
    congr 1
    funext x
    ring
  have hp := op_nonneg hS hd (fun x => by nlinarith [h0 x, h1 x]) ψ
  rw [@norm_sq_eq_inner ℂ, ← inner_op_op, ← mul_apply]
  conv_rhs => rw [e]
  rw [add_apply, inner_add_left, map_add]
  linarith

/-! ### The increasing tent sequence -/

variable {a b : ℝ}

/-- `δₙ = (b - a)/(n + 3)`. -/
def δ (a b : ℝ) (n : ℕ) : ℝ := (b - a) / (n + 3)

theorem δ_pos (hab : a < b) (n : ℕ) : 0 < δ a b n :=
  div_pos (by linarith) (by positivity)

theorem δ_anti (hab : a < b) {n m : ℕ} (h : n ≤ m) : δ a b m ≤ δ a b n := by
  unfold δ
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  have : (n : ℝ) ≤ m := by exact_mod_cast h
  linarith

theorem δ_succ_lt (hab : a < b) (n : ℕ) : δ a b (n + 1) < δ a b n := by
  unfold δ
  apply div_lt_div_of_pos_left (by linarith) (by positivity)
  push_cast; linarith

theorem δ_le (hab : a < b) (n : ℕ) : 3 * δ a b n ≤ b - a := by
  unfold δ
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

theorem δ_tendsto : Tendsto (δ a b) atTop (𝓝 0) := by
  unfold δ
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

/-- The `n`-th tent: `1` on `[a + δₙ, b - δₙ]`, `0` off `(a + δₙ₊₁, b - δₙ₊₁)`. -/
def t (a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  tent (a + δ a b (n + 1)) (a + δ a b n) (b - δ a b n) (b - δ a b (n + 1))

theorem t_nonneg (n : ℕ) (x : ℝ) : 0 ≤ t a b n x := le_max_left _ _

theorem t_le_one (n : ℕ) (x : ℝ) : t a b n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem t_zero (hab : a < b) (n : ℕ) {x : ℝ}
    (hx : x ≤ a + δ a b (n + 1) ∨ b - δ a b (n + 1) ≤ x) : t a b n x = 0 := by
  have hs := δ_succ_lt hab n
  rcases hx with hx | hx
  · exact tent_left (by linarith) hx
  · exact tent_right (by linarith) hx

theorem t_one (hab : a < b) (n : ℕ) {x : ℝ} (hx : a + δ a b n ≤ x) (hx' : x ≤ b - δ a b n) :
    t a b n x = 1 := by
  have hs := δ_succ_lt hab n
  exact tent_mid (by linarith) (by linarith) hx hx'

theorem t_mul (hab : a < b) {n m : ℕ} (h : n < m) (x : ℝ) : t a b m x * t a b n x = t a b n x := by
  by_cases hx : a + δ a b (n + 1) < x ∧ x < b - δ a b (n + 1)
  · have hd := δ_anti hab (Nat.succ_le_of_lt h)
    rw [t_one hab m (by linarith [hx.1]) (by linarith [hx.2]), one_mul]
  · rw [not_and_or, not_lt, not_lt] at hx
    rw [t_zero hab n hx, mul_zero]

theorem t_mono (hab : a < b) {n m : ℕ} (h : n ≤ m) (x : ℝ) : t a b n x ≤ t a b m x := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · rw [← t_mul hab h x]
    exact mul_le_of_le_one_right (t_nonneg m x) (t_le_one n x)

theorem radm_t (hab : a < b) (n : ℕ) : RAdm (t a b n) := by
  refine ⟨continuous_tent, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isCompact_Icc (a := a + δ a b (n + 1)) (b := b - δ a b (n + 1))).compl_mem_cocompact]
    with x hx
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
  exact (t_zero hab n (hx.imp le_of_lt le_of_lt)).symm

/-- Off `(a, b)` every tent vanishes. -/
theorem t_out (hab : a < b) (n : ℕ) {x : ℝ} (hx : x ∉ Ioo a b) : t a b n x = 0 := by
  have hp := δ_pos hab (n + 1)
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  exact t_zero hab n (hx.imp (fun h => by linarith) (fun h => by linarith))

/-- On `(a, b)` the tents are eventually `1`: `tₙ → 1_{(a,b)}` pointwise. -/
theorem t_eventually_one (hab : a < b) {x : ℝ} (hx : x ∈ Ioo a b) :
    ∀ᶠ n in atTop, t a b n x = 1 := by
  have hε : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  filter_upwards [(tendsto_order.1 (δ_tendsto (a := a) (b := b))).2 _ hε] with n hn
  exact t_one hab n (by linarith [min_le_left (x - a) (b - x)])
    (by linarith [min_le_right (x - a) (b - x)])

/-! ### The approximating operators -/

/-- `Pₙ = tₙ(T)`. -/
def Pn (a b : ℝ) (n : ℕ) : H →L[ℂ] H := op hS (t a b n)

theorem Pn_mul (hab : a < b) {n m : ℕ} (h : n < m) : Pn hS a b m * Pn hS a b n = Pn hS a b n := by
  unfold Pn
  rw [← op_mul hS (radm_t hab m) (radm_t hab n)]
  congr 1
  funext x
  exact t_mul hab h x

theorem Pn_symm (n : ℕ) (ψ φ : H) : ⟪Pn hS a b n ψ, φ⟫ = ⟪ψ, Pn hS a b n φ⟫ := op_symm hS _ ψ φ

theorem Pn_comm (hab : a < b) (n : ℕ) {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) :
    Pn hS a b n * fT hS f L = fT hS f L * Pn hS a b n := by
  have ha := (radm_t hab n).adm
  unfold Pn op
  rw [← fT_mul hS ha hf, ← fT_mul hS hf ha, zero_mul, mul_zero]
  congr 1
  funext x; ring

/-- The expectation `qₙ = ⟨Pₙψ, ψ⟩`. -/
def q (a b : ℝ) (ψ : H) (n : ℕ) : ℝ := RCLike.re ⟪Pn hS a b n ψ, ψ⟫

theorem Pn_sub (hab : a < b) (n m : ℕ) :
    op hS (fun x => t a b m x - t a b n x) = Pn hS a b m - Pn hS a b n :=
  op_sub hS (radm_t hab m) (radm_t hab n)

theorem q_mono (hab : a < b) (ψ : H) : Monotone (q hS a b ψ) := by
  intro n m h
  have hp := op_nonneg hS ((radm_t hab m).sub (radm_t hab n))
    (fun x => sub_nonneg.2 (t_mono hab h x)) ψ
  rw [Pn_sub hS hab, sub_apply, inner_sub_left, map_sub] at hp
  unfold q
  linarith

theorem q_le (hab : a < b) (ψ : H) (n : ℕ) : q hS a b ψ n ≤ ‖ψ‖ ^ 2 := by
  have hn : ‖Pn hS a b n‖ ≤ 1 :=
    norm_fT_le hS (radm_t hab n).adm zero_le_one
      (fun x => by rw [norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (t_nonneg n x)]; exact t_le_one n x)
      (by simp)
  unfold q
  calc RCLike.re ⟪Pn hS a b n ψ, ψ⟫ ≤ ‖⟪Pn hS a b n ψ, ψ⟫‖ := RCLike.re_le_norm _
    _ ≤ ‖Pn hS a b n ψ‖ * ‖ψ‖ := norm_inner_le_norm _ _
    _ ≤ (‖Pn hS a b n‖ * ‖ψ‖) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
    _ ≤ (1 * ‖ψ‖) * ‖ψ‖ := by gcongr
    _ = ‖ψ‖ ^ 2 := by ring

theorem dist_sq_le (hab : a < b) (ψ : H) {n m : ℕ} (h : n ≤ m) :
    ‖Pn hS a b m ψ - Pn hS a b n ψ‖ ^ 2 ≤ q hS a b ψ m - q hS a b ψ n := by
  have hs := op_sq_le hS ((radm_t hab m).sub (radm_t hab n))
    (fun x => sub_nonneg.2 (t_mono hab h x))
    (fun x => by linarith [t_le_one (a := a) (b := b) m x, t_nonneg (a := a) (b := b) n x]) ψ
  rw [Pn_sub hS hab, sub_apply, inner_sub_left, map_sub] at hs
  exact hs

/-- **Strong convergence**: `tₙ(T)ψ` is a Cauchy sequence. -/
theorem cauchy (hab : a < b) (ψ : H) : CauchySeq fun n => Pn hS a b n ψ := by
  have hbdd : BddAbove (range (q hS a b ψ)) := ⟨‖ψ‖ ^ 2, by rintro _ ⟨n, rfl⟩; exact q_le hS hab ψ n⟩
  set A := ⨆ n, q hS a b ψ n
  have hq : Tendsto (q hS a b ψ) atTop (𝓝 A) := tendsto_atTop_ciSup (q_mono hS hab ψ) hbdd
  refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt (A - q hS a b ψ n)) (fun n m h => ?_) ?_
  · rw [dist_eq_norm, ← norm_neg, neg_sub]
    have h1 := Real.abs_le_sqrt (dist_sq_le hS hab ψ h)
    rw [_root_.abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (Real.sqrt_le_sqrt (by linarith [le_ciSup hbdd m]))
  · simpa using (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds (x := A) |>.sub hq)

theorem exists_lim (hab : a < b) (ψ : H) : ∃ φ, Tendsto (fun n => Pn hS a b n ψ) atTop (𝓝 φ) :=
  cauchySeq_tendsto_of_complete (cauchy hS hab ψ)

/-! ### The spectral projection `1_{(a,b)}(T)` -/

/-- **`P = 1_{(a,b)}(T)`**, the strong limit of `tₙ(T)`. -/
def P (hab : a < b) : H →L[ℂ] H :=
  continuousLinearMapOfTendsto (fun n => Pn hS a b n)
    (f := fun ψ => limUnder atTop fun n => Pn hS a b n ψ)
    (tendsto_pi_nhds.2 fun ψ => tendsto_nhds_limUnder (exists_lim hS hab ψ))

theorem tendsto_P (hab : a < b) (ψ : H) :
    Tendsto (fun n => Pn hS a b n ψ) atTop (𝓝 (P hS hab ψ)) :=
  tendsto_nhds_limUnder (exists_lim hS hab ψ)

theorem P_Pn (hab : a < b) (n : ℕ) (ψ : H) : P hS hab (Pn hS a b n ψ) = Pn hS a b n ψ := by
  refine tendsto_nhds_unique (tendsto_P hS hab _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [← mul_apply, Pn_mul hS hab hm]

/-- `P² = P`. -/
theorem P_idem (hab : a < b) : IsIdempotentElem (P hS hab) := by
  ext ψ
  rw [mul_apply]
  refine tendsto_nhds_unique ((P hS hab).continuous.tendsto _ |>.comp (tendsto_P hS hab ψ)) ?_
  simp only [Function.comp_def, P_Pn]
  exact tendsto_P hS hab ψ

theorem P_symm (hab : a < b) (ψ φ : H) : ⟪P hS hab ψ, φ⟫ = ⟪ψ, P hS hab φ⟫ := by
  refine tendsto_nhds_unique ((tendsto_P hS hab ψ).inner tendsto_const_nhds) ?_
  simp only [Pn_symm]
  exact tendsto_const_nhds.inner (tendsto_P hS hab φ)

/-- `P* = P`. -/
theorem P_selfAdjoint (hab : a < b) : IsSelfAdjoint (P hS hab) := by
  rw [IsSelfAdjoint, star_eq_adjoint]
  exact ((eq_adjoint_iff _ _).2 (P_symm hS hab)).symm

/-- `P = 1_{(a,b)}(T)` is an orthogonal projection. -/
theorem P_orthogonal (hab : a < b) : IsIdempotentElem (P hS hab) ∧ IsSelfAdjoint (P hS hab) :=
  ⟨P_idem hS hab, P_selfAdjoint hS hab⟩

/-- `P` commutes with every operator of the functional calculus. -/
theorem P_comm (hab : a < b) {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) :
    P hS hab * fT hS f L = fT hS f L * P hS hab := by
  ext ψ
  rw [mul_apply, mul_apply]
  refine tendsto_nhds_unique (tendsto_P hS hab _) ?_
  have h := (fT hS f L).continuous.tendsto _ |>.comp (tendsto_P hS hab ψ)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← mul_apply, ← mul_apply, Pn_comm hS hab n hf]

/-- `P` commutes with the resolvent `(T + i)⁻¹`, hence reduces `T`. -/
theorem P_comm_resolvent (hab : a < b) : P hS hab * R hS 1 = R hS 1 * P hS hab := by
  rw [← fT_resolvent hS]
  exact P_comm hS hab adm_resolvent

/-- **Detection**: if `σ(T) ∩ (a, b) = ∅` then `1_{(a,b)}(T) = 0`. -/
theorem P_eq_zero (hab : a < b) (hspec : ∀ x ∈ spec hS, x ∉ Ioo a b) : P hS hab = 0 := by
  have h0 : ∀ n, Pn hS a b n = 0 := fun n => by
    rw [← op_zero hS]
    unfold Pn op
    apply fT_congr
    intro x hx
    simp [t_out hab n (hspec x hx)]
  ext ψ
  refine tendsto_nhds_unique (tendsto_P hS hab ψ) ?_
  simp [h0]

/-- **Absorption**: every tent projection `fT(τ)` supported strictly inside `(a, b)` is
absorbed by `1_{(a,b)}(T)`; with `SpectralGap.Gaps` this says `1_{[d₁,c₂]}(T) ≤ 1_{(a,b)}(T)`. -/
theorem P_absorb (hab : a < b) {c₁ d₁ c₂ d₂ : ℝ} (h1 : c₁ < d₁) (h2 : c₂ < d₂)
    (ha : a < c₁) (hb : d₂ < b) :
    P hS hab * SpectralGap.proj hS c₁ d₁ c₂ d₂ = SpectralGap.proj hS c₁ d₁ c₂ d₂ := by
  have hε : 0 < min (c₁ - a) (b - d₂) := lt_min (by linarith) (by linarith)
  have hev : ∀ᶠ n in atTop, Pn hS a b n * SpectralGap.proj hS c₁ d₁ c₂ d₂ = SpectralGap.proj hS c₁ d₁ c₂ d₂ := by
    filter_upwards [(tendsto_order.1 (δ_tendsto (a := a) (b := b))).2 _ hε] with n hn
    unfold Pn op SpectralGap.proj
    rw [← fT_mul hS (radm_t hab n).adm (adm_τ h1 h2), mul_zero]
    congr 1
    funext x
    by_cases hx : c₁ < x ∧ x < d₂
    · rw [t_one hab n (by linarith [hx.1, min_le_left (c₁ - a) (b - d₂)])
        (by linarith [hx.2, min_le_right (c₁ - a) (b - d₂)])]
      simp
    · rw [not_and_or, not_lt, not_lt] at hx
      have h0 : τ c₁ d₁ c₂ d₂ x = 0 := by
        rcases hx with hx | hx
        · simp [τ, tent_left h1 hx]
        · simp [τ, tent_right h2 hx]
      rw [h0, mul_zero]
  ext ψ
  rw [mul_apply]
  refine tendsto_nhds_unique (tendsto_P hS hab _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hev] with n hn
  rw [← mul_apply, hn]

/-- **Monotonicity**: `(a, b) ⊆ (c, d)` gives `1_{(c,d)}(T) 1_{(a,b)}(T) = 1_{(a,b)}(T)`. -/
theorem P_mono {c d : ℝ} (hab : a < b) (hcd : c < d) (hca : c ≤ a) (hbd : b ≤ d) :
    P hS hcd * P hS hab = P hS hab := by
  have hn : ∀ n, P hS hcd * Pn hS a b n = Pn hS a b n := fun n => by
    have hs := δ_succ_lt hab n
    have hp := δ_pos hab (n + 1)
    exact P_absorb hS hcd (by linarith) (by linarith) (by linarith) (by linarith)
  ext ψ
  rw [mul_apply]
  refine tendsto_nhds_unique ((P hS hcd).continuous.tendsto _ |>.comp (tendsto_P hS hab ψ)) ?_
  refine (tendsto_P hS hab ψ).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← mul_apply, hn]

/-- **Orthogonality**: disjoint intervals give orthogonal projections,
`b ≤ c ⟹ 1_{(a,b)}(T) 1_{(c,d)}(T) = 0`. -/
theorem P_disjoint {c d : ℝ} (hab : a < b) (hcd : c < d) (hbc : b ≤ c) :
    P hS hab * P hS hcd = 0 := by
  have h0 : ∀ n m, Pn hS a b n * Pn hS c d m = 0 := fun n m => by
    unfold Pn
    rw [← op_mul hS (radm_t hab n) (radm_t hcd m), ← op_zero hS]
    congr 1
    funext x
    by_cases hx : x ∈ Ioo a b
    · rw [t_out hcd m (fun h => by linarith [hx.2, h.1]), mul_zero]
    · rw [t_out hab n hx, zero_mul]
  have h1 : ∀ n ψ, Pn hS a b n (P hS hcd ψ) = 0 := fun n ψ => by
    refine tendsto_nhds_unique ((Pn hS a b n).continuous.tendsto _ |>.comp (tendsto_P hS hcd ψ)) ?_
    refine tendsto_const_nhds.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [← mul_apply, h0]; rfl
  ext ψ
  rw [mul_apply]
  refine tendsto_nhds_unique (tendsto_P hS hab _) ?_
  simp [h1]

/-- **Born rule** for an energy measurement: the probability `⟨Pψ, ψ⟩` of finding the
observable `T` in `(a, b)` equals `‖Pψ‖²` and lies in `[0, ‖ψ‖²]`. -/
theorem born (hab : a < b) (ψ : H) :
    RCLike.re ⟪P hS hab ψ, ψ⟫ = ‖P hS hab ψ‖ ^ 2 ∧ 0 ≤ ‖P hS hab ψ‖ ^ 2 ∧
      ‖P hS hab ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have e : RCLike.re ⟪P hS hab ψ, ψ⟫ = ‖P hS hab ψ‖ ^ 2 := by
    have hi : P hS hab (P hS hab ψ) = P hS hab ψ := by
      rw [← mul_apply, (P_idem hS hab).eq]
    rw [@norm_sq_eq_inner ℂ, ← P_symm, hi]
  refine ⟨e, by positivity, ?_⟩
  have hle : ‖P hS hab ψ‖ ^ 2 ≤ ‖P hS hab ψ‖ * ‖ψ‖ := by
    rw [← e]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hy := norm_nonneg ψ
  have : ‖P hS hab ψ‖ ≤ ‖ψ‖ := by nlinarith
  gcongr

/-- `‖Pψ‖ ≤ ‖ψ‖`. -/
theorem norm_P_apply_le (hab : a < b) (ψ : H) : ‖P hS hab ψ‖ ≤ ‖ψ‖ :=
  le_of_pow_le_pow_left two_ne_zero (norm_nonneg _) (born hS hab ψ).2.2

/-- `(a, b) ⊆ (c, d)` also gives `1_{(a,b)}(T) 1_{(c,d)}(T) = 1_{(a,b)}(T)`. -/
theorem P_mono' {c d : ℝ} (hab : a < b) (hcd : c < d) (hca : c ≤ a) (hbd : b ≤ d) :
    P hS hab * P hS hcd = P hS hab := by
  ext ψ
  refine ext_inner_right ℂ fun φ => ?_
  rw [mul_apply, P_symm, P_symm, ← mul_apply, P_mono hS hab hcd hca hbd]
  exact (P_symm hS hab ψ φ).symm

/-- **Continuity from below** (σ-additivity along exhausting intervals): if `(aₖ, bₖ) ⊆ (a, b)`
with `aₖ → a`, `bₖ → b`, then `1_{(aₖ,bₖ)}(T) → 1_{(a,b)}(T)` strongly. -/
theorem P_tendsto (hab : a < b) {ak bk : ℕ → ℝ} (hk : ∀ k, ak k < bk k)
    (ha : ∀ k, a ≤ ak k) (hb : ∀ k, bk k ≤ b)
    (hla : Tendsto ak atTop (𝓝 a)) (hlb : Tendsto bk atTop (𝓝 b)) (ψ : H) :
    Tendsto (fun k => P hS (hk k) ψ) atTop (𝓝 (P hS hab ψ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_P hS hab ψ).eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
  rw [dist_eq_norm] at hn
  have hs := δ_succ_lt hab n
  have hp := δ_pos hab (n + 1)
  have hev : ∀ᶠ k in atTop, ak k < a + δ a b (n + 1) ∧ b - δ a b (n + 1) < bk k :=
    ((tendsto_order.1 hla).2 _ (by linarith)).and ((tendsto_order.1 hlb).1 _ (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨K, fun k hkK => ?_⟩
  obtain ⟨h1, h2⟩ := hK k hkK
  have habs : P hS (hk k) (Pn hS a b n ψ) = Pn hS a b n ψ := by
    rw [← mul_apply]
    exact congrArg (fun A : H →L[ℂ] H => A ψ)
      (P_absorb hS (hk k) (by linarith) (by linarith) h1 h2)
  have hfix : P hS (hk k) ψ = P hS (hk k) (P hS hab ψ) := by
    rw [← mul_apply, P_mono' hS (hk k) hab (ha k) (hb k)]
  rw [dist_eq_norm, hfix]
  calc ‖P hS (hk k) (P hS hab ψ) - P hS hab ψ‖
      = ‖P hS (hk k) (P hS hab ψ - Pn hS a b n ψ) + (Pn hS a b n ψ - P hS hab ψ)‖ := by
        rw [map_sub, habs]; congr 1; abel
    _ ≤ ‖P hS (hk k) (P hS hab ψ - Pn hS a b n ψ)‖ + ‖Pn hS a b n ψ - P hS hab ψ‖ :=
        norm_add_le _ _
    _ ≤ ‖P hS hab ψ - Pn hS a b n ψ‖ + ‖Pn hS a b n ψ - P hS hab ψ‖ := by
        gcongr; exact norm_P_apply_le hS (hk k) _
    _ < ε / 2 + ε / 2 := by
        rw [norm_sub_rev (P hS hab ψ)]; gcongr
    _ = ε := add_halves ε

end

end FormalPhys.SpectralInterval
