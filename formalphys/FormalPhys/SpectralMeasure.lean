import FormalPhys.SpectralResolution

/-!
# The scalar spectral measure

For a self-adjoint operator `T` (`SA T`) and a vector `ψ` we build the **spectral measure**
`μ_ψ`, a genuine Borel measure on `ℝ` (Mathlib's `Measure ℝ`), out of the open-interval spectral
projections `1_{(a,b)}(T)` of `SpectralInterval`:

* `μI a b = ‖1_{(a,b)}(T)ψ‖²` is monotone (`μI_mono`), additive on orthogonal pieces
  (`μI_orth`, Bessel) and subadditive on overlapping covers (`μI_subadd`, proved at the level of
  tents by positivity of the functional calculus);
* `G(λ) = sup_n ‖1_{(λ, λ+n+1)}(T)ψ‖²` is antitone and right-continuous (`G_rc`), tends to `‖ψ‖²`
  at `−∞` and to `0` at `+∞` (by the resolution of the identity), so
  `F(λ) = ‖ψ‖² − G(λ)` is a Stieltjes function (`stieltjes`);
* its Lebesgue–Stieltjes measure `μ_ψ` (`μ`) has total mass `‖ψ‖²` (`μ_univ`), is a
  probability measure for unit `ψ` (`isProbability`), and
  **`μ_ψ((a, b)) = ‖1_{(a,b)}(T)ψ‖² = ⟨1_{(a,b)}(T)ψ, ψ⟩`** (`μ_Ioo`): the Born-rule
  probability of finding `T` in `(a, b)`;
* `μ_ψ((a, b)) = 0` when `σ(T) ∩ (a, b) = ∅` (`μ_Ioo_eq_zero`), and `μ_ψ(O) = 0` for every open
  set `O` missing `σ(T)` (`μ_open_eq_zero`): the spectral measure is concentrated on the spectrum.

This is the scalar (Borel) form of the spectral theorem for unbounded self-adjoint operators.
-/

open Complex ContinuousLinearMap Filter Topology Set MeasureTheory

namespace FormalPhys.SpectralMeasure

open SAResolvent SpectralCalculus SpectralGap SpectralInterval SpectralResolution

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T) (ψ : H)

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Interval masses -/

/-- `μI a b = ‖1_{(a,b)}(T)ψ‖²` (`0` for an empty interval). -/
def μI (a b : ℝ) : ℝ := if h : a < b then ‖P hS h ψ‖ ^ 2 else 0

variable {a b : ℝ}

theorem μI_of_lt (h : a < b) : μI hS ψ a b = ‖P hS h ψ‖ ^ 2 := dif_pos h

theorem μI_nonneg (a b : ℝ) : 0 ≤ μI hS ψ a b := by
  unfold μI; split_ifs <;> positivity

theorem μI_le (a b : ℝ) : μI hS ψ a b ≤ ‖ψ‖ ^ 2 := by
  unfold μI; split_ifs with h
  · exact (born hS h ψ).2.2
  · positivity

theorem μI_mono {c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) : μI hS ψ a b ≤ μI hS ψ c d := by
  by_cases hab : a < b
  · have hcd : c < d := by linarith
    rw [μI_of_lt hS ψ hab, μI_of_lt hS ψ hcd]
    have e : P hS hab ψ = P hS hab (P hS hcd ψ) := by
      rw [← mul_apply, P_mono' hS hab hcd hca hbd]
    rw [e]
    exact pow_le_pow_left (norm_nonneg _) (norm_P_apply_le hS hab _) 2
  · rw [μI, dif_neg hab]; exact μI_nonneg hS ψ c d

/-- **Bessel**: orthogonal sub-intervals of `(a', d')`. -/
theorem μI_orth {c d a' d' : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (ha : a' ≤ a)
    (hd : d ≤ d') : μI hS ψ a b + μI hS ψ c d ≤ μI hS ψ a' d' := by
  have had : a' < d' := by linarith
  rw [μI_of_lt hS ψ hab, μI_of_lt hS ψ hcd, μI_of_lt hS ψ had]
  set φ := P hS had ψ
  have h1 : P hS hab ψ = P hS hab φ := by
    rw [← mul_apply, P_mono' hS hab had ha (by linarith)]
  have h2 : P hS hcd ψ = P hS hcd φ := by
    rw [← mul_apply, P_mono' hS hcd had (by linarith) hd]
  rw [h1, h2]
  have huv : ⟪P hS hab φ, P hS hcd φ⟫ = 0 := by
    rw [P_symm, ← mul_apply, P_disjoint hS hab hcd hbc]; simp
  have hu : RCLike.re ⟪φ, P hS hab φ⟫ = ‖P hS hab φ‖ ^ 2 := by
    rw [← P_symm]; exact (born hS hab φ).1
  have hv : RCLike.re ⟪φ, P hS hcd φ⟫ = ‖P hS hcd φ‖ ^ 2 := by
    rw [← P_symm]; exact (born hS hcd φ).1
  have h0 := sq_nonneg ‖φ - (P hS hab φ + P hS hcd φ)‖
  rw [@norm_sub_sq ℂ, @norm_add_sq ℂ, inner_add_right, map_add, huv, map_zero, hu, hv] at h0
  linarith

theorem q_tendsto (hab : a < b) : Tendsto (q hS a b ψ) atTop (𝓝 (‖P hS hab ψ‖ ^ 2)) := by
  rw [← (born hS hab ψ).1]
  exact (RCLike.continuous_re.tendsto _).comp ((tendsto_P hS hab ψ).inner tendsto_const_nhds)

theorem q_le_P (hab : a < b) (n : ℕ) : q hS a b ψ n ≤ ‖P hS hab ψ‖ ^ 2 :=
  (q_mono hS hab ψ).ge_of_tendsto (q_tendsto hS ψ hab) n

theorem radm_add {h k : ℝ → ℝ} (hh : RAdm h) (hk : RAdm k) : RAdm (fun x => h x + k x) :=
  ⟨hh.cont.add hk.cont, by simpa using hh.lim.add hk.lim⟩

/-- **Subadditivity** on an overlapping cover `(a, c) = (a, b) ∪ (b', c)`, `b' < b`. -/
theorem μI_subadd {b' c : ℝ} (hab' : a < b') (hb : b' < b) (hbc : b < c) :
    μI hS ψ a c ≤ μI hS ψ a b + μI hS ψ b' c := by
  have hab : a < b := by linarith
  have hbc' : b' < c := by linarith
  have hac : a < c := by linarith
  rw [μI_of_lt hS ψ hac, μI_of_lt hS ψ hab, μI_of_lt hS ψ hbc']
  refine le_of_tendsto' (q_tendsto hS ψ hac) fun n => ?_
  have hd := δ_pos hac (n + 1)
  have hev : ∀ᶠ N in atTop, δ a b N < δ a c (n + 1) ∧ δ b' c N < δ a c (n + 1) ∧
      δ a b N + δ b' c N < b - b' := by
    have h1 := (tendsto_order.1 (δ_tendsto (a := a) (b := b))).2 _ hd
    have h2 := (tendsto_order.1 (δ_tendsto (a := b') (b := c))).2 _ hd
    have h3 := (tendsto_order.1 ((δ_tendsto (a := a) (b := b)).add
      (δ_tendsto (a := b') (b := c)))).2 (b - b') (by rw [add_zero]; linarith)
    filter_upwards [h1, h2, h3] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := hev.exists
  have hpos : ∀ x, 0 ≤ (t a b N x + t b' c N x) - t a c n x := fun x => by
    by_cases hx : a + δ a c (n + 1) < x ∧ x < c - δ a c (n + 1)
    · by_cases hxb : x ≤ b - δ a b N
      · rw [t_one hab N (by linarith [hx.1]) hxb]
        linarith [t_nonneg (a := b') (b := c) N x, t_le_one (a := a) (b := c) n x]
      · push_neg at hxb
        rw [t_one hbc' N (by linarith) (by linarith [hx.2])]
        linarith [t_nonneg (a := a) (b := b) N x, t_le_one (a := a) (b := c) n x]
    · rw [not_and_or, not_lt, not_lt] at hx
      rw [t_zero hac n hx]
      linarith [t_nonneg (a := a) (b := b) N x, t_nonneg (a := b') (b := c) N x]
  have hsum := radm_add (radm_t hab N) (radm_t hbc' N)
  have hp := op_nonneg hS (hsum.sub (radm_t hac n)) hpos ψ
  rw [op_sub hS hsum (radm_t hac n), op_add hS (radm_t hab N) (radm_t hbc' N), sub_apply,
    add_apply, inner_sub_left, inner_add_left, map_sub, map_add] at hp
  have h1 := q_le_P hS ψ hab N
  have h2 := q_le_P hS ψ hbc' N
  unfold q Pn at h1 h2
  unfold q Pn
  linarith

/-! ### The distribution function -/

/-- `G(λ) = sup_n ‖1_{(λ, λ+n+1)}(T)ψ‖²`, the mass of `(λ, ∞)`. -/
def G (l : ℝ) : ℝ := ⨆ n : ℕ, μI hS ψ l (l + n + 1)

theorem G_bdd (l : ℝ) : BddAbove (range fun n : ℕ => μI hS ψ l (l + n + 1)) :=
  ⟨‖ψ‖ ^ 2, by rintro _ ⟨n, rfl⟩; exact μI_le hS ψ _ _⟩

theorem le_G (l b : ℝ) : μI hS ψ l b ≤ G hS ψ l := by
  obtain ⟨n, hn⟩ := exists_nat_ge (b - l)
  exact (μI_mono hS ψ le_rfl (by linarith)).trans (le_ciSup (G_bdd hS ψ l) n)

theorem G_le (l : ℝ) : G hS ψ l ≤ ‖ψ‖ ^ 2 := ciSup_le fun _ => μI_le hS ψ _ _

theorem G_nonneg (l : ℝ) : 0 ≤ G hS ψ l := (μI_nonneg hS ψ l l).trans (le_G hS ψ l l)

theorem G_anti {l l' : ℝ} (h : l ≤ l') : G hS ψ l' ≤ G hS ψ l :=
  ciSup_le fun _ => (μI_mono hS ψ h le_rfl).trans (le_G hS ψ l _)

/-- `μ(a, b) + G(b) ≤ G(a)`. -/
theorem split_le (hab : a < b) : μI hS ψ a b + G hS ψ b ≤ G hS ψ a := by
  have : G hS ψ b ≤ G hS ψ a - μI hS ψ a b := ciSup_le fun n => by
    have h1 := μI_orth hS ψ hab le_rfl (by linarith : b < b + n + 1) le_rfl le_rfl
    have h2 := le_G hS ψ a (b + n + 1)
    linarith
  linarith

/-- `G(a) ≤ μ(a, b) + G(b')` for `a < b' < b`. -/
theorem le_split {b' : ℝ} (hab' : a < b') (hb : b' < b) :
    G hS ψ a ≤ μI hS ψ a b + G hS ψ b' := ciSup_le fun m => by
  by_cases hc : a + m + 1 ≤ b
  · linarith [μI_mono hS ψ (le_refl a) hc, G_nonneg hS ψ b']
  · push_neg at hc
    linarith [μI_subadd hS ψ hab' hb hc, le_G hS ψ b' (a + m + 1)]

theorem tendsto_inv_add_two : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

theorem inv_add_two_pos (k : ℕ) : 0 < 1 / ((k : ℝ) + 2) := by positivity

theorem inv_add_two_le (k : ℕ) : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])

/-- **Right-continuity** of `G`. -/
theorem G_rc (l ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ l', l ≤ l' → l' < l + η → G hS ψ l - ε < G hS ψ l' := by
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show G hS ψ l - ε / 2 < G hS ψ l by linarith)
  have hlb : l < l + n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have hk : ∀ k : ℕ, l + 1 / ((k : ℝ) + 2) < l + n + 1 := fun k => by
    linarith [inv_add_two_le k, n.cast_nonneg (α := ℝ)]
  have ht := P_tendsto hS hlb hk (fun k => by linarith [inv_add_two_pos k]) (fun _ => le_rfl)
    (by simpa using tendsto_const_nhds.add tendsto_inv_add_two) tendsto_const_nhds ψ
  have ht2 := ((continuous_norm.pow 2).tendsto _).comp ht
  rw [μI_of_lt hS ψ hlb] at hn
  obtain ⟨k, hk'⟩ := (ht2.eventually (lt_mem_nhds (show ‖P hS hlb ψ‖ ^ 2 - ε / 2 <
    ‖P hS hlb ψ‖ ^ 2 by linarith))).exists
  simp only [Function.comp_apply] at hk'
  refine ⟨1 / ((k : ℝ) + 2), inv_add_two_pos k, fun l' hl hl' => ?_⟩
  have h1 : μI hS ψ (l + 1 / ((k : ℝ) + 2)) (l + n + 1) ≤ μI hS ψ l' (l' + n + 1) :=
    μI_mono hS ψ hl'.le (by linarith)
  rw [μI_of_lt hS ψ (hk k)] at h1
  linarith [le_G hS ψ l' (l' + n + 1)]

/-- `F(λ) = ‖ψ‖² − G(λ)`, the spectral distribution function. -/
def F (l : ℝ) : ℝ := ‖ψ‖ ^ 2 - G hS ψ l

theorem F_mono : Monotone (F hS ψ) := fun _ _ h => by
  unfold F; linarith [G_anti hS ψ h]

theorem F_rc (l : ℝ) : ContinuousWithinAt (F hS ψ) (Ici l) l := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := G_rc hS ψ l ε hε
  refine ⟨η, hη, fun {x} hx hd => ?_⟩
  rw [mem_Ici] at hx
  rw [Real.dist_eq, abs_lt] at hd
  have h1 := h x hx (by linarith)
  have h2 := G_anti hS ψ hx
  rw [Real.dist_eq, abs_lt]
  unfold F
  constructor <;> linarith

/-- The window masses converge to `‖ψ‖²`. -/
theorem window_tendsto :
    Tendsto (fun m : ℕ => μI hS ψ (-(3 * ((m : ℝ) + 1))) (3 * ((m : ℝ) + 1))) atTop
      (𝓝 (‖ψ‖ ^ 2)) := by
  refine (total_probability hS ψ).congr fun m => ?_
  rw [μI_of_lt hS ψ (hwin m), ← (born hS (hwin m) ψ).1]
  rfl

theorem G_atBot : Tendsto (G hS ψ) atBot (𝓝 (‖ψ‖ ^ 2)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨m, hm⟩ := ((window_tendsto hS ψ).eventually (lt_mem_nhds hc)).exists
    refine eventually_atBot.2 ⟨-(3 * ((m : ℝ) + 1)), fun l hl => ?_⟩
    exact hm.trans_le ((μI_mono hS ψ hl le_rfl).trans (le_G hS ψ l _))
  · exact Eventually.of_forall fun l => (G_le hS ψ l).trans_lt hc

theorem G_atTop : Tendsto (G hS ψ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun l => hc.trans_le (G_nonneg hS ψ l),
    fun c hc => ?_⟩
  obtain ⟨m, hm⟩ := ((window_tendsto hS ψ).eventually
    (lt_mem_nhds (show ‖ψ‖ ^ 2 - c < ‖ψ‖ ^ 2 by linarith))).exists
  refine eventually_atTop.2 ⟨3 * ((m : ℝ) + 1), fun l hl => ?_⟩
  have : G hS ψ l ≤ ‖ψ‖ ^ 2 - μI hS ψ (-(3 * ((m : ℝ) + 1))) (3 * ((m : ℝ) + 1)) :=
    ciSup_le fun n => by
      have h1 := μI_orth hS ψ (hwin m) hl (by linarith : l < l + n + 1) le_rfl le_rfl
      have h2 := μI_le hS ψ (-(3 * ((m : ℝ) + 1))) (l + n + 1)
      linarith
  linarith

/-! ### The measure -/

/-- The Stieltjes function `F`. -/
def stieltjes : StieltjesFunction := ⟨F hS ψ, F_mono hS ψ, F_rc hS ψ⟩

/-- **The spectral measure `μ_ψ`** of `T` in the state `ψ`. -/
def μ : Measure ℝ := (stieltjes hS ψ).measure

theorem F_atBot : Tendsto (stieltjes hS ψ) atBot (𝓝 0) := by
  have := tendsto_const_nhds (x := ‖ψ‖ ^ 2) |>.sub (G_atBot hS ψ)
  rw [sub_self] at this
  exact this

theorem F_atTop : Tendsto (stieltjes hS ψ) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  have := tendsto_const_nhds (x := ‖ψ‖ ^ 2) |>.sub (G_atTop hS ψ)
  rw [sub_zero] at this
  exact this

/-- **Total mass** `μ_ψ(ℝ) = ‖ψ‖²`. -/
theorem μ_univ : μ hS ψ univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [μ, StieltjesFunction.measure_univ _ (F_atBot hS ψ) (F_atTop hS ψ), sub_zero]

/-- For a unit vector, `μ_ψ` is a probability measure. -/
theorem isProbability (h : ‖ψ‖ = 1) : IsProbabilityMeasure (μ hS ψ) :=
  ⟨by rw [μ_univ, h]; simp⟩

/-- `μ_ψ((a, b]) = G(a) − G(b)`. -/
theorem μ_Ioc (a b : ℝ) : μ hS ψ (Ioc a b) = ENNReal.ofReal (G hS ψ a - G hS ψ b) := by
  rw [μ, StieltjesFunction.measure_Ioc]
  congr 1
  show F hS ψ b - F hS ψ a = _
  unfold F; ring

/-- Left-continuity of `b ↦ ‖1_{(a,b)}(T)ψ‖²`. -/
theorem μI_left (hab : a < b) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, η ≤ b - a ∧ ∀ x, b - η < x → μI hS ψ a b - ε < μI hS ψ a x := by
  set bk : ℕ → ℝ := fun k => b - (b - a) * (1 / ((k : ℝ) + 2))
  have hk : ∀ k, a < bk k := fun k => by
    have := inv_add_two_le k
    have := inv_add_two_pos k
    simp only [bk]; nlinarith
  have hlb : Tendsto bk atTop (𝓝 b) := by
    have h := tendsto_const_nhds (x := b) |>.sub (tendsto_inv_add_two.const_mul (b - a))
    rw [mul_zero, sub_zero] at h
    exact h
  have ht := P_tendsto hS hab hk (fun _ => le_rfl)
    (fun k => by simp only [bk]; nlinarith [inv_add_two_pos k]) tendsto_const_nhds hlb ψ
  have ht2 := ((continuous_norm.pow 2).tendsto _).comp ht
  obtain ⟨k, hk'⟩ := (ht2.eventually (lt_mem_nhds (show ‖P hS hab ψ‖ ^ 2 - ε <
    ‖P hS hab ψ‖ ^ 2 by linarith))).exists
  simp only [Function.comp_apply] at hk'
  have hpos := inv_add_two_pos k
  have hle := inv_add_two_le k
  refine ⟨(b - a) * (1 / ((k : ℝ) + 2)), by nlinarith, by nlinarith, fun x hx => ?_⟩
  have h1 : μI hS ψ a (bk k) ≤ μI hS ψ a x := μI_mono hS ψ le_rfl (by simp only [bk]; linarith)
  rw [μI_of_lt hS ψ (hk k)] at h1
  rw [μI_of_lt hS ψ hab]
  linarith

/-- **`μ_ψ((a, b)) = ‖1_{(a,b)}(T)ψ‖²`**: the spectral measure of an open interval is the
Born-rule probability `⟨1_{(a,b)}(T)ψ, ψ⟩`. -/
theorem μ_Ioo (hab : a < b) : μ hS ψ (Ioo a b) = ENNReal.ofReal (‖P hS hab ψ‖ ^ 2) := by
  rw [μ, StieltjesFunction.measure_Ioo]
  congr 1
  have hlim : Tendsto (F hS ψ) (𝓝[<] b) (𝓝 (F hS ψ a + μI hS ψ a b)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hηb, h⟩ := μI_left hS ψ hab ε hε
    refine ⟨η, hη, fun {x} hx hd => ?_⟩
    rw [mem_Iio] at hx
    rw [Real.dist_eq, abs_lt] at hd
    have hax : a < x := by linarith
    have h1 := split_le hS ψ hax
    have h2 := le_split hS ψ hax hx
    have h3 := h x (by linarith)
    rw [Real.dist_eq, abs_lt]
    unfold F
    constructor <;> linarith
  show Function.leftLim (F hS ψ) b - F hS ψ a = _
  rw [leftLim_eq_of_tendsto (NeBot.ne inferInstance) hlim, μI_of_lt hS ψ hab]
  ring

/-- `μ_ψ` vanishes on open intervals missing the spectrum. -/
theorem μ_Ioo_eq_zero (hab : a < b) (hspec : ∀ x ∈ spec hS, x ∉ Ioo a b) :
    μ hS ψ (Ioo a b) = 0 := by
  rw [μ_Ioo hS ψ hab, P_eq_zero hS hab hspec]
  simp

/-- **`μ_ψ` is concentrated on the spectrum**: it vanishes on every open set missing `σ(T)`. -/
theorem μ_open_eq_zero {O : Set ℝ} (hO : IsOpen O) (hspec : ∀ x ∈ spec hS, x ∉ O) :
    μ hS ψ O = 0 := by
  have hsub : O ⊆ ⋃ (pq : ℚ × ℚ) (_ : (pq.1 : ℝ) < pq.2 ∧ Ioo (pq.1 : ℝ) pq.2 ⊆ O),
      Ioo (pq.1 : ℝ) pq.2 := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine mem_iUnion₂.2 ⟨(p, q), ⟨by simp only; linarith, fun y hy => hball ?_⟩, hp2, hq1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [mem_Ioo] at hy
    constructor <;> linarith [hy.1, hy.2]
  refine measure_mono_null hsub (measure_iUnion_null fun pq => measure_iUnion_null fun h => ?_)
  exact μ_Ioo_eq_zero hS ψ h.1 fun x hx hxI => hspec x hx (h.2 hxI)

end

end FormalPhys.SpectralMeasure
