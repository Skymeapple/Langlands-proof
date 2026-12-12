import FormalPhys.TailIntegral
import FormalPhys.BunchDavies

/-!
# Existence of the Bunch–Davies mode for every `ν`

The de Sitter mode equation `v'' + (k² − (ν² − 1/4)/τ²) v = 0` becomes, with `x = −kτ` and
`c = ν² − 1/4`, `w'' + (1 − c/x²) w = 0`.  The Bunch–Davies mode is the solution that behaves
like `e^{ix}` as `x → ∞`.  Instead of the Hankel function, we construct it directly as the
solution of the Volterra equation posed at infinity,
`w(x) = e^{ix} + ∫_x^∞ sin(s − x) · c w(s)/s² ds`,
by Banach's fixed-point theorem for the weighted operator `e^{−2|c|/x}·(…)`, which is a
contraction with constant `1/2` on bounded continuous functions on `[x₀, ∞)` for every
`x₀ > 0`; the fixed points for different `x₀` agree, giving one mode on `(0, ∞)`.

* `kernel` lemmas: `V h y = ∫_y^∞ sin(s − y) h(s) ds` (`V_eq_integral`), its derivative `J h`
  and `J' = −V + h` (`hasDerivAt_V`, `hasDerivAt_J`);
* `mode_eq`, `mode_ode`: the mode `W` solves the integral equation and `W'' = (c/x² − 1) W`;
* `mode_asymp`: `W(x) − e^{ix} → 0` and `W'(x) − i e^{ix} → 0`;
* `mode_wronskian`: `W W̄' − W̄ W' = −2i` at every `x > 0`;
* `bunch_davies_exists`: **for every real `ν` and `k > 0` there is a mode `v` on `τ < 0`
  solving the mode equation, asymptotic to `e^{−ikτ}/√(2k)` as `τ → −∞` and canonically
  normalized, `v v̄' − v̄ v' = i`**; by `BunchDavies.bunch_davies_unique` it is the only one.
-/

open MeasureTheory Set Filter Topology Complex BoundedContinuousFunction

namespace FormalPhys.BunchDaviesExist

open TailIntegral

/-! ### The sine kernel -/

section kernel

noncomputable def sh (h : ℝ → ℂ) (s : ℝ) : ℂ := (Real.sin s : ℂ) * h s
noncomputable def ch (h : ℝ → ℂ) (s : ℝ) : ℂ := (Real.cos s : ℂ) * h s

/-- `V h y = cos y ∫_y^∞ sin·h − sin y ∫_y^∞ cos·h = ∫_y^∞ sin(s − y) h(s) ds`. -/
noncomputable def V (h : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.cos y : ℂ) * tail (sh h) y - (Real.sin y : ℂ) * tail (ch h) y

/-- Its derivative. -/
noncomputable def J (h : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(Real.sin y : ℂ) * tail (sh h) y - (Real.cos y : ℂ) * tail (ch h) y

variable {h h₁ h₂ : ℝ → ℂ} {b B : ℝ → ℝ} {a : ℝ}

theorem cont_sh (hc : ContinuousOn h (Ici a)) : ContinuousOn (sh h) (Ici a) :=
  (continuous_ofReal.comp Real.continuous_sin).continuousOn.mul hc

theorem cont_ch (hc : ContinuousOn h (Ici a)) : ContinuousOn (ch h) (Ici a) :=
  (continuous_ofReal.comp Real.continuous_cos).continuousOn.mul hc

theorem bnd_sh (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s) : ∀ s ∈ Ici a, ‖sh h s‖ ≤ b s := by
  intro s hs
  rw [sh, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one s)) (hb s hs)

theorem bnd_ch (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s) : ∀ s ∈ Ici a, ‖ch h s‖ ≤ b s := by
  intro s hs
  rw [ch, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one s)) (hb s hs)

theorem V_eq_integral (hc : ContinuousOn h (Ici a)) (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s)
    (hd : Dom b B a) {y : ℝ} (hy : a ≤ y) :
    V h y = ∫ s in Ioi y, (Real.sin (s - y) : ℂ) * h s := by
  have hsub : Ici y ⊆ Ici a := Ici_subset_Ici.2 hy
  have i1 := tail_integrable ((cont_sh hc).mono hsub) (fun s hs => bnd_sh hb s (hsub hs))
    (hd.mono hy)
  have i2 := tail_integrable ((cont_ch hc).mono hsub) (fun s hs => bnd_ch hb s (hsub hs))
    (hd.mono hy)
  rw [V, tail, tail, ← integral_mul_left, ← integral_mul_left,
    ← integral_sub (i1.const_mul _) (i2.const_mul _)]
  congr 1; funext s; rw [sh, ch, Real.sin_sub]; push_cast; ring

theorem norm_V_le (hc : ContinuousOn h (Ici a)) (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s)
    (hd : Dom b B a) {y : ℝ} (hy : a ≤ y) : ‖V h y‖ ≤ B y := by
  rw [V_eq_integral hc hb hd hy, ← (hd.mono hy).integral]
  refine norm_integral_le_of_norm_le (hd.mono hy).integrable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
    (hb s (le_of_lt (lt_of_le_of_lt hy hs)))

theorem norm_J_le (hc : ContinuousOn h (Ici a)) (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s)
    (hd : Dom b B a) {y : ℝ} (hy : a ≤ y) : ‖J h y‖ ≤ 2 * B y := by
  have hsub : Ici y ⊆ Ici a := Ici_subset_Ici.2 hy
  have t1 := norm_tail_le ((cont_sh hc).mono hsub) (fun s hs => bnd_sh hb s (hsub hs))
    (hd.mono hy)
  have t2 := norm_tail_le ((cont_ch hc).mono hsub) (fun s hs => bnd_ch hb s (hsub hs))
    (hd.mono hy)
  unfold J
  calc ‖-(Real.sin y : ℂ) * tail (sh h) y - (Real.cos y : ℂ) * tail (ch h) y‖
      ≤ ‖-(Real.sin y : ℂ) * tail (sh h) y‖ + ‖(Real.cos y : ℂ) * tail (ch h) y‖ :=
        norm_sub_le _ _
    _ ≤ 1 * B y + 1 * B y := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        · exact Real.abs_sin_le_one y
        · exact Real.abs_cos_le_one y
    _ = 2 * B y := by ring

theorem hasDerivAt_V (hc : ContinuousOn h (Ici a)) (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s)
    (hd : Dom b B a) {y : ℝ} (hy : a < y) : HasDerivAt (V h) (J h y) y := by
  have d1 := hasDerivAt_tail (cont_sh hc) (bnd_sh hb) hd hy
  have d2 := hasDerivAt_tail (cont_ch hc) (bnd_ch hb) hd hy
  have dc := (Real.hasDerivAt_cos y).ofReal_comp
  have ds := (Real.hasDerivAt_sin y).ofReal_comp
  have := (dc.mul d1).sub (ds.mul d2)
  convert this using 1
  simp only [J, sh, ch]; push_cast; ring

theorem hasDerivAt_J (hc : ContinuousOn h (Ici a)) (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s)
    (hd : Dom b B a) {y : ℝ} (hy : a < y) : HasDerivAt (J h) (-V h y + h y) y := by
  have d1 := hasDerivAt_tail (cont_sh hc) (bnd_sh hb) hd hy
  have d2 := hasDerivAt_tail (cont_ch hc) (bnd_ch hb) hd hy
  have dc := (Real.hasDerivAt_cos y).ofReal_comp
  have ds := (Real.hasDerivAt_sin y).ofReal_comp
  have := (ds.neg.mul d1).sub (dc.mul d2)
  have e : ((Real.sin y : ℂ)) ^ 2 + (Real.cos y : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq y
  convert this using 1
  simp only [V, sh, ch]; push_cast at e ⊢; linear_combination (-(h y)) * e

theorem tail_congr {f g : ℝ → ℂ} {y : ℝ} (hfg : ∀ s ∈ Ioi y, f s = g s) : tail f y = tail g y :=
  setIntegral_congr measurableSet_Ioi hfg

theorem V_congr {y : ℝ} (h12 : ∀ s ∈ Ioi y, h₁ s = h₂ s) : V h₁ y = V h₂ y := by
  unfold V
  rw [tail_congr (f := sh h₁) (g := sh h₂) (fun s hs => by rw [sh, sh, h12 s hs]),
    tail_congr (f := ch h₁) (g := ch h₂) (fun s hs => by rw [ch, ch, h12 s hs])]

theorem J_congr {y : ℝ} (h12 : ∀ s ∈ Ioi y, h₁ s = h₂ s) : J h₁ y = J h₂ y := by
  unfold J
  rw [tail_congr (f := sh h₁) (g := sh h₂) (fun s hs => by rw [sh, sh, h12 s hs]),
    tail_congr (f := ch h₁) (g := ch h₂) (fun s hs => by rw [ch, ch, h12 s hs])]

theorem V_sub {b₁ B₁ b₂ B₂ : ℝ → ℝ} (hc₁ : ContinuousOn h₁ (Ici a))
    (hb₁ : ∀ s ∈ Ici a, ‖h₁ s‖ ≤ b₁ s) (hd₁ : Dom b₁ B₁ a) (hc₂ : ContinuousOn h₂ (Ici a))
    (hb₂ : ∀ s ∈ Ici a, ‖h₂ s‖ ≤ b₂ s) (hd₂ : Dom b₂ B₂ a) {y : ℝ} (hy : a ≤ y) :
    V (fun s => h₁ s - h₂ s) y = V h₁ y - V h₂ y := by
  have hsub : Ici y ⊆ Ici a := Ici_subset_Ici.2 hy
  have i1 := tail_integrable ((cont_sh hc₁).mono hsub) (fun s hs => bnd_sh hb₁ s (hsub hs))
    (hd₁.mono hy)
  have i2 := tail_integrable ((cont_sh hc₂).mono hsub) (fun s hs => bnd_sh hb₂ s (hsub hs))
    (hd₂.mono hy)
  have i3 := tail_integrable ((cont_ch hc₁).mono hsub) (fun s hs => bnd_ch hb₁ s (hsub hs))
    (hd₁.mono hy)
  have i4 := tail_integrable ((cont_ch hc₂).mono hsub) (fun s hs => bnd_ch hb₂ s (hsub hs))
    (hd₂.mono hy)
  have e1 : tail (sh fun s => h₁ s - h₂ s) y = tail (sh h₁) y - tail (sh h₂) y := by
    unfold tail; rw [← integral_sub i1 i2]; congr 1; funext s; simp only [sh]; ring
  have e2 : tail (ch fun s => h₁ s - h₂ s) y = tail (ch h₁) y - tail (ch h₂) y := by
    unfold tail; rw [← integral_sub i3 i4]; congr 1; funext s; simp only [ch]; ring
  unfold V; rw [e1, e2]; ring

theorem continuousOn_V (hc : ContinuousOn h (Ici a)) (hb : ∀ s ∈ Ici a, ‖h s‖ ≤ b s)
    (hd : Dom b B a) : ContinuousOn (V h) (Ici a) := by
  have t1 := continuousOn_tail (cont_sh hc) (bnd_sh hb) hd
  have t2 := continuousOn_tail (cont_ch hc) (bnd_ch hb) hd
  exact (((continuous_ofReal.comp Real.continuous_cos).continuousOn.mul t1).sub
    ((continuous_ofReal.comp Real.continuous_sin).continuousOn.mul t2))

theorem dom_const_mul {M : ℝ} (hM : 0 ≤ M) (hd : Dom b B a) :
    Dom (fun s => M * b s) (fun s => M * B s) a :=
  ⟨fun s hs => by simpa [mul_neg] using (hd.deriv s hs).const_mul M,
    fun s hs => mul_nonneg hM (hd.nonneg s hs), by simpa using hd.lim.const_mul M⟩

end kernel

/-! ### The weighted contraction on `[x₀, ∞)` -/

section construction

variable (c : ℝ)

/-- The weight `e^{−2|c|/x}`. -/
noncomputable def ω (x : ℝ) : ℝ := Real.exp (-(2 * |c| / x))

theorem ω_pos (x : ℝ) : 0 < ω c x := Real.exp_pos _

theorem ω_le_one {x : ℝ} (hx : 0 < x) : ω c x ≤ 1 := by
  unfold ω; rw [Real.exp_le_one_iff, neg_nonpos]; positivity

theorem ω_mul_exp (x : ℝ) : ω c x * Real.exp (2 * |c| / x) = 1 := by
  unfold ω; rw [← Real.exp_add]; simp

theorem continuousOn_ω {x₀ : ℝ} (hx₀ : 0 < x₀) : ContinuousOn (ω c) (Ici x₀) :=
  Real.continuous_exp.comp_continuousOn ((continuousOn_const.div continuousOn_id
    (fun s hs => (lt_of_lt_of_le hx₀ hs).ne')).neg)

variable {x₀ : ℝ}

/-- Extension of a function on `[x₀, ∞)` to `ℝ`, constant below `x₀`. -/
noncomputable def ext (g : Ici x₀ →ᵇ ℂ) (s : ℝ) : ℂ := g ⟨max s x₀, le_max_right _ _⟩

theorem continuous_ext (g : Ici x₀ →ᵇ ℂ) : Continuous (ext g) :=
  g.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

theorem ext_of_le (g : Ici x₀ →ᵇ ℂ) {s : ℝ} (hs : x₀ ≤ s) : ext g s = g ⟨s, hs⟩ := by
  simp only [ext, max_eq_left hs]

/-- The source term `c · g(s)/(ω(s) s²)`. -/
noncomputable def hf (g : Ici x₀ →ᵇ ℂ) (s : ℝ) : ℂ := c * ext g s / ((ω c s : ℂ) * (s : ℂ) ^ 2)

theorem continuousOn_hf (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) : ContinuousOn (hf c g) (Ici x₀) := by
  refine (continuousOn_const.mul (continuous_ext g).continuousOn).div
    ((continuous_ofReal.comp_continuousOn (continuousOn_ω c hx₀)).mul
      ((continuous_ofReal.comp_continuousOn continuousOn_id).pow 2)) ?_
  intro s hs
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hx₀ hs).ne'
  have hw : (ω c s : ℂ) ≠ 0 := by exact_mod_cast (ω_pos c s).ne'
  exact mul_ne_zero hw (pow_ne_zero 2 hs0)

theorem norm_hf_le (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) :
    ∀ s ∈ Ici x₀, ‖hf c g s‖ ≤ ‖g‖ * (|c| * Real.exp (2 * |c| / s) / s ^ 2) := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le hx₀ hs
  have hw := ω_pos c s
  have he := ω_mul_exp c s
  have hg : ‖ext g s‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  rw [hf, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw,
    abs_of_pos hs0, div_le_iff₀ (by positivity)]
  have hE : Real.exp (2 * |c| / s) * ω c s = 1 := by rw [mul_comm]; exact he
  calc |c| * ‖ext g s‖ ≤ |c| * ‖g‖ := mul_le_mul_of_nonneg_left hg (abs_nonneg c)
    _ = ‖g‖ * (|c| * Real.exp (2 * |c| / s) / s ^ 2) * (ω c s * s ^ 2) := by
        rw [show ‖g‖ * (|c| * Real.exp (2 * |c| / s) / s ^ 2) * (ω c s * s ^ 2) =
          |c| * ‖g‖ * (ω c s * Real.exp (2 * |c| / s)) by field_simp; ring, he, mul_one]

theorem dom_hf (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) :
    Dom (fun s => ‖g‖ * (|c| * Real.exp (2 * |c| / s) / s ^ 2))
      (fun s => ‖g‖ * ((Real.exp (2 * |c| / s) - 1) / 2)) x₀ :=
  dom_const_mul (norm_nonneg g) (exp_inv_dom (abs_nonneg c) hx₀)

/-- The weighted operator before packaging. -/
noncomputable def Sraw (g : Ici x₀ →ᵇ ℂ) (x : ℝ) : ℂ :=
  (ω c x : ℂ) * (cexp (x * I) + V (hf c g) x)

theorem norm_weighted_V_le (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) {x : ℝ} (hx : x₀ ≤ x) :
    ω c x * ‖V (hf c g) x‖ ≤ ‖g‖ / 2 := by
  have hV := norm_V_le (continuousOn_hf c hx₀ g) (norm_hf_le c hx₀ g) (dom_hf c hx₀ g) hx
  have hw := ω_pos c x
  have he := ω_mul_exp c x
  have hw1 := ω_le_one c (lt_of_lt_of_le hx₀ hx)
  calc ω c x * ‖V (hf c g) x‖ ≤ ω c x * (‖g‖ * ((Real.exp (2 * |c| / x) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hV hw.le
    _ = ‖g‖ * (1 - ω c x) / 2 := by linear_combination (‖g‖ / 2) * he
    _ ≤ ‖g‖ / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith [norm_nonneg g]

theorem norm_Sraw_le (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) {x : ℝ} (hx : x₀ ≤ x) :
    ‖Sraw c g x‖ ≤ 1 + ‖g‖ := by
  have h1 := norm_weighted_V_le c hx₀ g hx
  have hw := ω_pos c x
  have hw1 := ω_le_one c (lt_of_lt_of_le hx₀ hx)
  rw [Sraw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
  calc ω c x * ‖cexp (x * I) + V (hf c g) x‖ ≤ ω c x * (1 + ‖V (hf c g) x‖) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I]
    _ ≤ 1 + ‖g‖ := by nlinarith [norm_nonneg g, norm_nonneg (V (hf c g) x)]

theorem continuousOn_Sraw (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) :
    ContinuousOn (Sraw c g) (Ici x₀) :=
  (continuous_ofReal.comp_continuousOn (continuousOn_ω c hx₀)).mul
    (((continuous_ofReal.mul continuous_const).cexp).continuousOn.add
      (continuousOn_V (continuousOn_hf c hx₀ g) (norm_hf_le c hx₀ g) (dom_hf c hx₀ g)))

/-- The weighted Volterra operator on `BCF([x₀, ∞), ℂ)`. -/
noncomputable def S (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) : Ici x₀ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Sraw c g x, (continuousOn_iff_continuous_restrict.1 (continuousOn_Sraw c hx₀ g))⟩
    (2 * (1 + ‖g‖)) (fun x y => by
      refine (dist_le_norm_add_norm _ _).trans ?_
      have := norm_Sraw_le c hx₀ g x.2
      have := norm_Sraw_le c hx₀ g y.2
      simp only [ContinuousMap.coe_mk]; linarith)

theorem S_apply (hx₀ : 0 < x₀) (g : Ici x₀ →ᵇ ℂ) (x : Ici x₀) : S c hx₀ g x = Sraw c g x := rfl

theorem hf_sub (g₁ g₂ : Ici x₀ →ᵇ ℂ) (s : ℝ) : hf c (g₁ - g₂) s = hf c g₁ s - hf c g₂ s := by
  simp only [hf, ext, BoundedContinuousFunction.coe_sub, Pi.sub_apply]; ring

theorem S_contracting (hx₀ : 0 < x₀) : ContractingWith (1 / 2) (S c hx₀) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [S_apply, S_apply, dist_eq_norm, Sraw, Sraw, ← mul_sub,
    add_sub_add_left_eq_sub, ← V_sub (continuousOn_hf c hx₀ g₁) (norm_hf_le c hx₀ g₁)
      (dom_hf c hx₀ g₁) (continuousOn_hf c hx₀ g₂) (norm_hf_le c hx₀ g₂) (dom_hf c hx₀ g₂) x.2]
  have e : (fun s => hf c g₁ s - hf c g₂ s) = hf c (g₁ - g₂) := by
    funext s; rw [hf_sub]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ω_pos c x),
    dist_eq_norm]
  have := norm_weighted_V_le c hx₀ (g₁ - g₂) x.2
  push_cast
  linarith

/-- The fixed point. -/
noncomputable def gfix (hx₀ : 0 < x₀) : Ici x₀ →ᵇ ℂ :=
  ContractingWith.fixedPoint (S c hx₀) (S_contracting c hx₀)

/-- The mode on `[x₀, ∞)`. -/
noncomputable def wl (hx₀ : 0 < x₀) (x : ℝ) : ℂ := ext (gfix c hx₀) x / (ω c x : ℂ)

theorem hf_gfix (hx₀ : 0 < x₀) (s : ℝ) :
    hf c (gfix c hx₀) s = c * wl c hx₀ s / (s : ℂ) ^ 2 := by
  have hw : (ω c s : ℂ) ≠ 0 := by exact_mod_cast (ω_pos c s).ne'
  simp only [hf, wl]; field_simp

theorem wl_eq (hx₀ : 0 < x₀) {x : ℝ} (hx : x₀ ≤ x) :
    wl c hx₀ x = cexp (x * I) + V (hf c (gfix c hx₀)) x := by
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := S c hx₀) (S_contracting c hx₀)
  have h1 : gfix c hx₀ ⟨x, hx⟩ = Sraw c (gfix c hx₀) x := by
    have := congrArg (fun g => g ⟨x, hx⟩) hfix
    simp only at this
    rw [S_apply] at this
    exact this.symm
  have hw : (ω c x : ℂ) ≠ 0 := by exact_mod_cast (ω_pos c x).ne'
  rw [wl, ext_of_le _ hx, h1, Sraw]; field_simp

theorem continuousOn_wl (hx₀ : 0 < x₀) : ContinuousOn (wl c hx₀) (Ici x₀) :=
  (continuous_ext _).continuousOn.div (continuous_ofReal.comp_continuousOn (continuousOn_ω c hx₀))
    (fun s _ => by exact_mod_cast (ω_pos c s).ne')

theorem norm_wl_le (hx₀ : 0 < x₀) {x : ℝ} (hx : x₀ ≤ x) :
    ‖wl c hx₀ x‖ ≤ ‖gfix c hx₀‖ * Real.exp (2 * |c| / x₀) := by
  have hw := ω_pos c x
  have he := ω_mul_exp c x
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  rw [wl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, div_le_iff₀ hw]
  have h1 : Real.exp (2 * |c| / x) ≤ Real.exp (2 * |c| / x₀) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_left (by positivity) hx₀ hx
  calc ‖ext (gfix c hx₀) x‖ ≤ ‖gfix c hx₀‖ := (gfix c hx₀).norm_coe_le_norm _
    _ = ‖gfix c hx₀‖ * Real.exp (2 * |c| / x) * ω c x := by
        rw [mul_assoc, mul_comm (Real.exp _), he, mul_one]
    _ ≤ ‖gfix c hx₀‖ * Real.exp (2 * |c| / x₀) * ω c x := by gcongr

/-- The fixed points for `x₀' ≤ x₀` agree on `[x₀, ∞)`. -/
theorem wl_consistent {x₁ : ℝ} (hx₁ : 0 < x₁) (hx₀ : 0 < x₀) (h10 : x₁ ≤ x₀) {y : ℝ}
    (hy : x₀ ≤ y) : wl c hx₁ y = wl c hx₀ y := by
  let ι : C(Ici x₀, Ici x₁) := ⟨fun x => ⟨x.1, le_trans h10 x.2⟩, by fun_prop⟩
  let r : Ici x₀ →ᵇ ℂ := (gfix c hx₁).compContinuous ι
  have hr : ∀ s, x₀ ≤ s → ext r s = ext (gfix c hx₁) s := by
    intro s hs
    rw [ext_of_le _ hs, ext_of_le _ (le_trans h10 hs)]; rfl
  have hfixr : Function.IsFixedPt (S c hx₀) r := by
    ext x
    rw [S_apply]
    have hx1 : x₁ ≤ x.1 := le_trans h10 x.2
    have hV : V (hf c r) x = V (hf c (gfix c hx₁)) x := by
      apply V_congr
      intro s hs
      simp only [hf]; rw [hr s (le_trans x.2 (le_of_lt hs))]
    have hfix := ContractingWith.fixedPoint_isFixedPt (f := S c hx₁) (S_contracting c hx₁)
    have h1 := congrArg (fun g => g ⟨x.1, hx1⟩) hfix
    simp only at h1
    rw [S_apply] at h1
    rw [Sraw, hV]
    exact h1
  have hu := ContractingWith.fixedPoint_unique (S_contracting c hx₀) hfixr
  have : ext (gfix c hx₀) y = ext (gfix c hx₁) y := by
    rw [← hr y hy, hu]; rfl
  simp only [wl, this]

/-- **The Bunch–Davies mode in `x = −kτ`.** -/
noncomputable def W (x : ℝ) : ℂ := if hx : 0 < x then wl c hx x else 0

theorem W_eq_wl (hx₀ : 0 < x₀) {y : ℝ} (hy : x₀ ≤ y) : W c y = wl c hx₀ y := by
  have hy0 : 0 < y := lt_of_lt_of_le hx₀ hy
  rw [W, dif_pos hy0]
  exact (wl_consistent c hx₀ hy0 hy le_rfl).symm

/-- `c W(s)/s²`. -/
noncomputable def hW (s : ℝ) : ℂ := c * W c s / (s : ℂ) ^ 2

theorem continuousOn_W (hx₀ : 0 < x₀) : ContinuousOn (W c) (Ici x₀) :=
  (continuousOn_wl c hx₀).congr (fun y hy => W_eq_wl c hx₀ hy)

theorem bound_W (hx₀ : 0 < x₀) : ∃ M, 0 ≤ M ∧ ∀ y ∈ Ici x₀, ‖W c y‖ ≤ M :=
  ⟨‖gfix c hx₀‖ * Real.exp (2 * |c| / x₀), by positivity, fun y hy => by rw [W_eq_wl c hx₀ hy]; exact norm_wl_le c hx₀ hy⟩

theorem W_eq {y : ℝ} (hy : 0 < y) : W c y = cexp (y * I) + V (hW c) y := by
  rw [W_eq_wl c hy le_rfl, wl_eq c hy le_rfl]
  congr 1
  apply V_congr
  intro s hs
  rw [hf_gfix, hW, W_eq_wl c hy (le_of_lt hs)]

end construction

/-! ### The mode equation, asymptotics and normalization -/

section analysis

variable (c : ℝ) {x₀ : ℝ}

theorem continuousOn_hW (hx₀ : 0 < x₀) : ContinuousOn (hW c) (Ici x₀) :=
  (continuousOn_const.mul (continuousOn_W c hx₀)).div
    ((continuous_ofReal.comp_continuousOn continuousOn_id).pow 2)
    (fun s hs => pow_ne_zero 2 (by exact_mod_cast (lt_of_lt_of_le hx₀ hs).ne'))

theorem bound_hW (hx₀ : 0 < x₀) {M : ℝ} (hM : ∀ y ∈ Ici x₀, ‖W c y‖ ≤ M) :
    ∀ s ∈ Ici x₀, ‖hW c s‖ ≤ |c| * M / s ^ 2 := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le hx₀ hs
  rw [hW, norm_div, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hs0]
  gcongr
  exact hM s hs

/-- `W'`. -/
noncomputable def W' (y : ℝ) : ℂ := I * cexp (y * I) + J (hW c) y

theorem hasDerivAt_expI (y : ℝ) : HasDerivAt (fun y : ℝ => cexp (y * I)) (I * cexp (y * I)) y := by
  have := (((hasDerivAt_id (y : ℂ)).mul_const I).cexp).comp_ofReal
  convert this using 1; simp; ring

theorem hasDerivAt_W {y : ℝ} (hy : 0 < y) : HasDerivAt (W c) (W' c y) y := by
  obtain ⟨M, hM0, hM⟩ := bound_W c (half_pos hy)
  have hV := hasDerivAt_V (continuousOn_hW c (half_pos hy)) (bound_hW c (half_pos hy) hM)
    (inv_sq_dom (mul_nonneg (abs_nonneg c) hM0) (half_pos hy)) (half_lt_self hy)
  refine ((hasDerivAt_expI y).add hV).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz using W_eq c hz

theorem hasDerivAt_W' {y : ℝ} (hy : 0 < y) :
    HasDerivAt (W' c) (((c : ℂ) / (y : ℂ) ^ 2 - 1) * W c y) y := by
  obtain ⟨M, hM0, hM⟩ := bound_W c (half_pos hy)
  have hJ := hasDerivAt_J (continuousOn_hW c (half_pos hy)) (bound_hW c (half_pos hy) hM)
    (inv_sq_dom (mul_nonneg (abs_nonneg c) hM0) (half_pos hy)) (half_lt_self hy)
  have := ((hasDerivAt_expI y).const_mul I).add hJ
  convert this using 1
  have e := W_eq c hy
  simp only [hW]
  linear_combination (-1 : ℂ) * e - cexp (y * I) * Complex.I_sq

/-- The tail bounds `‖W − e^{ix}‖, ‖W' − i e^{ix}‖ ≤ C/x` on `[1, ∞)`. -/
theorem tail_bounds : ∃ C, 0 ≤ C ∧ ∀ y, 1 ≤ y →
    ‖W c y - cexp (y * I)‖ ≤ C / y ∧ ‖W' c y - I * cexp (y * I)‖ ≤ C / y := by
  obtain ⟨M, hM0, hM⟩ := bound_W c one_pos
  have hd := inv_sq_dom (mul_nonneg (abs_nonneg c) hM0) one_pos
  refine ⟨2 * (|c| * M), by positivity, fun y hy => ⟨?_, ?_⟩⟩
  · rw [W_eq c (lt_of_lt_of_le one_pos hy), add_sub_cancel_left]
    refine (norm_V_le (continuousOn_hW c one_pos) (bound_hW c one_pos hM) hd hy).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (abs_nonneg c) hM0]) (by linarith)
  · rw [W', add_sub_cancel_left]
    refine (norm_J_le (continuousOn_hW c one_pos) (bound_hW c one_pos hM) hd hy).trans ?_
    exact le_of_eq (by ring)

theorem tendsto_W : Tendsto (fun y => W c y - cexp (y * I)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := tail_bounds c
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul C)
  filter_upwards [eventually_ge_atTop 1] with y hy
  simpa [div_eq_mul_inv] using (hb y hy).1

theorem tendsto_W' : Tendsto (fun y => W' c y - I * cexp (y * I)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := tail_bounds c
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul C)
  filter_upwards [eventually_ge_atTop 1] with y hy
  simpa [div_eq_mul_inv] using (hb y hy).2

/-- The Wronskian form `W W̄' − W̄ W'`. -/
noncomputable def F (y : ℝ) : ℂ := W c y * star (W' c y) - star (W c y) * W' c y

theorem hasDerivAt_F {y : ℝ} (hy : 0 < y) : HasDerivAt (F c) 0 y := by
  have h1 := hasDerivAt_W c hy
  have h2 := hasDerivAt_W' c hy
  have := (h1.mul h2.star).sub (h1.star.mul h2)
  convert this using 1
  simp only [star_mul', star_sub, star_div', star_pow, Complex.star_def, conj_ofReal, map_one]
  ring

theorem wr_bound (e d₁ d₂ : ℂ) (he : ‖e‖ = 1) {t : ℝ} (h1 : ‖d₁‖ ≤ t) (h2 : ‖d₂‖ ≤ t) :
    ‖(e + d₁) * star (I * e + d₂) - star (e + d₁) * (I * e + d₂) + 2 * I‖ ≤ 4 * t + 2 * t ^ 2 := by
  have hee : e * star e = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  have ht : 0 ≤ t := le_trans (norm_nonneg _) h1
  have e1 : (e + d₁) * star (I * e + d₂) - star (e + d₁) * (I * e + d₂) + 2 * I =
      e * star d₂ + (-I) * d₁ * star e + d₁ * star d₂ + (-(star e * d₂)) +
        (-I) * star d₁ * e + (-(star d₁ * d₂)) := by
    simp only [star_add, star_mul', Complex.star_def, conj_I]
    simp only [← Complex.star_def]
    linear_combination (-2 * I) * hee
  rw [e1]
  have hse : ‖star e‖ = 1 := by rw [norm_star, he]
  have nI : ‖-I‖ = 1 := by simp
  calc _ ≤ ‖e * star d₂‖ + ‖(-I) * d₁ * star e‖ + ‖d₁ * star d₂‖ + ‖-(star e * d₂)‖ +
        ‖(-I) * star d₁ * e‖ + ‖-(star d₁ * d₂)‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        refine (norm_add_le _ _).trans ?_; gcongr
        exact norm_add_le _ _
    _ = ‖d₂‖ + ‖d₁‖ + ‖d₁‖ * ‖d₂‖ + ‖d₂‖ + ‖d₁‖ + ‖d₁‖ * ‖d₂‖ := by
        simp only [norm_mul, norm_neg, norm_star, he, hse, nI]; ring
    _ ≤ t + t + t * t + t + t + t * t := by gcongr
    _ = 4 * t + 2 * t ^ 2 := by ring

theorem F_eq {y : ℝ} (hy : 0 < y) : F c y = -2 * I := by
  obtain ⟨C, hC, hb⟩ := tail_bounds c
  have hconst : ∀ z, y ≤ z → F c z = F c y := by
    intro z hz
    have := constant_of_has_deriv_right_zero (f := F c) (a := y) (b := z)
      (fun x hx => (hasDerivAt_F c (lt_of_lt_of_le hy hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hasDerivAt_F c (lt_of_lt_of_le hy hx.1)).hasDerivWithinAt) z ⟨hz, le_rfl⟩
    exact this
  have hle : ∀ z, max y 1 ≤ z → ‖F c y + 2 * I‖ ≤ 4 * (C / z) + 2 * (C / z) ^ 2 := by
    intro z hz
    have hz1 : 1 ≤ z := le_trans (le_max_right _ _) hz
    rw [← hconst z (le_trans (le_max_left _ _) hz)]
    obtain ⟨b1, b2⟩ := hb z hz1
    have := wr_bound (cexp (z * I)) (W c z - cexp (z * I)) (W' c z - I * cexp (z * I))
      (Complex.norm_exp_ofReal_mul_I z) b1 b2
    simp only [add_sub_cancel] at this
    exact this
  have ht : Tendsto (fun z : ℝ => 4 * (C / z) + 2 * (C / z) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => C / z) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C
    simpa using (h0.const_mul 4).add ((h0.pow 2).const_mul 2)
  have : ‖F c y + 2 * I‖ ≤ 0 :=
    ge_of_tendsto ht (by filter_upwards [eventually_ge_atTop (max y 1)] with z hz using hle z hz)
  have h0 : F c y + 2 * I = 0 := norm_le_zero_iff.1 this
  linear_combination h0

end analysis

/-! ### Back to conformal time -/

/-- **Existence of the Bunch–Davies mode for every `ν`.**  For `k > 0` there is a mode `v` on
`τ < 0` with derivative `v'`, solving `v'' = −(k² − (ν² − 1/4)/τ²) v`, asymptotic to
`e^{−ikτ}/√(2k)` as `τ → −∞`, and canonically normalized: `v v̄' − v̄ v' = i`. -/
theorem bunch_davies_exists (ν : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ v v' : ℝ → ℂ,
      (∀ τ < 0, HasDerivAt v (v' τ) τ ∧
        HasDerivAt v' (-((k : ℂ) ^ 2 - ((ν ^ 2 - 1 / 4 : ℝ) : ℂ) / (τ : ℂ) ^ 2) * v τ) τ) ∧
      Tendsto (fun τ => v τ - BunchDavies.pw k τ / (Real.sqrt (2 * k) : ℂ)) atBot (𝓝 0) ∧
      ∀ τ < 0, ModeNormalization.form (v τ) (v' τ) = I := by
  set c : ℝ := ν ^ 2 - 1 / 4
  set q : ℂ := (Real.sqrt (2 * k) : ℂ)
  have hq : q ≠ 0 := by
    simp only [q, ne_eq, ofReal_eq_zero]; exact (Real.sqrt_pos.2 (by linarith)).ne'
  have hqq : q * q = 2 * k := by
    simp only [q]; rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hsq : star q = q := by simp [q, Complex.star_def]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun τ => W c (-k * τ) / q, fun τ => -k * W' c (-k * τ) / q, ?_, ?_, ?_⟩
  · intro τ hτ
    have hx : 0 < -k * τ := by nlinarith
    have hlin : HasDerivAt (fun τ : ℝ => -k * τ) (-k) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-k)
    constructor
    · have := ((hasDerivAt_W c hx).scomp τ hlin).div_const q
      convert this using 1
      rw [Complex.real_smul]; push_cast; ring
    · have := (((hasDerivAt_W' c hx).scomp τ hlin).const_mul (-(k : ℂ))).div_const q
      convert this using 1
      have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne
      simp only [c]; rw [Complex.real_smul]; push_cast; field_simp; ring
  · have hlim : Tendsto (fun τ : ℝ => -k * τ) atBot atTop := by
      simpa using tendsto_neg_atBot_atTop.const_mul_atTop hk
    have := ((tendsto_W c).comp hlim).div_const q
    rw [zero_div] at this
    refine this.congr (fun τ => ?_)
    simp only [Function.comp, BunchDavies.pw]
    rw [sub_div]; congr 2; push_cast; ring_nf
  · intro τ hτ
    have hx : 0 < -k * τ := by nlinarith
    have hF := F_eq c hx
    unfold F at hF
    unfold ModeNormalization.form
    have hsq' : (starRingEnd ℂ) q = q := by rw [← Complex.star_def]; exact hsq
    simp only [Complex.star_def] at hF
    simp only [map_div₀, map_mul, map_neg, conj_ofReal, hsq']
    field_simp
    rw [show -k * τ = -(k * τ) by ring] at hF
    rw [hqq]
    linear_combination (-2 * (k : ℂ) ^ 2) * hF

end FormalPhys.BunchDaviesExist
