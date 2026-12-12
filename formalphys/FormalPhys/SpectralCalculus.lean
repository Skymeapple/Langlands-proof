import FormalPhys.SAResolvent

/-!
# The spectral theorem for unbounded self-adjoint operators: functional-calculus form

Let `T` be a self-adjoint operator (`SAResolvent.SA`) with resolvents `R l = (T + il)⁻¹`.

* `U = 1 − 2i R(1)` is the **Cayley transform** `(T − i)(T + i)⁻¹`; it is unitary
  (`U_unitary`), `1 − U = 2i (T + i)⁻¹` is injective (`one_sub_U_injective`), and its spectrum
  lies on the unit circle.
* `ρ(z) = −2 Im z / |1 − z|²` is the inverse Cayley map: on the circle minus `1` it is real
  with `ρ(z) = i(1 + z)/(1 − z)` (`ρ_cayley`), and `|ρ(z)| → ∞` as `z → 1` (`tendsto_ρ`).
* For `f : ℝ → ℂ` continuous with a limit `L` at `±∞` (a continuous function on the one-point
  compactification), `f(T) := cfc g U` with `g = f ∘ ρ` on the circle, `g(1) = L`
  (`fT`).  This is the **continuous functional calculus of `T`**:
  `(f h)(T) = f(T) h(T)` (`fT_mul`), `(f + h)(T) = f(T) + h(T)` (`fT_add`),
  `f̄(T) = f(T)*` (`fT_star`), `1(T) = 1` (`fT_one`), real `f` give self-adjoint operators
  (`fT_selfAdjoint`), `‖f(T)‖ ≤ sup |f|` (`norm_fT_le`), and it is pinned to `T` by
  `(x + i)⁻¹ ↦ (T + i)⁻¹` (`fT_resolvent`) and `(x − i)/(x + i) ↦ U` (`fT_cayley`).

What remains of the spectral theorem in its projection-valued form is the extension from
continuous to bounded Borel functions (spectral measures), which Mathlib does not provide.
-/

noncomputable section

open Complex ContinuousLinearMap Filter Topology

namespace FormalPhys.SpectralCalculus

open SAResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T)

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The Cayley transform `U = (T − i)(T + i)⁻¹ = 1 − 2i (T + i)⁻¹`. -/
def U : H →L[ℂ] H := 1 - (2 * I) • R hS 1

theorem R_adj : adjoint (R hS 1) = R hS (-1) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have := R_adjoint hS (l := -1) (by norm_num) x y
  simpa using this

theorem star_U : star (U hS) = 1 + (2 * I) • R hS (-1) := by
  rw [U, star_sub, star_one, star_smul, star_eq_adjoint, R_adj]
  simp only [star_mul', Complex.star_def, map_ofNat, conj_I]
  rw [show (2 : ℂ) * -I = -(2 * I) by ring, neg_smul, sub_neg_eq_add]

theorem key (ψ : H) :
    R hS (-1) (R hS 1 ψ) = (-(I / 2)) • (R hS (-1) ψ - R hS 1 ψ) := by
  have h := resolvent_identity hS (l := -1) (m := 1) (by norm_num) (by norm_num) ψ
  rw [h]
  have h2 : (((1 - -1 : ℝ) : ℂ) * I) = 2 * I := by push_cast; ring
  rw [h2, smul_smul]
  have : -(I / 2) * (2 * I) = 1 := by ring_nf; rw [I_sq]; ring
  rw [this, one_smul]

theorem U_unitary : U hS ∈ unitary (H →L[ℂ] H) := by
  rw [unitary.mem_iff, star_U]
  have hc : ∀ ψ, R hS 1 (R hS (-1) ψ) = R hS (-1) (R hS 1 ψ) := fun ψ =>
    R_comm hS (by norm_num) (by norm_num) ψ
  constructor
  · ext ψ
    simp only [U, mul_apply, add_apply, sub_apply, one_apply, smul_apply, map_sub, map_smul]
    rw [key]
    match_scalars <;> ring_nf <;>
      simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq] <;> ring
  · ext ψ
    simp only [U, mul_apply, add_apply, sub_apply, one_apply, smul_apply, map_add, map_smul]
    rw [hc, key]
    match_scalars <;> ring_nf <;>
      simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq] <;> ring

instance : IsStarNormal (U hS) :=
  ⟨by rw [commute_iff_eq, (unitary.mem_iff.1 (U_unitary hS)).1,
    (unitary.mem_iff.1 (U_unitary hS)).2]⟩

theorem one_sub_U : (1 : H →L[ℂ] H) - U hS = (2 * I) • R hS 1 := by rw [U]; abel

theorem R_injective : Function.Injective (R hS 1) := by
  intro ψ φ h
  have h1 := T_R hS (l := 1) (by norm_num) ψ
  have h2 := T_R hS (l := 1) (by norm_num) φ
  have hp : pre hS 1 ψ = pre hS 1 φ := Subtype.ext h
  rw [← h1, ← h2, hp, h]

theorem one_sub_U_injective : Function.Injective ((1 : H →L[ℂ] H) - U hS) := by
  rw [one_sub_U]
  intro ψ φ h
  simp only [smul_apply] at h
  exact R_injective hS (smul_right_injective H (by simp : (2 * I : ℂ) ≠ 0) h)

theorem spectrum_U : spectrum ℂ (U hS) ⊆ Metric.sphere 0 1 :=
  spectrum.subset_circle_of_unitary (U_unitary hS)

/-! ### The inverse Cayley map -/

/-- `ρ(z) = −2 Im z / |1 − z|²`. -/
def ρ (z : ℂ) : ℝ := -2 * z.im / Complex.normSq (1 - z)

theorem sphere_re_im {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h : ‖z‖ = 1 := by simpa using hz
  have := Complex.normSq_eq_norm_sq z
  rw [h, Complex.normSq_apply] at this
  nlinarith

theorem normSq_one_sub {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    Complex.normSq (1 - z) = 2 * (1 - z.re) := by
  have := sphere_re_im hz
  rw [Complex.normSq_apply]; simp; nlinarith

theorem re_lt_one {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) (h1 : z ≠ 1) : z.re < 1 := by
  have h := sphere_re_im hz
  rcases lt_or_eq_of_le (show z.re ≤ 1 by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)])
    with h2 | h2
  · exact h2
  · exfalso; apply h1
    have him : z.im = 0 := by nlinarith
    exact Complex.ext (by simpa using h2) (by simpa using him)

/-- On the circle, `ρ` inverts the Cayley transform. -/
theorem ρ_cayley {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) (h1 : z ≠ 1) :
    ((ρ z : ℝ) : ℂ) = I * (1 + z) / (1 - z) := by
  have hre := re_lt_one hz h1
  have h := sphere_re_im hz
  have hd : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hn := normSq_one_sub hz
  have hpos : 0 < 1 - z.re := by linarith
  rw [eq_div_iff hd]
  apply Complex.ext
  · simp only [ρ, hn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im]
    field_simp; ring
  · simp only [ρ, hn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im]
    field_simp; nlinarith

theorem continuousAt_ρ {z : ℂ} (h1 : z ≠ 1) : ContinuousAt ρ z := by
  have hn : Complex.normSq (1 - z) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]; exact Ne.symm h1
  unfold ρ
  exact ((continuous_const.mul Complex.continuous_im).continuousAt).div
    ((Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).continuousAt) hn

/-- `|ρ(z)| → ∞` as `z → 1` along the circle. -/
theorem tendsto_ρ :
    Tendsto ρ (𝓝[Metric.sphere (0 : ℂ) 1 \ {1}] 1) (Filter.cocompact ℝ) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop 0
  rw [tendsto_atTop]
  intro M
  have hM : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min (1 / max M 1) (1 / 2), by positivity, fun z hz hzs => ?_⟩
  obtain ⟨hzc, hz1⟩ := hzs
  have h1 : z ≠ 1 := hz1
  have h := sphere_re_im hzc
  have hn := normSq_one_sub hzc
  have hre := re_lt_one hzc h1
  have hd : dist z 1 < 1 / max M 1 := lt_of_lt_of_le hz (min_le_left _ _)
  have hd2 : dist z 1 < 1 / 2 := lt_of_lt_of_le hz (min_le_right _ _)
  have hdist : dist z 1 ^ 2 = Complex.normSq (1 - z) := by
    rw [Complex.dist_eq, Complex.sq_abs, ← Complex.normSq_neg, neg_sub]
  have hpos : 0 < 1 - z.re := by linarith
  have hre0 : 0 ≤ z.re := by
    have : (1 - z.re) * 2 < 1 := by nlinarith [sq_nonneg (dist z 1), dist_nonneg (x := z) (y := 1)]
    linarith
  -- ρ² · |1 − z|² = 2(1 + Re z) ≥ 2
  have hρ : ρ z ^ 2 * Complex.normSq (1 - z) = 2 * (1 + z.re) := by
    rw [ρ, hn]; field_simp; nlinarith
  have hdpos : 0 < dist z 1 := by
    rw [dist_pos]; exact h1
  rw [Real.dist_eq, sub_zero]
  have hsq : max M 1 ^ 2 < ρ z ^ 2 := by
    have h3 : dist z 1 * max M 1 < 1 := by
      rw [lt_div_iff hM] at hd; linarith
    have h4 : (dist z 1 * max M 1) ^ 2 < 1 := by nlinarith [mul_pos hdpos hM]
    have h5 : Complex.normSq (1 - z) * max M 1 ^ 2 < 1 := by
      rw [← hdist]; nlinarith [h4]
    have h6 : ρ z ^ 2 * Complex.normSq (1 - z) ≥ 2 := by rw [hρ]; linarith
    have hN : 0 < Complex.normSq (1 - z) := by rw [← hdist]; positivity
    nlinarith [mul_pos hN hN]
  have := sq_lt_sq.1 hsq
  rw [abs_of_pos hM] at this
  linarith [le_max_left M 1]

/-! ### The calculus -/

/-- Admissible symbols: continuous on `ℝ` with a limit `L` at `±∞`. -/
structure Adm (f : ℝ → ℂ) (L : ℂ) : Prop where
  cont : Continuous f
  lim : Tendsto f (cocompact ℝ) (𝓝 L)

/-- The symbol transported to the circle: `g = f ∘ ρ`, `g(1) = L`. -/
def g (f : ℝ → ℂ) (L : ℂ) (z : ℂ) : ℂ := if z = 1 then L else f (ρ z)

theorem g_of_ne {f : ℝ → ℂ} {L : ℂ} {z : ℂ} (h : z ≠ 1) : g f L z = f (ρ z) := if_neg h

theorem continuousOn_g {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) :
    ContinuousOn (g f L) (Metric.sphere 0 1) := by
  intro z hz
  by_cases h1 : z = 1
  · subst h1
    rw [← continuousWithinAt_diff_self]
    have ht : Tendsto (fun w => f (ρ w)) (𝓝[Metric.sphere (0 : ℂ) 1 \ {1}] 1) (𝓝 L) :=
      hf.lim.comp tendsto_ρ
    unfold ContinuousWithinAt
    rw [show g f L 1 = L from if_pos rfl]
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (g_of_ne hw.2).symm
  · have hc : ContinuousAt (fun w => f (ρ w)) z := hf.cont.continuousAt.comp (continuousAt_ρ h1)
    have he : g f L =ᶠ[𝓝 z] fun w => f (ρ w) := by
      filter_upwards [isOpen_ne.mem_nhds h1] with w hw using g_of_ne hw
    exact (hc.congr he.symm).continuousWithinAt

theorem continuousOn_g_spec {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) :
    ContinuousOn (g f L) (spectrum ℂ (U hS)) :=
  (continuousOn_g hf).mono (spectrum_U hS)

/-- **`f(T)`**, the continuous functional calculus of the self-adjoint operator `T`. -/
def fT (f : ℝ → ℂ) (L : ℂ) : H →L[ℂ] H := cfc (g f L) (U hS)

theorem Adm.mul {f h : ℝ → ℂ} {L M : ℂ} (hf : Adm f L) (hh : Adm h M) :
    Adm (fun x => f x * h x) (L * M) :=
  ⟨hf.cont.mul hh.cont, hf.lim.mul hh.lim⟩

theorem Adm.add {f h : ℝ → ℂ} {L M : ℂ} (hf : Adm f L) (hh : Adm h M) :
    Adm (fun x => f x + h x) (L + M) :=
  ⟨hf.cont.add hh.cont, hf.lim.add hh.lim⟩

theorem Adm.star {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) :
    Adm (fun x => star (f x)) (star L) :=
  ⟨continuous_star.comp hf.cont, (continuous_star.tendsto L).comp hf.lim⟩

theorem fT_mul {f h : ℝ → ℂ} {L M : ℂ} (hf : Adm f L) (hh : Adm h M) :
    fT hS (fun x => f x * h x) (L * M) = fT hS f L * fT hS h M := by
  unfold fT
  rw [← cfc_mul _ _ _ (continuousOn_g_spec hS hf) (continuousOn_g_spec hS hh)]
  apply cfc_congr
  intro z _
  by_cases h1 : z = 1
  · simp [g, h1]
  · simp [g, h1]

theorem fT_add {f h : ℝ → ℂ} {L M : ℂ} (hf : Adm f L) (hh : Adm h M) :
    fT hS (fun x => f x + h x) (L + M) = fT hS f L + fT hS h M := by
  unfold fT
  rw [← cfc_add _ _ _ (continuousOn_g_spec hS hf) (continuousOn_g_spec hS hh)]
  apply cfc_congr
  intro z _
  by_cases h1 : z = 1
  · simp [g, h1]
  · simp [g, h1]

theorem fT_star (f : ℝ → ℂ) (L : ℂ) :
    fT hS (fun x => star (f x)) (star L) = star (fT hS f L) := by
  unfold fT
  rw [← cfc_star]
  apply cfc_congr
  intro z _
  by_cases h1 : z = 1
  · simp [g, h1]
  · simp [g, h1]

theorem fT_one : fT hS (fun _ => 1) 1 = 1 := by
  unfold fT
  rw [← cfc_const_one ℂ (U hS)]
  apply cfc_congr
  intro z _
  by_cases h1 : z = 1
  · simp [g, h1]
  · simp [g, h1]

/-- Real symbols give self-adjoint operators. -/
theorem fT_selfAdjoint {f : ℝ → ℂ} {L : ℂ} (hf : ∀ x, star (f x) = f x) (hL : star L = L) :
    IsSelfAdjoint (fT hS f L) := by
  rw [IsSelfAdjoint, ← fT_star]
  simp only [hf, hL]

/-- `‖f(T)‖ ≤ sup |f|`. -/
theorem norm_fT_le {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (hL : ‖L‖ ≤ C) : ‖fT hS f L‖ ≤ C := by
  unfold fT
  have key : spectralRadius ℂ (cfc (g f L) (U hS)) ≤ ((Real.toNNReal C : NNReal) : ENNReal) := by
    rw [spectralRadius, cfc_map_spectrum (g f L) (U hS) (by infer_instance) (continuousOn_g_spec hS hf)]
    refine iSup₂_le fun k hk => ?_
    obtain ⟨z, -, rfl⟩ := hk
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal C hC]
    show ‖g f L z‖ ≤ C
    by_cases h1 : z = 1
    · simp only [g, h1, if_true]; exact hL
    · rw [g_of_ne h1]; exact hb _
  have h2 : (‖cfc (g f L) (U hS)‖₊ : ENNReal) ≤ ((Real.toNNReal C : NNReal) : ENNReal) := by
    rw [← IsStarNormal.spectralRadius_eq_nnnorm]; exact key
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal C hC] at h2
  exact h2

/-! ### Pinning the calculus to `T` -/

theorem ρ_add_I {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) (h1 : z ≠ 1) :
    ((ρ z : ℝ) : ℂ) + I = 2 * I / (1 - z) := by
  have hd : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  rw [ρ_cayley hz h1]; field_simp; ring

theorem adm_resolvent : Adm (fun x : ℝ => 1 / ((x : ℂ) + I)) 0 := by
  have hne : ∀ x : ℝ, (x : ℂ) + I ≠ 0 := by
    intro x h
    have := congrArg Complex.im h
    simp at this
  refine ⟨continuous_const.div (continuous_ofReal.add continuous_const) hne, ?_⟩
  have hb : ∀ x : ℝ, 0 < ‖x‖ → ‖1 / ((x : ℂ) + I)‖ ≤ 1 / ‖x‖ := by
    intro x hx'
    rw [norm_div, norm_one]
    apply one_div_le_one_div_of_le hx'
    have : ‖x‖ = |((x : ℂ) + I).re| := by simp
    rw [this]; exact Complex.abs_re_le_abs _
  have hn := (tendsto_norm_cocompact_atTop (E := ℝ))
  refine squeeze_zero_norm' ?_ (by simpa using hn.inv_tendsto_atTop)
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  simpa [one_div] using hb x hx

/-- `(x + i)⁻¹ ↦ (T + i)⁻¹`. -/
theorem fT_resolvent : fT hS (fun x : ℝ => 1 / ((x : ℂ) + I)) 0 = R hS 1 := by
  unfold fT
  have he : (spectrum ℂ (U hS)).EqOn (g (fun x : ℝ => 1 / ((x : ℂ) + I)) 0)
      (fun z => (2 * I)⁻¹ * (1 - z)) := by
    intro z hz
    by_cases h1 : z = 1
    · simp [g, h1]
    · rw [g_of_ne h1, ρ_add_I (spectrum_U hS hz) h1]
      have hd : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      field_simp
  rw [cfc_congr he, cfc_const_mul (2 * I)⁻¹ (fun z : ℂ => 1 - z) (U hS)
      ((continuous_const.sub continuous_id).continuousOn),
    cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun z : ℂ => z) (U hS) continuousOn_const continuousOn_id,
    cfc_const_one ℂ (U hS), cfc_id' ℂ (U hS), one_sub_U, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul]

theorem adm_cayley : Adm (fun x : ℝ => ((x : ℂ) - I) / ((x : ℂ) + I)) 1 := by
  have h := adm_resolvent
  have e : (fun x : ℝ => ((x : ℂ) - I) / ((x : ℂ) + I)) =
      fun x : ℝ => (1 : ℂ) + (-2 * I) * (1 / ((x : ℂ) + I)) := by
    funext x
    have hne : (x : ℂ) + I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    field_simp; ring
  rw [e]
  refine ⟨continuous_const.add (continuous_const.mul h.cont), ?_⟩
  have := (h.lim.const_mul (-2 * I)).const_add 1
  simpa using this

/-- `(x − i)/(x + i) ↦ U`: the calculus extends the Cayley transform. -/
theorem fT_cayley : fT hS (fun x : ℝ => ((x : ℂ) - I) / ((x : ℂ) + I)) 1 = U hS := by
  unfold fT
  have he : (spectrum ℂ (U hS)).EqOn (g (fun x : ℝ => ((x : ℂ) - I) / ((x : ℂ) + I)) 1)
      (fun z => z) := by
    intro z hz
    by_cases h1 : z = 1
    · simp [g, h1]
    · have hz' := spectrum_U hS hz
      have hd : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      rw [g_of_ne h1]
      have e2 : ((ρ z : ℝ) : ℂ) - I = 2 * I * z / (1 - z) := by
        rw [ρ_cayley hz' h1]; field_simp; ring
      rw [e2, ρ_add_I hz' h1]
      field_simp
  rw [cfc_congr he, cfc_id' ℂ (U hS)]

end FormalPhys.SpectralCalculus
