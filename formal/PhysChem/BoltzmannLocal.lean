import PhysChem.HTheorem

/-!
# Local solutions of the Boltzmann equation for hard spheres

Mild solutions of `∂ₜ f + v · ∇ₓ f = Q(f)` on the whole space, continuous and with a Gaussian bound in the velocity.

* `exists_mild`: for continuous initial data with `|f₀(x, v)| ≤ M exp(-β |v|²)` there is a solution on `[0, T]`, with
  `T > 0` depending only on `M` and `β` (and the dimension).
* `mild_unique`: two such solutions on `[0, T]` with the same initial data agree, for every `T`.
* `mild_nonneg`: nonnegative data give nonnegative solutions.
* `mild_deriv`: the equation holds in differential form along free trajectories.

The collision kernel grows with the velocity, so the Gaussian weight is weakened linearly in time. The solution may be
negative if the data are; large-time existence and conservation laws of the solution are not proved.
-/

namespace PhysChem.Kinetic

open MeasureTheory Filter Topology Module Metric Set
open scoped InnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Pointwise estimates -/

theorem kernel_le (ω : Sph E) (v w : E) : |⟪v - w, (ω : E)⟫_ℝ| ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
  have a1 := abs_real_inner_le_norm (v - w) (ω : E)
  rw [sph_norm, mul_one] at a1
  nlinarith [norm_sub_le v w, mul_nonneg (norm_nonneg v) (norm_nonneg w)]

theorem J_diff {f g : E → ℝ} {M D b : ℝ} (hf : ∀ v, |f v| ≤ M * Real.exp (-b * ‖v‖ ^ 2))
    (hg : ∀ v, |g v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) (hd : ∀ v, |f v - g v| ≤ D * Real.exp (-b * ‖v‖ ^ 2))
    (q : Sph E × E × E) : |J f q - J g q| ≤ 4 * M * D * ((1 + ‖q.2.1‖) * Real.exp (-b * ‖q.2.1‖ ^ 2)) *
      ((1 + ‖q.2.2‖) * Real.exp (-b * ‖q.2.2‖ ^ 2)) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (Real.exp_pos _)
  have h1 : ∀ v w, |f v * f w - g v * g w| ≤ 2 * M * D * Real.exp (-b * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := fun v w => by
    have e : f v * f w - g v * g w = f v * (f w - g w) + (f v - g v) * g w := by ring
    rw [e, mul_add, Real.exp_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul (hf v) (hd w) (abs_nonneg _) ((abs_nonneg _).trans (hf v))
    have a2 := mul_le_mul (hd v) (hg w) (abs_nonneg _) ((abs_nonneg _).trans (hd v))
    linarith
  have h2 := h1 (collide (q.1 : E) q.2).1 (collide (q.1 : E) q.2).2
  rw [collide_energy (sph_norm q.1)] at h2
  have h3 := h1 q.2.1 q.2.2
  have e : J f q - J g q = |⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ| *
      ((f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2 -
        g (collide (q.1 : E) q.2).1 * g (collide (q.1 : E) q.2).2) -
      (f q.2.1 * f q.2.2 - g q.2.1 * g q.2.2)) := by simp only [J]; ring
  rw [e, abs_mul, abs_abs]
  refine (mul_le_mul (kernel_le q.1 q.2.1 q.2.2) ((abs_sub _ _).trans (add_le_add h2 h3)) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  rw [mul_add (-b), Real.exp_add]; ring

theorem J_lower {f : E → ℝ} {M D b : ℝ} (hf : ∀ v, |f v| ≤ M * Real.exp (-b * ‖v‖ ^ 2))
    (hd : ∀ v, -(D * Real.exp (-b * ‖v‖ ^ 2)) ≤ f v) (hD : 0 ≤ D) (q : Sph E × E × E) (h0 : f q.2.1 ≤ 0) :
    -J f q ≤ 4 * M * D * ((1 + ‖q.2.1‖) * Real.exp (-b * ‖q.2.1‖ ^ 2)) *
      ((1 + ‖q.2.2‖) * Real.exp (-b * ‖q.2.2‖ ^ 2)) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (Real.exp_pos _)
  have neg : ∀ v w, f v ≤ 0 → |f v * f w| ≤ M * D * Real.exp (-b * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := fun v w hv => by
    have a1 : |f v| ≤ D * Real.exp (-b * ‖v‖ ^ 2) := by rw [abs_of_nonpos hv]; linarith [hd v]
    rw [abs_mul, mul_add, Real.exp_add]
    linarith [mul_le_mul a1 (hf w) (abs_nonneg _) ((abs_nonneg _).trans a1)]
  have h1 : ∀ v w, -(f v * f w) ≤ M * D * Real.exp (-b * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := fun v w => by
    rcases le_total (f v) 0 with hv | hv
    · exact (neg_le_abs _).trans (neg v w hv)
    · rcases le_total (f w) 0 with hw | hw
      · rw [mul_comm (f v), add_comm]; exact (neg_le_abs _).trans (neg w v hw)
      · exact (neg_nonpos.mpr (mul_nonneg hv hw)).trans (by positivity)
  have h2 := h1 (collide (q.1 : E) q.2).1 (collide (q.1 : E) q.2).2
  rw [collide_energy (sph_norm q.1)] at h2
  have h3 := (le_abs_self _).trans (neg q.2.1 q.2.2 h0)
  have e : -J f q = |⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ| *
      (-(f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2) + f q.2.1 * f q.2.2) := by simp only [J]; ring
  have h4 : -(f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2) + f q.2.1 * f q.2.2 ≤
      4 * M * D * Real.exp (-b * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)) := by
    have : 0 ≤ M * D * Real.exp (-b * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)) := by positivity
    linarith
  rw [e]
  refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (kernel_le q.1 q.2.1 q.2.2) (by positivity)).trans_eq ?_)
  rw [mul_add (-b), Real.exp_add]; ring

theorem lin_gauss {b : ℝ} (hb : 0 < b) (r : ℝ) : (1 + r) * Real.exp (-b * r ^ 2) ≤ 2 + 1 / b := by
  have h1 : Real.exp (-b * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have h2 : (b * r ^ 2) * Real.exp (-b * r ^ 2) ≤ 1 := by
    have := Real.add_one_le_exp (b * r ^ 2)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  have h3 : r ≤ b * r ^ 2 + 1 / b := by
    have : b * r ^ 2 + 1 / b - r = ((b * r - 1 / 2) ^ 2 + 3 / 4) / b := by field_simp; ring
    have : 0 ≤ b * r ^ 2 + 1 / b - r := by rw [this]; positivity
    linarith
  have h4 := Real.exp_pos (-b * r ^ 2)
  have h5 : (1 / b) * Real.exp (-b * r ^ 2) ≤ 1 / b := mul_le_of_le_one_right (by positivity) h1
  nlinarith [mul_le_mul_of_nonneg_right h3 h4.le]

/-- The time integral gains a small factor when the weight is weakened at rate `b / (2τ)`. -/
theorem volterra {b τ t₀ t r : ℝ} (hb : 0 < b) (hτ : 0 < τ) (h0 : t₀ ≤ t) (h1 : t ≤ t₀ + τ) :
    ∫ s in t₀..t, (1 + r) * Real.exp (-(b - b / (2 * τ) * (s - t₀)) * r ^ 2) ≤
      (2 * τ + τ / (2 * b)) * Real.exp (-(b - b / (2 * τ) * (t - t₀)) * r ^ 2) := by
  set l := b / (2 * τ) with hl
  have hl0 : 0 < l := by positivity
  set e : ℝ → ℝ := fun s => Real.exp (-(b - l * (s - t₀)) * r ^ 2) with he
  have hd : ∀ s, HasDerivAt (fun s => τ * e s) (τ * (l * r ^ 2 * e s)) s := fun s => by
    have a1 : HasDerivAt (fun s => -(b - l * (s - t₀)) * r ^ 2) (l * r ^ 2) s := by
      have := ((((hasDerivAt_id s).sub_const t₀).const_mul l).const_sub b).neg.mul_const (r ^ 2)
      simpa using this
    have := (a1.exp).const_mul τ
    rwa [mul_comm (Real.exp _)] at this
  have hc : Continuous e := by simp only [he]; fun_prop
  have c2 : Continuous fun s => τ * (l * r ^ 2 * e s) := by fun_prop
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (c2.intervalIntegrable t₀ t)
  have hpt : ∀ s ∈ Icc t₀ t, (1 + r) * e s ≤ (1 + 1 / (4 * τ * l)) * e t + τ * (l * r ^ 2 * e s) := fun s hs => by
    have a1 : 1 + r ≤ 1 + 1 / (4 * τ * l) + τ * l * r ^ 2 := by
      have : 1 / (4 * τ * l) + τ * l * r ^ 2 - r = (2 * τ * l * r - 1) ^ 2 / (4 * τ * l) := by field_simp; ring
      have : 0 ≤ 1 / (4 * τ * l) + τ * l * r ^ 2 - r := by rw [this]; positivity
      linarith
    have a2 : e s ≤ e t := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by nlinarith [hs.2]) (sq_nonneg r))
    have a3 : 0 < e s := Real.exp_pos _
    calc _ ≤ (1 + 1 / (4 * τ * l) + τ * l * r ^ 2) * e s := mul_le_mul_of_nonneg_right a1 a3.le
      _ = (1 + 1 / (4 * τ * l)) * e s + τ * (l * r ^ 2 * e s) := by ring
      _ ≤ _ := by gcongr
  have c1 : Continuous fun s => (1 + r) * e s := hc.const_mul _
  have h2 := intervalIntegral.integral_mono_on (μ := volume) h0 (c1.intervalIntegrable _ _)
    ((continuous_const.add c2).intervalIntegrable _ _) hpt
  simp only [Pi.add_apply] at h2
  rw [intervalIntegral.integral_add (by simp) (c2.intervalIntegrable _ _),
    i2, intervalIntegral.integral_const, smul_eq_mul] at h2
  have a4 : 1 / (4 * τ * l) = 1 / (2 * b) := by rw [hl]; field_simp; ring
  rw [a4] at h2
  have a5 : (t - t₀) * ((1 + 1 / (2 * b)) * e t) ≤ τ * ((1 + 1 / (2 * b)) * e t) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have a6 : 0 < τ * e t₀ := mul_pos hτ (Real.exp_pos _)
  have a7 : (2 * τ + τ / (2 * b)) * e t = τ * ((1 + 1 / (2 * b)) * e t) + τ * e t := by field_simp; ring
  change _ ≤ (2 * τ + τ / (2 * b)) * e t
  rw [a7]; linarith

/-! ## Estimates for the collision operator -/

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem linGauss_integrable {b : ℝ} (hb : 0 < b) : Integrable (fun q : E × Sph E =>
    (1 + ‖q.1‖) * Real.exp (-b * ‖q.1‖ ^ 2)) (volume.prod sph) := by
  refine (((gauss_integrable (E := E) (half_pos hb)).comp_fst sph).const_mul (2 + 1 / (b / 2))).mono'
    (by fun_prop : Continuous fun q : E × Sph E => (1 + ‖q.1‖) * Real.exp (-b * ‖q.1‖ ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_right (lin_gauss (half_pos hb) ‖q.1‖) (Real.exp_pos (-(b / 2) * ‖q.1‖ ^ 2)).le
  rw [mul_assoc, ← Real.exp_add] at h
  refine Eq.trans_le ?_ h
  congr 2; ring

/-- The constant in the estimates of the collision operator. -/
noncomputable def A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : ℝ) : ℝ :=
  4 * ∫ q : E × Sph E, (1 + ‖q.1‖) * Real.exp (-b * ‖q.1‖ ^ 2) ∂(volume.prod sph)

theorem A_nonneg (b : ℝ) : 0 ≤ A E b := mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)

theorem weight_mono {b b' : ℝ} (h : b' ≤ b) (r : ℝ) : Real.exp (-b * r ^ 2) ≤ Real.exp (-b' * r ^ 2) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg r))

theorem Q_diff {f g : E → ℝ} {M D b b' : ℝ} (hb' : 0 < b') (hb : b' ≤ b) (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ v, |f v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) (hg : ∀ v, |g v| ≤ M * Real.exp (-b * ‖v‖ ^ 2))
    (hd : ∀ v, |f v - g v| ≤ D * Real.exp (-b * ‖v‖ ^ 2)) (v : E) :
    |Q f v - Q g v| ≤ M * D * A E b' * ((1 + ‖v‖) * Real.exp (-b * ‖v‖ ^ 2)) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (Real.exp_pos _)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hd 0)) (Real.exp_pos _)
  have h1 := Q_integrable ⟨cf, M, b, hb'.trans_le hb, hf⟩ v
  have h2 := Q_integrable ⟨cg, M, b, hb'.trans_le hb, hg⟩ v
  rw [Q, Q, ← integral_sub h1 h2]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((linGauss_integrable (E := E) hb').const_mul
    (4 * M * D * ((1 + ‖v‖) * Real.exp (-b * ‖v‖ ^ 2)))) (Eventually.of_forall fun q => ?_)).trans_eq ?_
  · refine (J_diff hf hg hd (q.2, v, q.1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (weight_mono hb _) (by positivity)
  · rw [integral_const_mul, A]; ring

theorem Q_lower {f : E → ℝ} {M D b b' : ℝ} (hb' : 0 < b') (hb : b' ≤ b) (cf : Continuous f)
    (hf : ∀ v, |f v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) (hD : 0 ≤ D) (hd : ∀ v, -(D * Real.exp (-b * ‖v‖ ^ 2)) ≤ f v)
    {v : E} (h0 : f v ≤ 0) : -Q f v ≤ M * D * A E b' * ((1 + ‖v‖) * Real.exp (-b * ‖v‖ ^ 2)) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (Real.exp_pos _)
  have h1 := Q_integrable ⟨cf, M, b, hb'.trans_le hb, hf⟩ v
  rw [Q, ← integral_neg]
  refine (integral_mono h1.neg ((linGauss_integrable hb').const_mul
    (4 * M * D * ((1 + ‖v‖) * Real.exp (-b * ‖v‖ ^ 2)))) fun q => ?_).trans_eq ?_
  · refine (J_lower hf hd hD (q.2, v, q.1) h0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (weight_mono hb _) (by positivity)
  · rw [integral_const_mul, A]; ring

/-- The collision operator depends continuously on parameters. -/
theorem Q_continuous {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {f : Y → E → ℝ} {M b : ℝ} (hb : 0 < b)
    (cf : Continuous fun q : Y × E => f q.1 q.2) (hf : ∀ y v, |f y v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) :
    Continuous fun q : Y × E => Q (f q.1) q.2 := by
  unfold Q
  refine continuous_of_dominated (bound := fun q : E × Sph E =>
      4 * M * M * (2 + 1 / b) * ((1 + ‖q.1‖) * Real.exp (-b * ‖q.1‖ ^ 2))) (fun y => ?_) (fun y => ?_)
    ((linGauss_integrable hb).const_mul _) (Eventually.of_forall fun q => ?_)
  · have : Continuous (f y.1) := cf.comp (by fun_prop : Continuous fun v : E => (y.1, v))
    exact ((J_continuous this).comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf y.1 0)) (Real.exp_pos _)
    have h := J_diff (g := fun _ => 0) (D := M) (hf y.1) (fun v => by rw [abs_zero]; positivity)
      (fun v => by rw [sub_zero]; exact hf y.1 v) (q.2, y.2, q.1)
    have h0 : J (fun _ : E => (0 : ℝ)) (q.2, y.2, q.1) = 0 := by simp [J]
    rw [h0, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (lin_gauss hb _) (by positivity)
  · unfold J collide
    have c : ∀ {h : Y × E → E}, Continuous h → Continuous fun y : Y × E => f y.1 (h y) := fun hh =>
      cf.comp (continuous_fst.prodMk hh)
    exact (by fun_prop : Continuous fun y : Y × E => |⟪y.2 - q.1, (q.2 : E)⟫_ℝ|).mul
      (((c (by fun_prop)).mul (c (by fun_prop))).sub ((c (by fun_prop)).mul (c (by fun_prop))))

attribute [local irreducible] Q

/-! ## Mild solutions -/

/-- **Mild solutions** of the Boltzmann equation on `[0, T]` with initial data `f₀`, continuous and with a Gaussian
bound in the velocity that is uniform in time and position. -/
structure IsMild (T : ℝ) (f₀ : E → E → ℝ) (f : ℝ → E → E → ℝ) : Prop where
  cont : ContinuousOn (fun q : ℝ × E × E => f q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)
  bound : ∃ M b : ℝ, 0 < b ∧ ∀ t ∈ Icc 0 T, ∀ x v, |f t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)
  eq : ∀ t ∈ Icc 0 T, ∀ x v, f t x v = f₀ (x - t • v) v + ∫ s in (0 : ℝ)..t, Q (f s (x - (t - s) • v)) v

/-- Time restricted to `[0, T]`. -/
noncomputable def clamp (T t : ℝ) : ℝ := max 0 (min t T)

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clamp_eq {T t : ℝ} (h : t ∈ Icc 0 T) : clamp T t = t := by rw [clamp, min_eq_left h.2, max_eq_right h.1]

theorem clamp_continuous (T : ℝ) : Continuous (clamp T) := by unfold clamp; fun_prop

/-- A solution can be extended to all times as a continuous function with the same bound. -/
theorem IsMild.extend {T : ℝ} (hT : 0 ≤ T) {f₀ : E → E → ℝ} {f : ℝ → E → E → ℝ} (h : IsMild T f₀ f) :
    Continuous (fun q : ℝ × E × E => f (clamp T q.1) q.2.1 q.2.2) ∧
    IsMild T f₀ (fun t => f (clamp T t)) := by
  have hc : Continuous (fun q : ℝ × E × E => f (clamp T q.1) q.2.1 q.2.2) :=
    h.cont.comp_continuous (((clamp_continuous T).comp continuous_fst).prodMk continuous_snd) fun q =>
      ⟨clamp_mem hT _, mem_univ _⟩
  obtain ⟨M, b, hb, hM⟩ := h.bound
  refine ⟨hc, hc.continuousOn, ⟨M, b, hb, fun t _ x v => hM _ (clamp_mem hT t) x v⟩, fun t ht x v => ?_⟩
  rw [clamp_eq ht, h.eq t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [clamp_eq ⟨hs.1, hs.2.trans ht.2⟩]

/-- The collision term along a free trajectory is continuous. -/
theorem traj_continuous {f : ℝ → E → E → ℝ} {M b : ℝ} (hb : 0 < b)
    (cf : Continuous fun q : ℝ × E × E => f q.1 q.2.1 q.2.2) (hf : ∀ t x v, |f t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) :
    Continuous fun q : (ℝ × E × E) × ℝ => Q (f q.2 (q.1.2.1 - (q.1.1 - q.2) • q.1.2.2)) q.1.2.2 := by
  have c1 : Continuous fun q : (ℝ × E) × E => (q.1.1, q.1.2, q.2) := by fun_prop
  have h : Continuous fun q : (ℝ × E) × E => Q (f q.1.1 q.1.2) q.2 :=
    Q_continuous (Y := ℝ × E) (f := fun y => f y.1 y.2) hb (cf.comp c1) fun y v => hf y.1 y.2 v
  have c2 : Continuous fun q : (ℝ × E × E) × ℝ =>
      (((q.2, q.1.2.1 - (q.1.1 - q.2) • q.1.2.2), q.1.2.2) : (ℝ × E) × E) := by fun_prop
  obtain ⟨K, hK⟩ : ∃ K : (ℝ × E) × E → ℝ, K = fun q => Q (f q.1.1 q.1.2) q.2 := ⟨_, rfl⟩
  rw [← hK] at h
  have h3 : ∀ q : (ℝ × E) × E, Q (f q.1.1 q.1.2) q.2 = K q := fun q => by rw [hK]
  have h4 := h.comp c2
  refine h4.congr fun q => ?_
  exact (h3 ((q.2, q.1.2.1 - (q.1.1 - q.2) • q.1.2.2), q.1.2.2)).symm

/-- The Duhamel term is continuous. -/
theorem duhamel_continuous (T : ℝ) {f : ℝ → E → E → ℝ} {M b : ℝ} (hb : 0 < b)
    (cf : Continuous fun q : ℝ × E × E => f q.1 q.2.1 q.2.2) (hf : ∀ t x v, |f t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) :
    Continuous fun q : ℝ × E × E =>
      ∫ s in (0 : ℝ)..clamp T q.1, Q (f s (q.2.1 - (clamp T q.1 - s) • q.2.2)) q.2.2 := by
  have hc := clamp_continuous T
  let F : ℝ × E × E → ℝ → ℝ := fun q s => Q (f s (q.2.1 - (clamp T q.1 - s) • q.2.2)) q.2.2
  have c : Continuous fun q : (ℝ × E × E) × ℝ =>
      (((clamp T q.1.1, q.1.2.1, q.1.2.2), q.2) : (ℝ × E × E) × ℝ) := by fun_prop
  have h1 : Continuous F.uncurry := ((traj_continuous hb cf hf).comp c).congr fun q => rfl
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) h1
    (hc.comp continuous_fst : Continuous fun q : ℝ × E × E => clamp T q.1)

/-- The same with time and position fixed. -/
theorem traj_continuous' {f : ℝ → E → E → ℝ} {M b : ℝ} (hb : 0 < b)
    (cf : Continuous fun q : ℝ × E × E => f q.1 q.2.1 q.2.2) (hf : ∀ t x v, |f t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2))
    (t : ℝ) (x v : E) : Continuous fun s => Q (f s (x - (t - s) • v)) v := by
  have c : Continuous fun s : ℝ => (((t, x, v), s) : (ℝ × E × E) × ℝ) := by fun_prop
  exact ((traj_continuous hb cf hf).comp c).congr fun s => rfl

/-- The weight at time `s`. -/
noncomputable def wt (b τ t₀ s : ℝ) : ℝ := b - b / (2 * τ) * (s - t₀)

theorem wt_mem {b τ t₀ s : ℝ} (hb : 0 < b) (hτ : 0 < τ) (h0 : t₀ ≤ s) (h1 : s ≤ t₀ + τ) :
    b / 2 ≤ wt b τ t₀ s ∧ wt b τ t₀ s ≤ b := by
  have h2 : 0 ≤ b / (2 * τ) * (s - t₀) := mul_nonneg (by positivity) (by linarith)
  have h3 : b / (2 * τ) * (s - t₀) ≤ b / (2 * τ) * τ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : b / (2 * τ) * τ = b / 2 := by field_simp
  unfold wt; constructor <;> linarith

/-- **Main estimate**: the time integral of the collision term is a contraction for short times. -/
theorem step {f g : ℝ → E → E → ℝ} {M D b c τ t₀ t : ℝ} (hb : 0 < b) (hτ : 0 < τ) (h0 : t₀ ≤ t) (h1 : t ≤ t₀ + τ)
    (hc : 0 < c) (cf : Continuous fun q : ℝ × E × E => f q.1 q.2.1 q.2.2)
    (cg : Continuous fun q : ℝ × E × E => g q.1 q.2.1 q.2.2)
    (gf : ∀ t x v, |f t x v| ≤ M * Real.exp (-c * ‖v‖ ^ 2)) (gg : ∀ t x v, |g t x v| ≤ M * Real.exp (-c * ‖v‖ ^ 2))
    (hf : ∀ s ∈ Icc t₀ t, ∀ x v, |f s x v| ≤ M * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2))
    (hg : ∀ s ∈ Icc t₀ t, ∀ x v, |g s x v| ≤ M * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2))
    (hd : ∀ s ∈ Icc t₀ t, ∀ x v, |f s x v - g s x v| ≤ D * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2)) (x v : E) :
    |(∫ s in t₀..t, Q (f s (x - (t - s) • v)) v) - ∫ s in t₀..t, Q (g s (x - (t - s) • v)) v| ≤
      M * D * A E (b / 2) * (2 * τ + τ / (2 * b)) * Real.exp (-wt b τ t₀ t * ‖v‖ ^ 2) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (gf 0 0 0)) (Real.exp_pos _)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hd t₀ ⟨le_rfl, h0⟩ 0 0)) (Real.exp_pos _)
  have i1 := (traj_continuous' hc cf gf t x v).intervalIntegrable (μ := volume) t₀ t
  have i2 := (traj_continuous' hc cg gg t x v).intervalIntegrable (μ := volume) t₀ t
  have sl : ∀ {h : ℝ → E → E → ℝ}, (Continuous fun q : ℝ × E × E => h q.1 q.2.1 q.2.2) → ∀ s y, Continuous (h s y) :=
    fun hh s y => hh.comp (by fun_prop : Continuous fun v : E => (s, y, v))
  rw [← intervalIntegral.integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => M * D * A E (b / 2) *
    ((1 + ‖v‖) * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2))) h0 (Eventually.of_forall fun s hs => ?_) ?_).trans ?_
  · have hs' : s ∈ Icc t₀ t := ⟨hs.1.le, hs.2⟩
    exact Q_diff (half_pos hb) (wt_mem hb hτ hs'.1 (hs'.2.trans h1)).1 (sl cf _ _) (sl cg _ _) (hf s hs' _) (hg s hs' _)
      (hd s hs' _) v
  · exact (by unfold wt; fun_prop : Continuous fun s => M * D * A E (b / 2) *
      ((1 + ‖v‖) * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2))).intervalIntegrable _ _
  · rw [intervalIntegral.integral_const_mul, mul_assoc (M * D * A E (b / 2))]
    exact mul_le_mul_of_nonneg_left (volterra hb hτ h0 h1) (by have := A_nonneg (E := E) (b / 2); positivity)

/-- A time so short that the collision term halves distances. -/
theorem exists_time (M : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ τ : ℝ, 0 < τ ∧ |M| * A E (b / 2) * (2 * τ + τ / (2 * b)) ≤ 1 / 2 := by
  have hA := A_nonneg (E := E) (b / 2)
  have h1 : 0 < 2 + 1 / (2 * b) := by positivity
  have h2 : 0 < 2 * (|M| * A E (b / 2) + 1) * (2 + 1 / (2 * b)) := by positivity
  refine ⟨1 / (2 * (|M| * A E (b / 2) + 1) * (2 + 1 / (2 * b))), by positivity, ?_⟩
  have h3 : ∀ τ : ℝ, 2 * τ + τ / (2 * b) = τ * (2 + 1 / (2 * b)) := fun τ => by ring
  rw [h3, show 1 / (2 * (|M| * A E (b / 2) + 1) * (2 + 1 / (2 * b))) * (2 + 1 / (2 * b)) =
    1 / (2 * (|M| * A E (b / 2) + 1)) by field_simp, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-! ## Uniqueness -/

/-- If a quantity is bounded by `C / 2^k` for all `k`, it is nonpositive. -/
theorem le_zero_of_halving {a C : ℝ} (h : ∀ k : ℕ, a ≤ C * (1 / 2) ^ k) : a ≤ 0 := by
  have h1 : Tendsto (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
  rw [mul_zero] at h1
  exact ge_of_tendsto' h1 h

/-- **Uniqueness** on the whole interval of existence. -/
theorem mild_unique {T : ℝ} {f₀ : E → E → ℝ} {f g : ℝ → E → E → ℝ} (hf : IsMild T f₀ f) (hg : IsMild T f₀ g) :
    ∀ t ∈ Icc 0 T, ∀ x v, f t x v = g t x v := by
  intro t ht
  have hT := ht.1.trans ht.2
  obtain ⟨cf, hf'⟩ := hf.extend hT
  obtain ⟨cg, hg'⟩ := hg.extend hT
  obtain ⟨M₁, b₁, hb₁, h₁⟩ := hf.bound
  obtain ⟨M₂, b₂, hb₂, h₂⟩ := hg.bound
  set F : ℝ → E → E → ℝ := fun t => f (clamp T t) with hF
  set G : ℝ → E → E → ℝ := fun t => g (clamp T t) with hG
  -- common bound
  set M := |M₁| + |M₂|
  set b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  have hM : 0 ≤ M := by positivity
  have bF : ∀ t x v, |F t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2) := fun t x v =>
    (h₁ _ (clamp_mem hT t) x v).trans (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (weight_mono (min_le_left _ _) _) (Real.exp_pos _).le hM)
  have bG : ∀ t x v, |G t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2) := fun t x v =>
    (h₂ _ (clamp_mem hT t) x v).trans (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (weight_mono (min_le_right _ _) _) (Real.exp_pos _).le hM)
  obtain ⟨τ, hτ, hsmall⟩ := exists_time (E := E) M hb
  rw [abs_of_nonneg hM] at hsmall
  have main : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ n * τ → ∀ x v, F t x v = G t x v := by
    intro n
    induction n with
    | zero =>
      intro t ht htn x v
      have : t = 0 := le_antisymm (by simpa using htn) ht.1
      subst this
      rw [hf'.eq 0 ht, hg'.eq 0 ht]; simp
    | succ n ih =>
      intro t ht htn x v
      by_cases hle : t ≤ n * τ
      · exact ih t ht hle x v
      push Not at hle
      set t₀ : ℝ := n * τ with ht₀
      have h00 : 0 ≤ t₀ := by positivity
      have hw : ∀ s, t₀ ≤ s → s ≤ t₀ + τ → ∀ r : ℝ, Real.exp (-b * r ^ 2) ≤ Real.exp (-wt b τ t₀ s * r ^ 2) :=
        fun s a1 a2 r => weight_mono (wt_mem hb hτ a1 a2).2 r
      have hlast : t ≤ t₀ + τ := by rw [ht₀]; push_cast at htn; linarith
      have key : ∀ k : ℕ, ∀ s, t₀ ≤ s → s ≤ t → ∀ x v,
          |F s x v - G s x v| ≤ 2 * M * (1 / 2) ^ k * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2) := by
        intro k
        induction k with
        | zero =>
          intro s a1 a2 x v
          have a3 := hw s a1 (a2.trans hlast) ‖v‖
          refine (abs_sub _ _).trans ((add_le_add (bF s x v) (bG s x v)).trans ?_)
          rw [pow_zero, mul_one]
          nlinarith [mul_le_mul_of_nonneg_left a3 hM]
        | succ k ihk =>
          intro s a1 a2 x v
          have hs : s ∈ Icc 0 T := ⟨h00.trans a1, a2.trans ht.2⟩
          have hsτ := a2.trans hlast
          have up : ∀ {H : ℝ → E → E → ℝ}, (∀ t x v, |H t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2)) →
              ∀ σ ∈ Icc t₀ s, ∀ x v, |H σ x v| ≤ M * Real.exp (-wt b τ t₀ σ * ‖v‖ ^ 2) := fun hH σ hσ x v =>
            (hH σ x v).trans (mul_le_mul_of_nonneg_left (hw σ hσ.1 (hσ.2.trans hsτ) _) hM)
          have st := step hb hτ a1 hsτ hb cf cg bF bG (up bF) (up bG)
            (fun σ hσ => ihk σ hσ.1 (hσ.2.trans a2)) x v
          have i1 := fun a c => (traj_continuous' hb cf bF s x v).intervalIntegrable (μ := volume) a c
          have i2 := fun a c => (traj_continuous' hb cg bG s x v).intervalIntegrable (μ := volume) a c
          have e0 : ∫ σ in (0 : ℝ)..t₀, Q (F σ (x - (s - σ) • v)) v = ∫ σ in (0 : ℝ)..t₀, Q (G σ (x - (s - σ) • v)) v := by
            refine intervalIntegral.integral_congr fun σ hσ => ?_
            rw [uIcc_of_le h00] at hσ
            have : F σ (x - (s - σ) • v) = G σ (x - (s - σ) • v) :=
              funext fun w => ih σ ⟨hσ.1, (hσ.2.trans a1).trans hs.2⟩ hσ.2 _ w
            simp only [this]
          have e1 : F s x v - G s x v = (∫ σ in t₀..s, Q (F σ (x - (s - σ) • v)) v) -
              ∫ σ in t₀..s, Q (G σ (x - (s - σ) • v)) v := by
            have f1 := hf'.eq s hs x v
            have g1 := hg'.eq s hs x v
            rw [← intervalIntegral.integral_add_adjacent_intervals (i1 0 t₀) (i1 t₀ s)] at f1
            rw [← intervalIntegral.integral_add_adjacent_intervals (i2 0 t₀) (i2 t₀ s)] at g1
            change F s x v = _ at f1
            change G s x v = _ at g1
            rw [f1, g1, e0]; ring
          rw [e1]
          refine st.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          calc _ = (M * A E (b / 2) * (2 * τ + τ / (2 * b))) * (2 * M * (1 / 2) ^ k) := by ring
            _ ≤ 1 / 2 * (2 * M * (1 / 2) ^ k) := mul_le_mul_of_nonneg_right hsmall (by positivity)
            _ = _ := by rw [pow_succ]; ring
      have h3 : |F t x v - G t x v| ≤ 0 := le_zero_of_halving
        (C := 2 * M * Real.exp (-wt b τ t₀ t * ‖v‖ ^ 2)) fun k => (key k t hle.le le_rfl x v).trans_eq (by ring)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)
  intro x v
  obtain ⟨n, hn⟩ := exists_nat_ge (t / τ)
  have := main n t ht ((div_le_iff₀ hτ).mp hn) x v
  simpa [hF, hG, clamp_eq ht] using this

/-! ## Free trajectories -/

/-- Increments along a free trajectory. -/
theorem IsMild.along {T : ℝ} {f₀ : E → E → ℝ} {f : ℝ → E → E → ℝ} (h : IsMild T f₀ f) {s : ℝ} (hs : s ∈ Icc 0 T)
    (x v : E) : f s (x + s • v) v = f₀ x v + ∫ σ in (0 : ℝ)..s, Q (f σ (x + σ • v)) v := by
  rw [h.eq s hs, add_sub_cancel_right]
  congr 1
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have : x + s • v - (s - σ) • v = x + σ • v := by module
  simp only [this]

theorem along_continuous {f : ℝ → E → E → ℝ} {M b : ℝ} (hb : 0 < b)
    (cf : Continuous fun q : ℝ × E × E => f q.1 q.2.1 q.2.2) (hf : ∀ t x v, |f t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2))
    (x v : E) : Continuous fun s => Q (f s (x + s • v)) v := by
  have h := traj_continuous' hb cf hf 0 x v
  simpa [sub_eq_add_neg] using h

/-- **The Boltzmann equation** along free trajectories. -/
theorem mild_deriv {T : ℝ} {f₀ : E → E → ℝ} {f : ℝ → E → E → ℝ} (h : IsMild T f₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x v : E) : HasDerivAt (fun s => f s (x + s • v) v) (Q (f t (x + t • v)) v) t := by
  have hT := ht.1.le.trans ht.2.le
  obtain ⟨cf, hf'⟩ := h.extend hT
  obtain ⟨M, b, hb, hM⟩ := h.bound
  have hc := along_continuous (f := fun t => f (clamp T t)) hb cf (fun t => hM _ (clamp_mem hT t)) x v
  have h1 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (f₀ x v)
  simp only [clamp_eq (Ioo_subset_Icc_self ht)] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have := hf'.along (Ioo_subset_Icc_self hs) x v
  simpa only [clamp_eq (Ioo_subset_Icc_self hs)] using this

/-! ## Positivity -/

/-- **Nonnegative data give nonnegative solutions.** -/
theorem mild_nonneg {T : ℝ} {f₀ : E → E → ℝ} {f : ℝ → E → E → ℝ} (h : IsMild T f₀ f) (h0 : ∀ x v, 0 ≤ f₀ x v) :
    ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v := by
  intro t ht
  have hT := ht.1.trans ht.2
  obtain ⟨cf, hf'⟩ := h.extend hT
  obtain ⟨M₁, b, hb, h₁⟩ := h.bound
  set F : ℝ → E → E → ℝ := fun t => f (clamp T t) with hF
  set M := |M₁|
  have hM : 0 ≤ M := abs_nonneg _
  have bF : ∀ t x v, |F t x v| ≤ M * Real.exp (-b * ‖v‖ ^ 2) := fun t x v =>
    (h₁ _ (clamp_mem hT t) x v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  obtain ⟨τ, hτ, hsmall⟩ := exists_time (E := E) M hb
  rw [abs_of_nonneg hM] at hsmall
  have main : ∀ n : ℕ, ∀ t ∈ Icc 0 T, t ≤ n * τ → ∀ x v, 0 ≤ F t x v := by
    intro n
    induction n with
    | zero =>
      intro t ht htn x v
      have : t = 0 := le_antisymm (by simpa using htn) ht.1
      subst this
      rw [hf'.eq 0 ht]; simpa using h0 x v
    | succ n ih =>
      intro t ht htn x v
      by_cases hle : t ≤ n * τ
      · exact ih t ht hle x v
      push Not at hle
      set t₀ : ℝ := n * τ with ht₀
      have h00 : 0 ≤ t₀ := by positivity
      have hw : ∀ s, t₀ ≤ s → s ≤ t₀ + τ → ∀ r : ℝ, Real.exp (-b * r ^ 2) ≤ Real.exp (-wt b τ t₀ s * r ^ 2) :=
        fun s a1 a2 r => weight_mono (wt_mem hb hτ a1 a2).2 r
      have hlast : t ≤ t₀ + τ := by rw [ht₀]; push_cast at htn; linarith
      have key : ∀ k : ℕ, ∀ s, t₀ ≤ s → s ≤ t → ∀ x v,
          -(M * (1 / 2) ^ k * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2)) ≤ F s x v := by
        intro k
        induction k with
        | zero =>
          intro s a1 a2 x v
          have a3 := mul_le_mul_of_nonneg_left (hw s a1 (a2.trans hlast) ‖v‖) hM
          have a4 := (abs_le.mp (bF s x v)).1
          rw [pow_zero, mul_one]; linarith
        | succ k ihk =>
          intro s a1 a2 x v
          by_cases hpos : 0 ≤ F s x v
          · exact (neg_nonpos.mpr (by positivity)).trans hpos
          push Not at hpos
          have hsT : s ≤ T := a2.trans ht.2
          have hsτ := a2.trans hlast
          -- follow the trajectory back to the last time with a nonnegative value
          set y := x - s • v with hy
          set φ : ℝ → ℝ := fun σ => F σ (y + σ • v) v with hφ
          have cφ : Continuous φ := cf.comp (by fun_prop : Continuous fun σ : ℝ => (σ, y + σ • v, v))
          have hφs : φ s = F s x v := by simp [hφ, hy]
          have hφ0 : 0 ≤ φ t₀ := ih t₀ ⟨h00, a1.trans hsT⟩ le_rfl _ _
          obtain ⟨t₁, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const cφ) :
            IsCompact (Icc t₀ s ∩ {σ | 0 ≤ φ σ})).exists_isGreatest ⟨t₀, ⟨le_rfl, a1⟩, hφ0⟩
          have hneg : ∀ σ ∈ Ioo t₁ s, φ σ ≤ 0 := fun σ hσ => by
            by_contra hc
            push Not at hc
            exact absurd (b4 ⟨⟨b1.trans hσ.1.le, hσ.2.le⟩, hc.le⟩) (not_le.mpr hσ.1)
          have cQ := along_continuous hb cf bF y v
          have e1 : φ s = φ t₁ + ∫ σ in t₁..s, Q (F σ (y + σ • v)) v := by
            have f1 := hf'.along ⟨h00.trans a1, hsT⟩ y v
            have f2 := hf'.along ⟨h00.trans b1, b2.trans hsT⟩ y v
            change φ s = _ at f1
            change φ t₁ = _ at f2
            rw [f1, f2, add_assoc, intervalIntegral.integral_add_adjacent_intervals (cQ.intervalIntegrable _ _)
              (cQ.intervalIntegrable _ _)]
          set D := M * (1 / 2) ^ k
          have hD : 0 ≤ D := by positivity
          have hA := A_nonneg (E := E) (b / 2)
          let W : ℝ → ℝ := fun σ => M * D * A E (b / 2) * ((1 + ‖v‖) * Real.exp (-wt b τ t₀ σ * ‖v‖ ^ 2))
          have cW : Continuous W := by simp only [W, wt]; fun_prop
          have e2 : ∫ σ in t₁..s, -Q (F σ (y + σ • v)) v ≤ ∫ σ in t₁..s, W σ := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo b2 (cQ.neg.intervalIntegrable _ _)
              (cW.intervalIntegrable _ _) fun σ hσ => ?_
            have g1 : t₀ ≤ σ := b1.trans hσ.1.le
            have g2 := hσ.2.le
            exact Q_lower (half_pos hb) (wt_mem hb hτ g1 (g2.trans hsτ)).1
              (cf.comp (by fun_prop : Continuous fun w : E => (σ, y + σ • v, w)))
              (fun w => (bF σ _ w).trans (mul_le_mul_of_nonneg_left (hw σ g1 (g2.trans hsτ) _) hM)) hD
              (fun w => ihk σ g1 (g2.trans a2) _ w) (hneg σ hσ)
          have e3 : ∫ σ in t₁..s, W σ ≤ ∫ σ in t₀..s, W σ :=
            intervalIntegral.integral_mono_interval b1 b2 le_rfl (Eventually.of_forall fun σ => by
              simp only [W, Pi.zero_apply]; positivity) (cW.intervalIntegrable _ _)
          have e4 : ∫ σ in t₀..s, W σ ≤ M * D * A E (b / 2) *
              ((2 * τ + τ / (2 * b)) * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2)) := by
            simp only [W]
            rw [intervalIntegral.integral_const_mul]
            exact mul_le_mul_of_nonneg_left (volterra hb hτ a1 hsτ) (by positivity)
          have e5 : M * D * A E (b / 2) * ((2 * τ + τ / (2 * b)) * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2)) ≤
              M * (1 / 2) ^ (k + 1) * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2) := by
            calc _ = (M * A E (b / 2) * (2 * τ + τ / (2 * b))) * (D * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2)) := by ring
              _ ≤ 1 / 2 * (D * Real.exp (-wt b τ t₀ s * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
              _ = _ := by rw [pow_succ]; ring
          rw [intervalIntegral.integral_neg] at e2
          have b3' : 0 ≤ φ t₁ := b3
          rw [← hφs, e1]
          linarith
      have h3 : -F t x v ≤ 0 := le_zero_of_halving
        (C := M * Real.exp (-wt b τ t₀ t * ‖v‖ ^ 2)) fun k => by
          have := key k t hle.le le_rfl x v
          have e : M * Real.exp (-wt b τ t₀ t * ‖v‖ ^ 2) * (1 / 2) ^ k =
            M * (1 / 2) ^ k * Real.exp (-wt b τ t₀ t * ‖v‖ ^ 2) := by ring
          rw [e]; linarith
      linarith
  intro x v
  obtain ⟨n, hn⟩ := exists_nat_ge (t / τ)
  have := main n t ht ((div_le_iff₀ hτ).mp hn) x v
  simpa [hF, clamp_eq ht] using this

/-! ## Existence -/

/-- **Local existence.** The time `T` depends only on the bound of the data. -/
theorem exists_mild (M : ℝ) {β : ℝ} (hβ : 0 < β) : ∃ T : ℝ, 0 < T ∧ ∀ f₀ : E → E → ℝ,
    Continuous (fun q : E × E => f₀ q.1 q.2) → (∀ x v, |f₀ x v| ≤ M * Real.exp (-β * ‖v‖ ^ 2)) →
    ∃ f, IsMild T f₀ f ∧ ∀ t ∈ Icc 0 T, ∀ x v, |f t x v| ≤ (2 * |M| + 1) * Real.exp (-(β / 2) * ‖v‖ ^ 2) := by
  set R := 2 * |M| + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨T, hT, hsmall⟩ := exists_time (E := E) R hβ
  rw [abs_of_pos hR0] at hsmall
  refine ⟨T, hT, fun f₀ c₀ h₀ => ?_⟩
  let w : ℝ → ℝ := fun t => wt β T 0 (clamp T t)
  have hw : ∀ t, β / 2 ≤ w t ∧ w t ≤ β := fun t =>
    wt_mem hβ hT (clamp_mem hT.le t).1 (by rw [zero_add]; exact (clamp_mem hT.le t).2)
  have hwc : Continuous w := by
    have := clamp_continuous T
    simp only [w, wt]; fun_prop
  -- the density represented by `h`
  let U : ((ℝ × E × E) →ᵇ ℝ) → ℝ → E → E → ℝ := fun h t x v => h (t, x, v) * Real.exp (-w t * ‖v‖ ^ 2)
  have cU : ∀ h, Continuous fun q : (ℝ × E × E) => U h q.1 q.2.1 q.2.2 := fun h => by
    have := h.continuous
    exact (h.continuous.comp (by fun_prop : Continuous fun q : (ℝ × E × E) => (q.1, q.2.1, q.2.2))).mul (by fun_prop)
  have bU : ∀ h t x v, |U h t x v| ≤ ‖h‖ * Real.exp (-w t * ‖v‖ ^ 2) := fun h t x v => by
    simp only [U]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm _) (Real.exp_pos _).le
  have bU' : ∀ h t x v, |U h t x v| ≤ ‖h‖ * Real.exp (-(β / 2) * ‖v‖ ^ 2) := fun h t x v =>
    (bU h t x v).trans (mul_le_mul_of_nonneg_left (weight_mono (hw t).1 _) (norm_nonneg h))
  -- the integral term
  let I : ((ℝ × E × E) →ᵇ ℝ) → (ℝ × E × E) → ℝ := fun h q =>
    ∫ s in (0 : ℝ)..clamp T q.1, Q (U h s (q.2.1 - (clamp T q.1 - s) • q.2.2)) q.2.2
  have cI : ∀ h, Continuous (I h) := fun h => duhamel_continuous T (half_pos hβ) (cU h) (bU' h)
  have wclamp : ∀ {t s}, s ∈ Icc 0 (clamp T t) → w s = wt β T 0 s := fun {t s} hs => by
    simp only [w]; rw [clamp_eq ⟨hs.1, hs.2.trans (clamp_mem hT.le t).2⟩]
  have dI : ∀ (h k : (ℝ × E × E) →ᵇ ℝ) (N D : ℝ), ‖h‖ ≤ N → ‖k‖ ≤ N → ‖h - k‖ ≤ D → ∀ q : (ℝ × E × E),
      |I h q - I k q| ≤ N * D * A E (β / 2) * (2 * T + T / (2 * β)) * Real.exp (-w q.1 * ‖q.2.2‖ ^ 2) := by
    intro h k N D hN kN hD q
    have hcl := clamp_mem hT.le q.1
    have g : ∀ {h : (ℝ × E × E) →ᵇ ℝ}, ‖h‖ ≤ N → ∀ t x v, |U h t x v| ≤ N * Real.exp (-(β / 2) * ‖v‖ ^ 2) :=
      fun hN t x v => (bU' _ t x v).trans (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le)
    have g' : ∀ {h : (ℝ × E × E) →ᵇ ℝ}, ‖h‖ ≤ N → ∀ s ∈ Icc 0 (clamp T q.1), ∀ x v,
        |U h s x v| ≤ N * Real.exp (-wt β T 0 s * ‖v‖ ^ 2) := fun hN s hs x v => by
      rw [← wclamp hs]
      exact (bU _ s x v).trans (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le)
    refine step hβ hT hcl.1 (by rw [zero_add]; exact hcl.2) (half_pos hβ) (cU h) (cU k) (g hN) (g kN) (g' hN) (g' kN)
      (fun s hs x v => ?_) q.2.1 q.2.2
    rw [← wclamp hs]
    have : U h s x v - U k s x v = U (h - k) s x v := by simp only [U, BoundedContinuousFunction.sub_apply]; ring
    rw [this]
    exact (bU _ s x v).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
  have I0 : ∀ q, I 0 q = 0 := fun q => by
    have : ∀ s x, U 0 s x = fun _ => 0 := fun s x => funext fun v => by simp [U]
    simp [I, this, Q, J]
  have bI : ∀ h q, |I h q| ≤ ‖h‖ * ‖h‖ * A E (β / 2) * (2 * T + T / (2 * β)) * Real.exp (-w q.1 * ‖q.2.2‖ ^ 2) :=
    fun h q => by
      have := dI h 0 ‖h‖ ‖h‖ le_rfl (by simp) (by simp) q
      rwa [I0, sub_zero] at this
  -- the fixed point map
  let P : ((ℝ × E × E) →ᵇ ℝ) → (ℝ × E × E) → ℝ := fun h q =>
    Real.exp (w q.1 * ‖q.2.2‖ ^ 2) * (f₀ (q.2.1 - clamp T q.1 • q.2.2) q.2.2 + I h q)
  have hexp : ∀ q : (ℝ × E × E), Real.exp (w q.1 * ‖q.2.2‖ ^ 2) * Real.exp (-w q.1 * ‖q.2.2‖ ^ 2) = 1 := fun q => by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have cP : ∀ h, Continuous (P h) := fun h => by
    have h1 : Continuous fun q : (ℝ × E × E) => f₀ (q.2.1 - clamp T q.1 • q.2.2) q.2.2 := by
      have := clamp_continuous T
      exact c₀.comp (by fun_prop : Continuous fun q : (ℝ × E × E) => (q.2.1 - clamp T q.1 • q.2.2, q.2.2))
    exact (by fun_prop : Continuous fun q : ℝ × E × E => Real.exp (w q.1 * ‖q.2.2‖ ^ 2)).mul (h1.add (cI h))
  have dP : ∀ q : (ℝ × E × E), ∀ a C, |a| ≤ C * Real.exp (-w q.1 * ‖q.2.2‖ ^ 2) → |Real.exp (w q.1 * ‖q.2.2‖ ^ 2) * a| ≤ C :=
    fun q a C ha => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans_eq ?_
      linear_combination C * hexp q
  have bP : ∀ h q, |P h q| ≤ |M| + ‖h‖ * ‖h‖ * A E (β / 2) * (2 * T + T / (2 * β)) := fun h q => by
    refine dP q _ _ ((abs_add_le _ _).trans ?_)
    rw [add_mul]
    refine add_le_add ((h₀ _ _).trans ?_) (bI h q)
    exact mul_le_mul (le_abs_self _) (weight_mono (hw q.1).2 _) (Real.exp_pos _).le (abs_nonneg _)
  let Ψ : ((ℝ × E × E) →ᵇ ℝ) → ((ℝ × E × E) →ᵇ ℝ) := fun h => BoundedContinuousFunction.ofNormedAddCommGroup (P h) (cP h) _ (bP h)
  have hmaps : MapsTo Ψ (closedBall 0 R) (closedBall 0 R) := fun h hh => by
    rw [mem_closedBall_zero_iff] at hh ⊢
    refine (BoundedContinuousFunction.norm_le hR0.le).mpr fun q => (bP h q).trans ?_
    have hA := A_nonneg (E := E) (β / 2)
    have h1 : ‖h‖ * ‖h‖ * A E (β / 2) * (2 * T + T / (2 * β)) ≤ R * R * A E (β / 2) * (2 * T + T / (2 * β)) := by
      gcongr
    have h2 : R * R * A E (β / 2) * (2 * T + T / (2 * β)) ≤ R * (1 / 2) := by
      refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hsmall hR0.le); ring
    rw [hR] at h2 ⊢; rw [hR] at h1; linarith
  have hlip : LipschitzWith (1 / 2 : NNReal) (hmaps.restrict Ψ _ _) := by
    refine LipschitzWith.of_dist_le_mul fun h k => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply]
    have hh := mem_closedBall_zero_iff.mp h.2
    have hk := mem_closedBall_zero_iff.mp k.2
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun q => ?_
    have e : Ψ h.1 q - Ψ k.1 q = Real.exp (w q.1 * ‖q.2.2‖ ^ 2) * (I h.1 q - I k.1 q) := by
      change P h.1 q - P k.1 q = _
      simp only [P]; ring
    rw [Real.dist_eq, e]
    refine (dP q _ _ (dI h.1 k.1 R (dist h.1 k.1) hh hk (dist_eq_norm _ _).ge q)).trans ?_
    calc _ = (R * A E (β / 2) * (2 * T + T / (2 * β))) * dist h.1 k.1 := by ring
      _ ≤ 1 / 2 * dist h.1 k.1 := mul_le_mul_of_nonneg_right hsmall dist_nonneg
      _ = _ := by norm_num
  obtain ⟨h, hh, hfix, -⟩ := ContractingWith.exists_fixedPoint' (K := 1 / 2) isClosed_closedBall.isComplete hmaps
    ⟨by rw [← NNReal.coe_lt_coe]; norm_num, hlip⟩ (mem_closedBall_self hR0.le) (edist_ne_top _ _)
  have hh' := mem_closedBall_zero_iff.mp hh
  have hb : ∀ t x v, |U h t x v| ≤ R * Real.exp (-(β / 2) * ‖v‖ ^ 2) := fun t x v =>
    (bU' h t x v).trans (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le)
  refine ⟨U h, ⟨(cU h).continuousOn, ⟨R, β / 2, half_pos hβ, fun t _ => hb t⟩, fun t ht x v => ?_⟩, fun t _ => hb t⟩
  have h1 : h (t, x, v) = P h (t, x, v) := by
    conv_lhs => rw [← show Ψ h = h from hfix]
    rfl
  change h (t, x, v) * Real.exp (-w t * ‖v‖ ^ 2) = _
  have h2 := hexp (t, x, v)
  simp only at h2
  rw [h1]
  simp only [P, I, clamp_eq ht]
  linear_combination (f₀ (x - t • v) v + ∫ s in (0 : ℝ)..t, Q (U h s (x - (t - s) • v)) v) * h2

end Measure

end PhysChem.Kinetic
