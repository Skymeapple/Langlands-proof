import PhysChem.Collision

/-!
# The hard sphere collision operator and the H-theorem

`Q f v = ∫∫ |⟨v - w, ω⟩| (f(v') f(w') - f(v) f(w)) dω dw` is the collision term of the Boltzmann equation, with
`(v', w') = collide ω (v, w)` and `ω` on the whole unit sphere.

* `Q_integrable`: the integral converges absolutely at every `v`, for continuous `f` with a Gaussian upper bound.
* `weak_form`, `Q_mass`, `Q_momentum`, `Q_energy`: conservation laws.
* `h_theorem`: `∫ Q(f) log f ≤ 0` for `f` between two Gaussians.
* `h_equality`: in dimension at least two, equality holds exactly for Maxwellians, and these are exactly the
  densities with `Q(f) = 0`.

These are statements about `Q` at a fixed time and position. Solutions of the Boltzmann equation are not constructed.
-/

namespace PhysChem.Kinetic

open MeasureTheory Filter Topology Module Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit vectors. -/
abbrev Sph (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

theorem sph_norm (ω : Sph E) : ‖(ω : E)‖ = 1 := by simpa using ω.2

/-- `|⟨v - w, ω⟩| (f(v') f(w') - f(v) f(w))`. -/
def J (f : E → ℝ) (q : Sph E × E × E) : ℝ :=
  |⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ| *
    (f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2 - f q.2.1 * f q.2.2)

/-- Continuous with a Gaussian upper bound. -/
def GaussBdd (f : E → ℝ) : Prop := Continuous f ∧ ∃ C b : ℝ, 0 < b ∧ ∀ v, |f v| ≤ C * Real.exp (-b * ‖v‖ ^ 2)

/-- Continuous with at most quadratic growth. -/
def QuadBdd (φ : E → ℝ) : Prop := Continuous φ ∧ ∃ K : ℝ, ∀ v, |φ v| ≤ K * (1 + ‖v‖ ^ 2)

/-- A continuous density between two Gaussians. -/
def IsState (f : E → ℝ) : Prop := GaussBdd f ∧ ∃ c g : ℝ, 0 < c ∧ ∀ v, c * Real.exp (-g * ‖v‖ ^ 2) ≤ f v

theorem IsState.pos {f : E → ℝ} (h : IsState f) (v : E) : 0 < f v := by
  obtain ⟨-, c, g, hc, h⟩ := h
  exact (mul_pos hc (Real.exp_pos _)).trans_le (h v)

/-- The logarithm of a state grows at most quadratically. -/
theorem IsState.log {f : E → ℝ} (h : IsState f) : QuadBdd fun v => Real.log (f v) := by
  have hp := h.pos
  obtain ⟨⟨hf, C, b, hb, h1⟩, c, g, hc, h2⟩ := h
  refine ⟨hf.log fun v => (hp v).ne', |Real.log C| + |Real.log c| + |g|, fun v => ?_⟩
  have hC : 0 < C := pos_of_mul_pos_left ((hp v).trans_le ((le_abs_self _).trans (h1 v))) (Real.exp_pos _).le
  have h3 := Real.log_le_log (hp v) ((le_abs_self _).trans (h1 v))
  have h4 := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (h2 v)
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
  have hn := sq_nonneg ‖v‖
  have e1 := mul_nonneg (abs_nonneg (Real.log C)) hn
  have e2 := mul_nonneg (abs_nonneg (Real.log c)) hn
  have e3 := mul_le_mul_of_nonneg_right (le_abs_self g) hn
  have e4 := mul_nonneg hb.le hn
  rw [abs_le]
  constructor <;>
    nlinarith [le_abs_self (Real.log C), neg_abs_le (Real.log c), abs_nonneg g, abs_nonneg (Real.log C),
      abs_nonneg (Real.log c)]

/-- Sums of states are states. -/
theorem IsState.add {f g : E → ℝ} (hf : IsState f) (hg : IsState g) : IsState fun v => f v + g v := by
  have p1 := hf.pos
  have p2 := hg.pos
  obtain ⟨⟨c1, C, b, hb, h1⟩, c, a, hc, h2⟩ := hf
  obtain ⟨⟨c2, C', b', hb', h3⟩, -⟩ := hg
  refine ⟨⟨c1.add c2, |C| + |C'|, min b b', lt_min hb hb', fun v => ?_⟩, c, a, hc, fun v => by linarith [h2 v, p2 v]⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ((h1 v).trans ?_) ((h3 v).trans ?_)
  · exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr (by nlinarith [min_le_left b b', sq_nonneg ‖v‖]))
      (Real.exp_pos _).le (abs_nonneg _)
  · exact mul_le_mul (le_abs_self C') (Real.exp_le_exp.mpr (by nlinarith [min_le_right b b', sq_nonneg ‖v‖]))
      (Real.exp_pos _).le (abs_nonneg _)

/-! ## Symmetries of the kernel -/

/-- Exchange velocities before and after the collision. -/
def flip (q : Sph E × E × E) : Sph E × E × E := (q.1, collide (q.1 : E) q.2)

/-- Exchange the two particles. -/
def exch (q : Sph E × E × E) : Sph E × E × E := (q.1, q.2.swap)

theorem J_flip (f : E → ℝ) (q : Sph E × E × E) : J f (flip q) = -J f q := by
  have h1 := collide_approach (sph_norm q.1) q.2
  have h2 := collide_collide (sph_norm q.1) q.2
  simp only [J, flip, h1, h2, abs_neg]; ring

theorem J_exch (f : E → ℝ) (q : Sph E × E × E) : J f (exch q) = J f q := by
  have h1 : ⟪q.2.2 - q.2.1, (q.1 : E)⟫_ℝ = -⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ := by rw [← neg_sub, inner_neg_left]
  simp only [J, exch, collide_swap, Prod.fst_swap, Prod.snd_swap, h1, abs_neg]; ring

theorem flip_continuous : Continuous (flip (E := E)) := by unfold flip collide; fun_prop

theorem J_continuous {f : E → ℝ} (hf : Continuous f) : Continuous (J f) := by unfold J collide; fun_prop

/-! ## Bounds -/

theorem collide_fst_le (ω : Sph E) (p : E × E) : ‖(collide (ω : E) p).1‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have := collide_energy (sph_norm ω) p
  linarith [sq_nonneg ‖(collide (ω : E) p).2‖]

theorem J_bound {f : E → ℝ} {C b : ℝ} (h : ∀ v, |f v| ≤ C * Real.exp (-b * ‖v‖ ^ 2)) (q : Sph E × E × E) :
    |J f q| ≤ 2 * C ^ 2 * ((1 + (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)) * Real.exp (-b * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2))) := by
  have h1 : ∀ v w, |f v * f w| ≤ C ^ 2 * Real.exp (-b * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := fun v w => by
    rw [abs_mul]
    refine (mul_le_mul (h v) (h w) (abs_nonneg _) ((abs_nonneg _).trans (h v))).trans_eq ?_
    rw [mul_add, Real.exp_add]; ring
  have h2 := h1 (collide (q.1 : E) q.2).1 (collide (q.1 : E) q.2).2
  rw [collide_energy (sph_norm q.1)] at h2
  have h3 := h1 q.2.1 q.2.2
  have h4 : |⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ| ≤ 1 + (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) := by
    have a1 := abs_real_inner_le_norm (q.2.1 - q.2.2) (q.1 : E)
    rw [sph_norm, mul_one] at a1
    nlinarith [norm_sub_le q.2.1 q.2.2, sq_nonneg (‖q.2.1‖ - 1), sq_nonneg (‖q.2.2‖ - 1)]
  rw [J, abs_mul, abs_abs]
  refine (mul_le_mul h4 ((abs_sub _ _).trans (add_le_add h2 h3)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- Polynomial factors are absorbed by the Gaussian. -/
theorem absorb {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    (1 + r) ^ 2 * Real.exp (-b * r) ≤ (1 + 4 / b) ^ 2 * Real.exp (-(b / 2) * r) := by
  have h1 : 1 + r ≤ (1 + 4 / b) * Real.exp (b / 4 * r) := by
    have h2 := Real.add_one_le_exp (b / 4 * r)
    have h3 : 0 < 4 / b := by positivity
    have h4 : 1 + r ≤ (1 + 4 / b) * (b / 4 * r + 1) := by
      have : (1 + 4 / b) * (b / 4 * r + 1) = 1 + r + (4 / b + b / 4 * r) := by field_simp; ring
      rw [this]; linarith [(by positivity : 0 ≤ b / 4 * r)]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 2; push_cast; ring

theorem J_mul_bound {f : E → ℝ} {C b K : ℝ} (hb : 0 < b) (h : ∀ v, |f v| ≤ C * Real.exp (-b * ‖v‖ ^ 2))
    (q : Sph E × E × E) {t : ℝ} (ht : |t| ≤ K * (1 + (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2))) :
    |J f q * t| ≤ 2 * C ^ 2 * K * (1 + 4 / b) ^ 2 * Real.exp (-(b / 2) * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)) := by
  have hr : 0 ≤ ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2 := by positivity
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ht) (by positivity)
  rw [abs_mul]
  calc _ ≤ _ := mul_le_mul (J_bound h q) ht (abs_nonneg _) (by positivity)
    _ = 2 * C ^ 2 * K * ((1 + (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)) ^ 2 * Real.exp (-b * (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2))) := by ring
    _ ≤ _ := by
      rw [mul_assoc (2 * C ^ 2 * K)]
      exact mul_le_mul_of_nonneg_left (absorb hb hr) (by positivity)

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Surface measure on the unit sphere. -/
noncomputable def sph : Measure (Sph E) := (volume : Measure E).toSphere

instance : IsFiniteMeasure (sph (E := E)) := by unfold sph; infer_instance

instance : (sph (E := E)).IsOpenPosMeasure := by unfold sph; infer_instance

/-- **The collision operator.** -/
noncomputable def Q (f : E → ℝ) (v : E) : ℝ := ∫ q : E × Sph E, J f (q.2, v, q.1) ∂(volume.prod sph)

/-- The measure `dω dv dw`. -/
noncomputable def mu : Measure (Sph E × E × E) := sph.prod (volume.prod volume)

theorem flip_measurePreserving : MeasurePreserving (flip (E := E)) mu mu := by
  refine (MeasurePreserving.id (sph (E := E))).skew_product
    (g := fun ω p => collide (ω : E) p) (collide_continuous.comp (by fun_prop :
      Continuous fun q : Sph E × E × E => ((q.1 : E), q.2))).measurable (Eventually.of_forall fun ω => ?_)
  exact (collide_measurePreserving (sph_norm ω)).map_eq

theorem exch_measurePreserving : MeasurePreserving (exch (E := E)) mu mu :=
  (MeasurePreserving.id _).prod Measure.measurePreserving_swap

theorem gauss_integrable {b : ℝ} (hb : 0 < b) : Integrable fun v : E => Real.exp (-b * ‖v‖ ^ 2) := by
  by_contra h
  have h1 := integral_undef h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at h1
  exact (Real.rpow_pos_of_pos (by positivity) _).ne' h1

theorem J_mul_integrable {f : E → ℝ} (hf : GaussBdd f) {t : Sph E × E × E → ℝ} (htc : Continuous t) {K : ℝ}
    (ht : ∀ q, |t q| ≤ K * (1 + (‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2))) : Integrable (fun q => J f q * t q) mu := by
  obtain ⟨hc, C, b, hb, h⟩ := hf
  have h1 : Integrable (fun p : E × E => Real.exp (-(b / 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) (volume.prod volume) := by
    refine ((gauss_integrable (half_pos hb)).mul_prod (gauss_integrable (half_pos hb))).congr
      (Eventually.of_forall fun p => ?_)
    simp only; rw [mul_add, Real.exp_add]
  refine ((h1.comp_snd sph).const_mul (2 * C ^ 2 * K * (1 + 4 / b) ^ 2)).mono'
    ((J_continuous hc).mul htc).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  exact J_mul_bound hb h q (ht q)

/-- The integral defining `Q f v` converges absolutely for every `v`. -/
theorem Q_integrable {f : E → ℝ} (hf : GaussBdd f) (v : E) :
    Integrable (fun q : E × Sph E => J f (q.2, v, q.1)) (volume.prod sph) := by
  obtain ⟨hc, C, b, hb, h⟩ := hf
  refine (((gauss_integrable (E := E) (half_pos hb)).comp_fst sph).const_mul
    (2 * C ^ 2 * 1 * (1 + 4 / b) ^ 2 * Real.exp (-(b / 2) * ‖v‖ ^ 2))).mono'
    ((J_continuous hc).comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have h1 := J_mul_bound (K := 1) hb h (q.2, v, q.1) (t := 1) (by
    rw [abs_one, one_mul]; linarith [(by positivity : 0 ≤ ‖v‖ ^ 2 + ‖q.1‖ ^ 2)])
  rw [mul_one] at h1
  refine h1.trans_eq ?_
  simp only
  rw [mul_add, Real.exp_add]; ring

theorem integral_Q {f φ : E → ℝ} (hf : GaussBdd f) (hφ : QuadBdd φ) :
    Integrable (fun v => Q f v * φ v) ∧ ∫ v, Q f v * φ v = ∫ q, J f q * φ q.2.1 ∂mu := by
  obtain ⟨hφc, K, hK⟩ := hφ
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have h1 : Integrable (fun q => J f q * φ q.2.1) mu := J_mul_integrable hf (by fun_prop) (K := K) fun q =>
    (hK _).trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖q.2.2‖]) hK0)
  -- reorder the variables
  have m1 : MeasurePreserving (Prod.swap : (E × E) × Sph E → Sph E × E × E) ((volume.prod volume).prod sph) mu :=
    Measure.measurePreserving_swap
  have m2 := (measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E) (sph (E := E))).symm
  have m3 := m1.comp m2
  have h2 : Integrable (fun q : E × E × Sph E => J f (q.2.2, q.1, q.2.1) * φ q.1)
      (volume.prod (volume.prod sph)) := m3.integrable_comp_of_integrable h1
  have h3 : ∫ q, J f q * φ q.2.1 ∂mu = ∫ q : E × E × Sph E, J f (q.2.2, q.1, q.2.1) * φ q.1
      ∂(volume.prod (volume.prod sph)) := by
    rw [← m3.map_eq, integral_map m3.measurable.aemeasurable (by rw [m3.map_eq]; exact h1.aestronglyMeasurable)]
    rfl
  have h4 : ∀ v, ∫ q : E × Sph E, J f (q.2, v, q.1) * φ v ∂(volume.prod sph) = Q f v * φ v := fun v =>
    integral_mul_const _ _
  refine ⟨h2.integral_prod_left.congr (Eventually.of_forall h4), ?_⟩
  rw [h3, integral_prod _ h2]
  exact (integral_congr_ae (Eventually.of_forall h4)).symm

/-- **Weak form of the collision operator.** -/
theorem weak_form {f φ : E → ℝ} (hf : GaussBdd f) (hφ : QuadBdd φ) :
    ∫ v, Q f v * φ v = -(1 / 4) * ∫ q, J f q *
      (φ (collide (q.1 : E) q.2).1 + φ (collide (q.1 : E) q.2).2 - (φ q.2.1 + φ q.2.2)) ∂mu := by
  have hq := (integral_Q hf hφ).2
  obtain ⟨hφc, K, hK⟩ := hφ
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have i1 : Integrable (fun q => J f q * φ q.2.1) mu := J_mul_integrable hf (by fun_prop) (K := K) fun q =>
    (hK _).trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖q.2.2‖]) hK0)
  have i2 : Integrable (fun q => J f q * φ q.2.2) mu :=
    (exch_measurePreserving.integrable_comp_of_integrable i1).congr (Eventually.of_forall fun q => by
      simp only [Function.comp, J_exch]; rfl)
  have mint : ∀ {T : Sph E × E × E → Sph E × E × E} (_ : MeasurePreserving T mu mu) {F : Sph E × E × E → ℝ}
      (_ : Integrable F mu), ∫ q, F (T q) ∂mu = ∫ q, F q ∂mu := fun {T} hT {F} hF => by
    conv_rhs => rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hF.aestronglyMeasurable)).symm
  have e2 : ∫ q, J f q * φ q.2.2 ∂mu = ∫ q, J f q * φ q.2.1 ∂mu := by
    rw [← mint exch_measurePreserving i1]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp only [J_exch]; rfl)
  have j1 : Integrable (fun q => J f q * φ (collide (q.1 : E) q.2).1) mu :=
    (flip_measurePreserving.integrable_comp_of_integrable i1).neg.congr (Eventually.of_forall fun q => by
      simp only [Function.comp, J_flip, Pi.neg_apply, neg_mul, neg_neg]; rfl)
  have j2 : Integrable (fun q => J f q * φ (collide (q.1 : E) q.2).2) mu :=
    (flip_measurePreserving.integrable_comp_of_integrable i2).neg.congr (Eventually.of_forall fun q => by
      simp only [Function.comp, J_flip, Pi.neg_apply, neg_mul, neg_neg]; rfl)
  have e3 : ∫ q, J f q * φ (collide (q.1 : E) q.2).1 ∂mu = -∫ q, J f q * φ q.2.1 ∂mu := by
    rw [← mint flip_measurePreserving i1, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun q => by
      simp only [J_flip, neg_mul, neg_neg]; rfl)
  have e4 : ∫ q, J f q * φ (collide (q.1 : E) q.2).2 ∂mu = -∫ q, J f q * φ q.2.2 ∂mu := by
    rw [← mint flip_measurePreserving i2, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun q => by
      simp only [J_flip, neg_mul, neg_neg]; rfl)
  simp only [mul_sub, mul_add]
  have s1 := integral_sub (j1.add j2) (i1.add i2)
  simp only [Pi.add_apply] at s1
  rw [s1, integral_add j1 j2, integral_add i1 i2, e3, e4, e2, hq]
  ring

/-! ## Conservation laws -/

theorem Q_invariant {f φ : E → ℝ} (hf : GaussBdd f) (hφ : QuadBdd φ) (h : IsInvariant φ) :
    ∫ v, Q f v * φ v = 0 := by
  rw [weak_form hf hφ]
  simp [h _ (sph_norm _)]

theorem quadBdd_quadratic (a : ℝ) (b : E) (c : ℝ) : QuadBdd fun v => a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2 := by
  refine ⟨by fun_prop, |a| + ‖b‖ + |c|, fun v => ?_⟩
  have h1 := abs_real_inner_le_norm b v
  have h2 : |a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2| ≤ |a| + ‖b‖ * ‖v‖ + |c| * ‖v‖ ^ 2 := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul c, abs_of_nonneg (sq_nonneg ‖v‖)]; gcongr
  have h3 : ‖b‖ * ‖v‖ ≤ ‖b‖ * (1 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖ - 1)]) (norm_nonneg b)
  nlinarith [mul_nonneg (abs_nonneg a) (sq_nonneg ‖v‖), abs_nonneg c]

/-- Collisions conserve mass. -/
theorem Q_mass {f : E → ℝ} (hf : GaussBdd f) : ∫ v, Q f v = 0 := by
  simpa using Q_invariant hf (quadBdd_quadratic 1 0 0) (isInvariant_quadratic 1 0 0)

/-- Collisions conserve momentum. -/
theorem Q_momentum {f : E → ℝ} (hf : GaussBdd f) (b : E) : ∫ v, Q f v * ⟪b, v⟫_ℝ = 0 := by
  simpa using Q_invariant hf (quadBdd_quadratic 0 b 0) (isInvariant_quadratic 0 b 0)

/-- Collisions conserve energy. -/
theorem Q_energy {f : E → ℝ} (hf : GaussBdd f) : ∫ v, Q f v * ‖v‖ ^ 2 = 0 := by
  simpa using Q_invariant hf (quadBdd_quadratic 0 0 1) (isInvariant_quadratic 0 0 1)

/-! ## The H-theorem -/

/-- The entropy production density. -/
noncomputable def prodn (f : E → ℝ) (q : Sph E × E × E) : ℝ :=
  J f q * (Real.log (f (collide (q.1 : E) q.2).1) + Real.log (f (collide (q.1 : E) q.2).2) -
    (Real.log (f q.2.1) + Real.log (f q.2.2)))

theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) ∧ ((a - b) * (Real.log a - Real.log b) = 0 → a = b) := by
  rcases lt_trichotomy a b with h | h | h
  · have := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log ha h))
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  · simp [h]
  · have := mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hb h))
    exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prodn_eq {f : E → ℝ} (hp : ∀ v, 0 < f v) (q : Sph E × E × E) :
    prodn f q = |⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ| *
      ((f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2 - f q.2.1 * f q.2.2) *
        (Real.log (f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2) - Real.log (f q.2.1 * f q.2.2))) := by
  rw [prodn, J, Real.log_mul (hp _).ne' (hp _).ne', Real.log_mul (hp _).ne' (hp _).ne', mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prodn_nonneg {f : E → ℝ} (hp : ∀ v, 0 < f v) (q : Sph E × E × E) : 0 ≤ prodn f q := by
  rw [prodn_eq hp]
  exact mul_nonneg (abs_nonneg _) (log_gap (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))).1

/-- **Boltzmann's H-theorem.** -/
theorem h_theorem {f : E → ℝ} (hf : IsState f) : ∫ v, Q f v * Real.log (f v) ≤ 0 := by
  rw [weak_form hf.1 hf.log]
  have := integral_nonneg (μ := mu) (prodn_nonneg hf.pos)
  simp only [prodn] at this
  linarith

/-- Zero entropy production: `log f` is a collision invariant. -/
theorem invariant_of_zero {f : E → ℝ} (hf : IsState f) (h : ∫ v, Q f v * Real.log (f v) = 0) :
    IsInvariant fun v => Real.log (f v) := by
  rw [weak_form hf.1 hf.log] at h
  have h1 : ∫ q, prodn f q ∂mu = 0 := by simp only [prodn]; linarith
  obtain ⟨hlc, K, hK⟩ := hf.log
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have hcont : Continuous fun q : Sph E × E × E => Real.log (f (collide (q.1 : E) q.2).1) +
      Real.log (f (collide (q.1 : E) q.2).2) - (Real.log (f q.2.1) + Real.log (f q.2.2)) := by
    have a : Continuous fun q : Sph E × E × E => collide (q.1 : E) q.2 := by unfold collide; fun_prop
    exact ((hlc.comp a.fst).add (hlc.comp a.snd)).sub ((hlc.comp (by fun_prop)).add (hlc.comp (by fun_prop)))
  have hi : Integrable (prodn f) mu := J_mul_integrable hf.1 hcont (K := 4 * K) fun q => by
    have a1 := abs_le.mp (hK (collide (q.1 : E) q.2).1)
    have a2 := abs_le.mp (hK (collide (q.1 : E) q.2).2)
    have a3 := abs_le.mp (hK q.2.1)
    have a4 := abs_le.mp (hK q.2.2)
    have e := congrArg (K * ·) (collide_energy (sph_norm q.1) q.2)
    have s := mul_nonneg hK0 (by positivity : 0 ≤ ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)
    beta_reduce at a1 a2 a3 a4 e
    rw [abs_le]
    constructor <;> nlinarith
  have hc : Continuous (prodn f) := (J_continuous hf.1.1).mul hcont
  have h2 := (integral_eq_zero_iff_of_nonneg (prodn_nonneg hf.pos) hi).mp h1
  have : (mu (E := E)).IsOpenPosMeasure := by unfold mu; infer_instance
  have h3 : prodn f = 0 := (hc.ae_eq_iff_eq mu continuous_zero).mp h2
  intro ω hω p
  have h4 := congrFun h3 (⟨ω, by simpa using hω⟩, p)
  rw [prodn_eq hf.pos, Pi.zero_apply, mul_eq_zero] at h4
  simp only
  rw [← Real.log_mul (hf.pos _).ne' (hf.pos _).ne', ← Real.log_mul (hf.pos _).ne' (hf.pos _).ne']
  rcases h4 with h4 | h4
  · have h5 : collide ω p = p := by simp only at h4; simp [collide, abs_eq_zero.mp h4]
    rw [h5]
  · rw [(log_gap (mul_pos (hf.pos _) (hf.pos _)) (mul_pos (hf.pos _) (hf.pos _))).2 h4]

/-- `ρ exp(-β |v - u|²)`. -/
noncomputable def maxwellian (ρ β : ℝ) (u v : E) : ℝ := ρ * Real.exp (-β * ‖v - u‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Maxwellians are states. -/
theorem maxwellian_isState {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (u : E) : IsState (maxwellian ρ β u) := by
  have hc : Continuous (maxwellian ρ β u) := by unfold maxwellian; fun_prop
  refine ⟨⟨hc, ρ * Real.exp (β * ‖u‖ ^ 2), β / 2, half_pos hβ, fun v => ?_⟩,
    ρ * Real.exp (-(2 * β) * ‖u‖ ^ 2), 2 * β, by positivity, fun v => ?_⟩
  · rw [maxwellian, abs_of_pos (by positivity), mul_assoc, ← Real.exp_add]
    gcongr
    have h1 : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg v) h1 2, sq_nonneg (‖v - u‖ - ‖u‖)]
    nlinarith
  · rw [maxwellian, mul_assoc, ← Real.exp_add]
    gcongr
    have h2 : ‖v - u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2, sq_nonneg (‖v‖ - ‖u‖)]
    nlinarith

/-- Collisions do not change a Maxwellian. -/
theorem Q_maxwellian (ρ β : ℝ) (u v : E) : Q (maxwellian ρ β u) v = 0 := by
  have h : ∀ q : Sph E × E × E, J (maxwellian ρ β u) q = 0 := fun q => by
    have e : ∀ x y : E, maxwellian ρ β u x * maxwellian ρ β u y =
        ρ ^ 2 * Real.exp (-β * (‖x - u‖ ^ 2 + ‖y - u‖ ^ 2)) := fun x y => by
      rw [maxwellian, maxwellian, mul_add, Real.exp_add]; ring
    have h1 := isInvariant_quadratic (‖u‖ ^ 2) (-(2 : ℝ) • u) 1 q.1 (sph_norm q.1) q.2
    have h2 : ∀ x : E, ‖u‖ ^ 2 + ⟪-(2 : ℝ) • u, x⟫_ℝ + 1 * ‖x‖ ^ 2 = ‖x - u‖ ^ 2 := fun x => by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm]; ring
    simp only [h2] at h1
    rw [J, e, e, h1, sub_self, mul_zero]
  simp [Q, h]

/-- **Equality in the H-theorem.** In dimension at least two, entropy production vanishes exactly for Maxwellians, and
these are exactly the states with `Q(f) = 0`. -/
theorem h_equality (hd : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : IsState f) :
    List.TFAE [∫ v, Q f v * Real.log (f v) = 0, ∀ v, Q f v = 0,
      ∃ (ρ β : ℝ) (u : E), 0 < ρ ∧ 0 < β ∧ f = maxwellian ρ β u] := by
  tfae_have 2 → 1 := fun h => by simp [h]
  tfae_have 3 → 2 := by
    rintro ⟨ρ, β, u, -, -, rfl⟩ v; exact Q_maxwellian ρ β u v
  tfae_have 1 → 3 := fun h => by
    obtain ⟨a, b, c, habc⟩ := collision_invariant hd hf.log.1 (invariant_of_zero hf h)
    have hfe : ∀ v, f v = Real.exp (a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2) := fun v => by
      rw [← habc v, Real.exp_log (hf.pos v)]
    -- the Gaussian bound forces `c < 0`
    have hc : c < 0 := by
      obtain ⟨⟨-, C, d, hd0, hC⟩, -⟩ := id hf
      have hC0 : 0 < C := pos_of_mul_pos_left ((hf.pos 0).trans_le ((le_abs_self _).trans (hC 0))) (Real.exp_pos _).le
      have h1 : ∀ v, a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2 ≤ Real.log C - d * ‖v‖ ^ 2 := fun v => by
        have := Real.log_le_log (hf.pos v) ((le_abs_self _).trans (hC v))
        rw [habc v, Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
        linarith
      by_contra hc
      push Not at hc
      have : Nontrivial E := finrank_pos_iff (R := ℝ).mp (two_pos.trans_le hd)
      obtain ⟨e, he⟩ := exists_norm_eq E (c := √((|Real.log C - a| + 1) / d)) (Real.sqrt_nonneg _)
      have h2 := h1 e
      have h3 := h1 (-e)
      have h4 : d * ‖e‖ ^ 2 = |Real.log C - a| + 1 := by
        rw [he, Real.sq_sqrt (by positivity)]; field_simp
      rw [inner_neg_right, norm_neg] at h3
      have h5 := mul_nonneg hc (sq_nonneg ‖e‖)
      linarith [le_abs_self (Real.log C - a)]
    refine ⟨Real.exp (a - ‖b‖ ^ 2 / (4 * c)), -c, (-(1 / (2 * c))) • b, Real.exp_pos _, by linarith, funext fun v => ?_⟩
    rw [hfe, maxwellian, ← Real.exp_add, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, real_inner_comm]
    congr 1
    have hc' : c ≠ 0 := hc.ne
    field_simp
    ring
  tfae_finish

end Measure

end PhysChem.Kinetic
