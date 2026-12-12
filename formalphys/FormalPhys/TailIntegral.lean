import Mathlib

/-!
# Tail integrals `∫_x^∞ f`

Tools for Volterra equations posed at infinity: for `f` continuous on `[a, ∞)` and dominated
by `b ≥ 0` with `b = −B'`, `B → 0`,

* `tail_integrable`, `norm_tail_le`: `f` is integrable on `(y, ∞)` and `‖∫_y^∞ f‖ ≤ B(y)`;
* `tail_split`: `∫_a^∞ f = ∫_a^y f + ∫_y^∞ f`;
* `continuousOn_tail`, `hasDerivAt_tail`: `y ↦ ∫_y^∞ f` is continuous on `[a, ∞)` with
  derivative `−f(y)` for `y > a`;
* `inv_sq_dom`, `exp_inv_dom`: the dominating pairs `(K/s², K/s)` and
  `(K e^{2K/s}/s², (e^{2K/s} − 1)/2)`.
-/

open MeasureTheory Set Filter Topology

namespace FormalPhys.TailIntegral

/-- `∫_y^∞ f`. -/
noncomputable def tail (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ s in Ioi y, f s

section
variable {f : ℝ → ℂ} {b B : ℝ → ℝ} {a : ℝ}

/-- A dominating pair on `[a, ∞)`. -/
structure Dom (b B : ℝ → ℝ) (a : ℝ) : Prop where
  deriv : ∀ s ∈ Ici a, HasDerivAt B (-b s) s
  nonneg : ∀ s ∈ Ici a, 0 ≤ b s
  lim : Tendsto B atTop (𝓝 0)

theorem Dom.mono {y : ℝ} (h : Dom b B a) (hy : a ≤ y) : Dom b B y :=
  ⟨fun s hs => h.deriv s (le_trans hy hs), fun s hs => h.nonneg s (le_trans hy hs), h.lim⟩

theorem Dom.integrable (h : Dom b B a) : IntegrableOn b (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun s => -B s)
    (fun s hs => by simpa using (h.deriv s hs).neg) (fun s hs => h.nonneg s (le_of_lt hs))
    (by simpa using h.lim.neg)

theorem Dom.integral (h : Dom b B a) : ∫ s in Ioi a, b s = B a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s => -B s)
    (fun s hs => by simpa using (h.deriv s hs).neg) h.integrable (by simpa using h.lim.neg)]
  ring

theorem tail_integrable (hf : ContinuousOn f (Ici a)) (hb : ∀ s ∈ Ici a, ‖f s‖ ≤ b s)
    (h : Dom b B a) : IntegrableOn f (Ioi a) := by
  refine Integrable.mono' h.integrable ?_ ?_
  · exact (hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs =>
      hb s (le_of_lt hs))

theorem norm_tail_le (hf : ContinuousOn f (Ici a)) (hb : ∀ s ∈ Ici a, ‖f s‖ ≤ b s)
    (h : Dom b B a) : ‖tail f a‖ ≤ B a := by
  rw [← h.integral]
  exact norm_integral_le_of_norm_le h.integrable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => hb s (le_of_lt hs)))

theorem tail_split (hf : ContinuousOn f (Ici a)) (hb : ∀ s ∈ Ici a, ‖f s‖ ≤ b s)
    (h : Dom b B a) {y : ℝ} (hy : a ≤ y) : tail f a = (∫ s in a..y, f s) + tail f y := by
  unfold tail
  rw [intervalIntegral.integral_of_le hy, ← integral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hy]
  · exact (tail_integrable hf hb h).mono_set Ioc_subset_Ioi_self
  · exact (tail_integrable hf hb h).mono_set (Ioi_subset_Ioi hy)

theorem tail_eq (hf : ContinuousOn f (Ici a)) (hb : ∀ s ∈ Ici a, ‖f s‖ ≤ b s)
    (h : Dom b B a) {y : ℝ} (hy : a ≤ y) : tail f y = tail f a - ∫ s in a..y, f s := by
  rw [tail_split hf hb h hy]; ring

theorem continuousOn_tail (hf : ContinuousOn f (Ici a)) (hb : ∀ s ∈ Ici a, ‖f s‖ ≤ b s)
    (h : Dom b B a) : ContinuousOn (tail f) (Ici a) := by
  intro y hy
  have hy' : a ≤ y := hy
  have hsub : uIcc a (y + 1) ⊆ Ici a := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self
  have hI : ContinuousOn (fun z => ∫ s in a..z, f s) (Icc a (y + 1)) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((hf.mono hsub).integrableOn_uIcc)
    rwa [uIcc_of_le (by linarith)] at this
  have hmem : Icc a (y + 1) ∈ 𝓝[Ici a] y := by
    rw [← Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  have h1 : ContinuousWithinAt (fun z => tail f a - ∫ s in a..z, f s) (Ici a) y :=
    (continuousWithinAt_const.sub (hI y ⟨hy', by linarith⟩)).mono_of_mem hmem
  exact h1.congr (fun z hz => tail_eq hf hb h hz) (tail_eq hf hb h hy')

theorem hasDerivAt_tail (hf : ContinuousOn f (Ici a)) (hb : ∀ s ∈ Ici a, ‖f s‖ ≤ b s)
    (h : Dom b B a) {y : ℝ} (hy : a < y) : HasDerivAt (tail f) (-f y) y := by
  have hsub : uIcc a y ⊆ Ici a := by
    rw [uIcc_of_le hy.le]; exact Icc_subset_Ici_self
  have hd : HasDerivAt (fun z => ∫ s in a..z, f s) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (hf.continuousAt (Ici_mem_nhds hy))
  have h2 := (hasDerivAt_const y (tail f a)).sub hd
  rw [zero_sub] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz using tail_eq hf hb h (le_of_lt hz)

end

/-! ### Dominating pairs -/

theorem inv_sq_dom {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) :
    Dom (fun s => K / s ^ 2) (fun s => K / s) a where
  deriv s hs := by
    have hs0 : s ≠ 0 := (lt_of_lt_of_le ha hs).ne'
    have := (hasDerivAt_inv hs0).const_mul K
    convert this using 1; ring
  nonneg s _ := by positivity
  lim := by simpa using tendsto_inv_atTop_zero.const_mul K

theorem exp_inv_dom {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) :
    Dom (fun s => K * Real.exp (2 * K / s) / s ^ 2) (fun s => (Real.exp (2 * K / s) - 1) / 2) a where
  deriv s hs := by
    have hs0 : s ≠ 0 := (lt_of_lt_of_le ha hs).ne'
    have h1 : HasDerivAt (fun t => 2 * K / t) (-(2 * K) / s ^ 2) s := by
      have := (hasDerivAt_inv hs0).const_mul (2 * K)
      convert this using 1; ring
    have := ((h1.exp).sub_const 1).div_const 2
    convert this using 1
    field_simp; ring
  nonneg s _ := by positivity
  lim := by
    have h0 : Tendsto (fun s : ℝ => 2 * K / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 * K)
    have := ((Real.continuous_exp.tendsto 0).comp h0).sub_const 1 |>.div_const 2
    simpa using this

end FormalPhys.TailIntegral
