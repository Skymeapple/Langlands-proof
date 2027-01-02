import PhysChem.Scattering

/-!
# Nearly simultaneous contacts are rare

* `preimage_le`: in a bounded region, the preimage of a set under a surjective linear map has volume at most a constant
  times the volume of the set.
* `shell_le`: the volume of the shell `ε ≤ ‖y‖ ≤ ε + δ` is at most `C δ`.
* `close_pairs`: positions in a bounded region for which two different pairs of spheres are at distance between `ε` and
  `ε + δ` have volume at most `C δ²`. The two pairs may share a sphere.
-/

namespace PhysChem.Kinetic

open MeasureTheory Filter Topology Module Set Metric
open scoped InnerProductSpace ENNReal

theorem preimage_le {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H]
    [BorelSpace H] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure H) [μ.IsAddHaarMeasure] (ν : Measure G) [ν.IsAddHaarMeasure] (M : H →ₗ[ℝ] G)
    (hM : Function.Surjective M) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ S : Set G, MeasurableSet S → μ (closedBall 0 R ∩ M ⁻¹' S) ≤ C * ν S := by
  obtain ⟨T, hT⟩ := (LinearMap.ker M).exists_isCompl
  -- coordinates: value of `M` and a component along the kernel
  let P : H →ₗ[ℝ] LinearMap.ker M := (LinearMap.ker M).projectionOnto T hT
  have hP : LinearMap.range P = ⊤ := Submodule.range_projectionOnto hT
  have hc : IsCompl (LinearMap.ker M) (LinearMap.ker P) := by
    rw [Submodule.ker_projectionOnto hT]; exact hT
  let e : H ≃ₗ[ℝ] G × LinearMap.ker M :=
    LinearMap.equivProdOfSurjectiveOfIsCompl M P (LinearMap.range_eq_top.mpr hM) hP hc
  have he : ∀ x, e x = (M x, P x) := fun x => rfl
  let e' : H ≃L[ℝ] G × LinearMap.ker M := e.toContinuousLinearEquiv
  let κ : Measure (LinearMap.ker M) := Measure.addHaar
  have h1 : (μ.map e').IsAddHaarMeasure := e'.isAddHaarMeasure_map μ
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ.map e' = c • ν.prod κ :=
    ⟨_, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul (μ.map e') (ν.prod κ)⟩
  let P' : H →L[ℝ] LinearMap.ker M := LinearMap.toContinuousLinearMap P
  refine ⟨c * κ (closedBall 0 (‖P'‖ * R)), ENNReal.mul_ne_top hc1 measure_closedBall_lt_top.ne, fun S hS => ?_⟩
  have h2 : closedBall 0 R ∩ M ⁻¹' S ⊆ e' ⁻¹' (S ×ˢ closedBall 0 (‖P'‖ * R)) := fun x hx => by
    refine ⟨hx.2, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (P'.le_opNorm x).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx.1) (norm_nonneg _))
  refine (measure_mono h2).trans_eq ?_
  rw [← Measure.map_apply e'.continuous.measurable (hS.prod measurableSet_closedBall), hc2, Measure.smul_apply,
    Measure.prod_prod, smul_eq_mul]
  ring

theorem pow_growth (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1, (ε + δ) ^ n ≤ ε ^ n + C * δ := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun δ _ => by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨ε ^ n + C * ε + C, by positivity, fun δ hδ => ?_⟩
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (h δ hδ) (add_nonneg hε hδ.1)).trans ?_
    have h1 : C * δ * δ ≤ C * δ * 1 := mul_le_mul_of_nonneg_left hδ.2 (mul_nonneg hC hδ.1)
    rw [pow_succ]; nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Positions at distance between `ε` and `ε + δ` from the origin. -/
def shell (E : Type*) [NormedAddCommGroup E] (ε δ : ℝ) : Set E := {y | ‖y‖ ∈ Icc ε (ε + δ)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shell_measurable (ε δ : ℝ) : MeasurableSet (shell E ε δ) := measurable_norm measurableSet_Icc

theorem shell_le [Nontrivial E] {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1, volume (shell E ε δ) ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨C, hC, h⟩ := pow_growth ε hε (finrank ℝ E)
  set b := (volume : Measure E).real (ball 0 1)
  refine ⟨C * b, by positivity, fun δ hδ => ?_⟩
  have h1 : shell E ε δ = closedBall 0 (ε + δ) \ ball 0 ε := by
    ext y; simp [shell, and_comm]
  have hb : volume (ball (0 : E) 1) = ENNReal.ofReal b := (ofReal_measureReal measure_ball_lt_top.ne).symm
  rw [h1, measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hδ.1])))
    measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, Measure.addHaar_closedBall _ _ (add_nonneg hε hδ.1),
    Measure.addHaar_ball _ _ hε, hb, ← ENNReal.ofReal_mul (pow_nonneg (add_nonneg hε hδ.1) _),
    ← ENNReal.ofReal_mul (pow_nonneg hε _), ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hε _) measureReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_right (h δ hδ) (measureReal_nonneg : 0 ≤ b)
  linarith

variable {N : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The relative positions of two different pairs are independent. -/
theorem pairs_surjective {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (h : s(i, j) ≠ s(k, l)) :
    Function.Surjective ((pairL E i j).prod (pairL E k l)) := by
  classical
  rintro ⟨p, q⟩
  by_cases hk : k = i ∨ k = j
  · have hl : l ≠ i ∧ l ≠ j := by
      constructor
      · rintro rfl
        rcases hk with rfl | rfl
        · exact hkl rfl
        · exact h Sym2.eq_swap
      · rintro rfl
        rcases hk with rfl | rfl
        · exact h rfl
        · exact hkl rfl
    refine ⟨WithLp.toLp 2 fun m => if m = l then (if k = i then p else 0) - q else if m = i then p else 0, ?_⟩
    simp [pairL_apply, hl.1.symm, hl.2.symm, hij.symm, hkl]
  · push Not at hk
    refine ⟨WithLp.toLp 2 fun m => if m = k then (if l = i then p else 0) + q else if m = i then p else 0, ?_⟩
    simp [pairL_apply, hk.1.symm, hk.2.symm, hij.symm, hkl.symm]

/-- **Two pairs are rarely close to contact together.** -/
theorem close_pairs [Nontrivial E] {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (h : s(i, j) ≠ s(k, l)) {ε : ℝ}
    (hε : 0 ≤ ε) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc (0 : ℝ) 1,
      volume {x : Conf E N | ‖x‖ ≤ R ∧ ‖x i - x j‖ ∈ Icc ε (ε + δ) ∧ ‖x k - x l‖ ∈ Icc ε (ε + δ)} ≤
        ENNReal.ofReal (C * δ ^ 2) := by
  obtain ⟨C, hC, hS⟩ := shell_le (E := E) hε
  have hH : (volume : Measure (E × E)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨D, hD, hP⟩ := preimage_le (volume : Measure (Conf E N)) (volume : Measure (E × E))
    ((pairL E i j).prod (pairL E k l) : Conf E N →ₗ[ℝ] E × E) (pairs_surjective hij hkl h) R
  refine ⟨D.toReal * C ^ 2, by positivity, fun δ hδ => ?_⟩
  have h1 := hP (shell E ε δ ×ˢ shell E ε δ) ((shell_measurable ε δ).prod (shell_measurable ε δ))
  have h2 : {x : Conf E N | ‖x‖ ≤ R ∧ ‖x i - x j‖ ∈ Icc ε (ε + δ) ∧ ‖x k - x l‖ ∈ Icc ε (ε + δ)} ⊆
      closedBall 0 R ∩ ((pairL E i j).prod (pairL E k l) : Conf E N →ₗ[ℝ] E × E) ⁻¹'
        (shell E ε δ ×ˢ shell E ε δ) := fun x hx =>
    ⟨mem_closedBall_zero_iff.mpr hx.1, hx.2.1, hx.2.2⟩
  refine (measure_mono h2).trans (h1.trans ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, mul_assoc D.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hD]
  refine mul_le_mul_right ?_ D
  refine (mul_le_mul' (hS δ hδ) (hS δ hδ)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC hδ.1)]
  congr 1; ring

end PhysChem.Kinetic
