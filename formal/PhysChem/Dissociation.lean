import PhysChem.HydrogenIon

/-!
# H₂⁺ dissociates into a hydrogen atom and a proton

* `field_weight`, `weight_fatou`: the general steps of the square-completion method.
* `h2plus_dissociation`: for two protons at distance `r`, `-1/4 - 4/r ≤ E ≤ -1/4`.
* `h2plus_tendsto`: so the electronic energy tends to that of a hydrogen atom when the protons separate.

The lower bound uses the field `½(θ r̂_A + (1-θ) r̂_B)` with `θ = r_B²/(r_A² + r_B²)`. The constant `4` is not
sharp.
-/

namespace PhysChem.Quantum

open MeasureTheory Filter Topology Real LineDeriv
open scoped SchwartzMap InnerProductSpace ENNReal

variable {N M : ℕ}

/-! ## Completing the square, in general -/

/-- A field `F` with derivatives `D` proves `∫ w |f|² ≤ T(f) + c ‖f‖²` whenever `w ≤ div F - |F|² + c`. -/
theorem field_weight {F D : Fin N × Fin 3 → Config N → ℝ} (hF : ∀ j, (F j).HasTemperateGrowth)
    (hD : ∀ j x, HasDerivAt (fun t : ℝ => F j (x + t • cb N j)) (D j x) 0) {w : Config N → ℝ} {c : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c) (h : ∀ x, w x ≤ (∑ j, D j x) - (∑ j, F j x ^ 2) + c) (f : 𝓢(Config N, ℂ)) :
    wint (fun x => ENNReal.ofReal (w x)) (toL2 f) ≤ kin (toL2 f) + ENNReal.ofReal c * ‖toL2 f‖ₑ ^ 2 := by
  choose i1 i2 hid using fun j => field_identity (hF j) (hD j) f
  have hff : Integrable fun x => ‖f x‖ ^ 2 := integrable_sq f
  have i3 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i1 j
  have i4 : Integrable fun x => (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun j _ => i2 j
  have h1 : ∫ x, (∑ j, D j x) * ‖f x‖ ^ 2 = ∑ j, ∫ x, D j x * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i1 j
  have h2 : ∫ x, (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 = ∑ j, ∫ x, F j x ^ 2 * ‖f x‖ ^ 2 := by
    simp only [Finset.sum_mul]; exact integral_finsetSum _ fun j _ => i2 j
  have h4 : 0 ≤ ∑ j, ∫ x, ‖∂_{cb N j} f x + F j x • f x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
  rw [← h1, ← h2] at h4
  have i5 : Integrable fun x => (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 := i3.sub i4
  have e : ∀ x, ((∑ j, D j x) - (∑ j, F j x ^ 2) + c) * ‖f x‖ ^ 2 =
      (∑ j, D j x) * ‖f x‖ ^ 2 - (∑ j, F j x ^ 2) * ‖f x‖ ^ 2 + c * ‖f x‖ ^ 2 := fun x => by ring
  have i6 : Integrable fun x => ((∑ j, D j x) - (∑ j, F j x ^ 2) + c) * ‖f x‖ ^ 2 := by
    simp only [e]; exact i5.add (hff.const_mul c)
  have h5 : ∫ x, ((∑ j, D j x) - (∑ j, F j x ^ 2) + c) * ‖f x‖ ^ 2 ≤
      (∑ j, ∫ x, ⟪∂_{cb N j} f x, ∂_{cb N j} f x⟫_ℝ) + c * ‖toL2 f‖ ^ 2 := by
    simp only [e]
    rw [integral_add i5 (hff.const_mul c), integral_sub i3 i4, integral_const_mul, toL2_norm_sq]
    linarith
  rw [kin_schwartz (cb N), ← ofReal_norm_sq', ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      real_inner_self_nonneg) (by positivity)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h5)
  rw [ofReal_integral_eq_lintegral_ofReal i6
    (Eventually.of_forall fun x => mul_nonneg ((hw x).trans (h x)) (sq_nonneg _))]
  refine lintegral_mono_ae ?_
  filter_upwards [toL2_coe f] with x hx
  rw [hx, ENNReal.ofReal_mul ((hw x).trans (h x)), ofReal_norm_sq]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h x)) _

/-- Pass to the limit in the weight. -/
theorem weight_fatou {A : ℕ → Config N → ℝ} {W : Config N → ℝ} (hA : ∀ n, Measurable (A n))
    (hlim : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (W x))) (f : L2 (Config N)) {b : ℝ≥0∞}
    (h : ∀ n, wint (fun x => ENNReal.ofReal (A n x)) f ≤ b) : wint (fun x => ENNReal.ofReal (W x)) f ≤ b := by
  calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (A n x) * ‖f x‖ₑ ^ 2) atTop := by
        refine lintegral_mono fun x => ?_
        exact (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hlim x))
          (Or.inr (by simp))).liminf_eq.ge
    _ ≤ liminf (fun n => wint (fun x => ENNReal.ofReal (A n x)) f) atTop :=
        lintegral_liminf_le' fun n => (hA n).ennreal_ofReal.aemeasurable.mul (meas_sq _)
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall h)

/-- More attraction, lower energy. -/
theorem groundEnergy_mono {M' : ℕ} {Z : Fin M → ℝ} {R : Fin M → R3} {Z' : Fin M' → ℝ} {R' : Fin M' → R3} {g : ℝ}
    (h : ∀ x : Config N, fullPot g (nuclear Z R) x ≤ fullPot g (nuclear Z' R') x) :
    groundEnergy (molecularHamiltonian N Z R g) ≤ groundEnergy (molecularHamiltonian N Z' R' g) := by
  refine le_groundEnergy fun u => ?_
  by_cases hu : (u : L2 (Config N)) = 0
  · rw [hu]; simp
  let w : (molecularHamiltonian N Z R g).domain := ⟨(u : L2 (Config N)), u.2⟩
  have h1 := groundEnergy_le_energy (molecular_boundedBelow Z R g) (u := w) fun h0 => hu (congrArg Subtype.val h0)
  rw [energy, operator_energy, le_div_iff₀ (by have := norm_pos_iff.mpr hu; positivity)] at h1
  rw [operator_energy]
  refine h1.trans ?_
  have hk : kin (u : L2 (Config N)) ≠ ⊤ := by
    rw [kin_domain (u : (freeHamiltonian (Config N)).domain)]; exact ENNReal.ofReal_ne_top
  have h2 : vint (fullPot g (nuclear Z R)) (u : L2 (Config N)) ≤ vint (fullPot g (nuclear Z' R')) (u : L2 (Config N)) :=
    integral_mono ((fullPot_formBdd g (nuclear_isPotential _ _)).integrable hk)
      ((fullPot_formBdd g (nuclear_isPotential _ _)).integrable hk)
      fun x => mul_le_mul_of_nonneg_right (h x) (by positivity)
  exact add_le_add_right h2 _

/-! ## The field -/

section
variable (A B : R3)

/-- `2/(r_A² + r_B²)`, written as a regularised inverse square at the midpoint. -/
noncomputable def pq (x : Config 1) : ℝ := qi (‖A - B‖ ^ 2 / 4) 0 (mid A B) x ^ 2

variable {A B}

theorem pq_pos (h : 0 < ‖A - B‖) (x : Config 1) : 0 < pq A B x := by
  have := qi_pos (ε := ‖A - B‖ ^ 2 / 4) (by positivity) 0 (mid A B) x
  rw [pq]; positivity

theorem pq_mul (h : 0 < ‖A - B‖) (x : Config 1) :
    pq A B x * (‖pos x 0 - A‖ ^ 2 + ‖pos x 0 - B‖ ^ 2) = 2 := by
  have h1 := qi_sq (ε := ‖A - B‖ ^ 2 / 4) (by positivity) 0 (mid A B) x
  have h2 : ‖pos x 0 - A‖ ^ 2 + ‖pos x 0 - B‖ ^ 2 = 2 * (‖pos x 0 - mid A B‖ ^ 2 + ‖A - B‖ ^ 2 / 4) := by
    simp only [mid, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [h2, pq]; linear_combination 2 * h1

theorem pq_le (h : 0 < ‖A - B‖) (x : Config 1) : pq A B x * ‖A - B‖ ^ 2 ≤ 4 := by
  have h1 := qi_sq (ε := ‖A - B‖ ^ 2 / 4) (by positivity) 0 (mid A B) x
  rw [pq]
  nlinarith [mul_nonneg (sq_nonneg ‖pos x 0 - mid A B‖) (sq_nonneg (qi (‖A - B‖ ^ 2 / 4) 0 (mid A B) x))]

/-- The partition function `|x-C|²/(r_A²+r_B²)`. -/
noncomputable def part (A B C : R3) (x : Config 1) : ℝ := ‖pos x 0 - C‖ ^ 2 * pq A B x / 2

theorem part_temperate (h : 0 < ‖A - B‖) (C : R3) : (part A B C).HasTemperateGrowth := by
  have hq := qi_temperate (N := 1) (ε := ‖A - B‖ ^ 2 / 4) (by positivity) 0 (mid A B)
  have h1 := (((Function.hasTemperateGrowth_norm_sq R3).comp (diff_temperate (N := 1) 0 C)).mul (hq.mul hq)).mul
    (Function.HasTemperateGrowth.const (1 / 2 : ℝ))
  convert h1 using 1
  funext x; simp [part, pq]; ring

/-- Its gradient. -/
noncomputable def dpart (A B C : R3) (c : Fin 3) (x : Config 1) : ℝ :=
  (pos x 0 - C) c * pq A B x - ‖pos x 0 - C‖ ^ 2 * pq A B x ^ 2 * (pos x 0 - mid A B) c

theorem part_deriv (h : 0 < ‖A - B‖) (C : R3) (c : Fin 3) (x : Config 1) :
    HasDerivAt (fun t : ℝ => part A B C (x + t • cb 1 (0, c))) (dpart A B C c x) 0 := by
  have h1 := (qi_deriv (N := 1) (ε := ‖A - B‖ ^ 2 / 4) (by positivity) 0 (mid A B) c x).fun_pow 2
  have h2 : HasDerivAt (fun t : ℝ => ‖pos (x + t • cb 1 (0, c)) 0 - C‖ ^ 2) (2 * (pos x 0 - C) c) 0 := by
    have e : (fun t : ℝ => ‖pos (x + t • cb 1 (0, c)) 0 - C‖ ^ 2) =
        fun t => ‖pos x 0 - C‖ ^ 2 + 2 * t * (pos x 0 - C) c + t ^ 2 := by
      funext t
      rw [pos_line, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul]
      simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ((pos x 0 - C) c)).const_add
      (‖pos x 0 - C‖ ^ 2)).fun_add ((hasDerivAt_id (0 : ℝ)).pow 2) |>.congr_deriv ?_
    simp
  refine ((h2.fun_mul h1).div_const 2).congr_deriv ?_
  simp [dpart, pq]; ring

theorem part_add (h : 0 < ‖A - B‖) (x : Config 1) : part A B B x + part A B A x = 1 := by
  rw [part, part]; linear_combination pq_mul h x / 2

theorem part_nonneg (h : 0 < ‖A - B‖) (C : R3) (x : Config 1) : 0 ≤ part A B C x := by
  have := (pq_pos h x).le
  unfold part; positivity

theorem dpart_add (h : 0 < ‖A - B‖) (c : Fin 3) (x : Config 1) : dpart A B A c x = -dpart A B B c x := by
  have h1 := pq_mul h x
  have h2 : (pos x 0 - A) c + (pos x 0 - B) c = 2 * (pos x 0 - mid A B) c := by simp [mid]; ring
  simp only [dpart]
  linear_combination pq A B x * h2 - pq A B x * (pos x 0 - mid A B) c * h1

theorem dpart_sq (h : 0 < ‖A - B‖) (x : Config 1) : ∑ c, dpart A B B c x ^ 2 ≤ (2 / ‖A - B‖) ^ 2 := by
  have h1 := pq_mul h x
  have hp := pq_pos h x
  have h3 := pq_le h x
  have e : ∑ c, dpart A B B c x ^ 2 =
      ‖pos x 0 - A‖ ^ 2 * ‖pos x 0 - B‖ ^ 2 * ‖A - B‖ ^ 2 * pq A B x ^ 4 / 4 := by
    simp only [dpart, mid, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h1 ⊢
    generalize pq A B x = P at *
    set u0 := (pos x 0) 0 - A 0 with hu0
    set u1 := (pos x 0) 1 - A 1 with hu1
    set u2 := (pos x 0) 2 - A 2 with hu2
    set v0 := (pos x 0) 0 - B 0 with hv0
    set v1 := (pos x 0) 1 - B 1 with hv1
    set v2 := (pos x 0) 2 - B 2 with hv2
    have a0 : A 0 - B 0 = v0 - u0 := by rw [hu0, hv0]; ring
    have a1 : A 1 - B 1 = v1 - u1 := by rw [hu1, hv1]; ring
    have a2 : A 2 - B 2 = v2 - u2 := by rw [hu2, hv2]; ring
    have b0 : (pos x 0) 0 - 2⁻¹ * (A 0 + B 0) = (u0 + v0) / 2 := by rw [hu0, hv0]; ring
    have b1 : (pos x 0) 1 - 2⁻¹ * (A 1 + B 1) = (u1 + v1) / 2 := by rw [hu1, hv1]; ring
    have b2 : (pos x 0) 2 - 2⁻¹ * (A 2 + B 2) = (u2 + v2) / 2 := by rw [hu2, hv2]; ring
    rw [a0, a1, a2, b0, b1, b2]
    linear_combination ((v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * P ^ 2 * (P * ((v0 ^ 2 + v1 ^ 2 + v2 ^ 2) -
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) + 2 * (u0 * v0 + u1 * v1 + u2 * v2)) / 4 - 1 / 2)) * h1
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  set a := ‖pos x 0 - A‖ ^ 2
  set b := ‖pos x 0 - B‖ ^ 2
  have h4 : 4 * (a * b * pq A B x ^ 2) ≤ 4 := by
    nlinarith [sq_nonneg ((a - b) * pq A B x)]
  have h5 : a * b * pq A B x ^ 2 * (pq A B x * ‖A - B‖ ^ 2) ^ 2 ≤ 1 * 4 ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h3 2) (by positivity) zero_le_one
  nlinarith

/-- `|dir|² ≤ 1`. -/
theorem sum_dir_sq_le {ε : ℝ} (hε : 0 < ε) (C : R3) (x : Config 1) : ∑ c, dir ε 0 C c x ^ 2 ≤ 1 := by
  rw [sum_dir_sq hε]; nlinarith [mul_nonneg hε.le (sq_nonneg (qi ε 0 C x))]

/-- Regularised weight. -/
noncomputable def ionW (A B : R3) (ε : ℝ) (x : Config 1) : ℝ :=
  part A B B x * (‖pos x 0 - A‖ / (‖pos x 0 - A‖ ^ 2 + ε)) +
    part A B A x * (‖pos x 0 - B‖ / (‖pos x 0 - B‖ ^ 2 + ε)) + 2 / ‖A - B‖

theorem ion_schwartz_reg (h : 0 < ‖A - B‖) {ε : ℝ} (hε : 0 < ε) (f : 𝓢(Config 1, ℂ)) :
    wint (fun x => ENNReal.ofReal (ionW A B ε x)) (toL2 f) ≤
      kin (toL2 f) + ENNReal.ofReal (1 / 4 + 4 / ‖A - B‖) * ‖toL2 f‖ₑ ^ 2 := by
  let F : Fin 1 × Fin 3 → Config 1 → ℝ := fun j x =>
    1 / 2 * (part A B B x * dir ε 0 A j.2 x + part A B A x * dir ε 0 B j.2 x)
  let D : Fin 1 × Fin 3 → Config 1 → ℝ := fun j x =>
    1 / 2 * ((dpart A B B j.2 x * dir ε 0 A j.2 x +
        part A B B x * (qi ε 0 A x - (pos x 0 - A) j.2 ^ 2 * qi ε 0 A x ^ 3)) +
      (dpart A B A j.2 x * dir ε 0 B j.2 x +
        part A B A x * (qi ε 0 B x - (pos x 0 - B) j.2 ^ 2 * qi ε 0 B x ^ 3)))
  refine field_weight (F := F) (D := D) (fun j => (Function.HasTemperateGrowth.const _).mul
    (((part_temperate h B).mul (dir_temperate hε 0 A j.2)).add
      ((part_temperate h A).mul (dir_temperate hε 0 B j.2)))) (fun j x => ?_) (fun x => ?_) (by positivity)
    (fun x => ?_) f
  · obtain ⟨i, c⟩ := j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := ((part_deriv h B c x).fun_mul (dir_deriv hε 0 A c x)).fun_add
      ((part_deriv h A c x).fun_mul (dir_deriv hε 0 B c x))
    refine (h1.const_mul (1 / 2)).congr_deriv ?_
    simp [D]
  · have h1 := part_nonneg h A x
    have h2 := part_nonneg h B x
    unfold ionW; positivity
  · have tB := part_nonneg h B x
    have tA := part_nonneg h A x
    have ts := part_add h x
    have e1 : ∑ j, D j x = part A B B x * qi ε 0 A x + part A B A x * qi ε 0 B x +
        ε / 2 * (part A B B x * qi ε 0 A x ^ 3 + part A B A x * qi ε 0 B x ^ 3) +
        1 / 2 * ∑ c, dpart A B B c x * (dir ε 0 A c x - dir ε 0 B c x) := by
      have s1 := sum_dir_deriv hε 0 A x
      have s2 := sum_dir_deriv hε 0 B x
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      simp only [D, dpart_add h]
      rw [Fin.sum_univ_three] at s1 s2 ⊢
      rw [Fin.sum_univ_three]
      linear_combination part A B B x / 2 * s1 + part A B A x / 2 * s2
    have dA := sum_dir_sq_le hε A x
    have dB := sum_dir_sq_le hε B x
    have e2 : ∑ j, F j x ^ 2 ≤ 1 / 4 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      have h1 : ∀ c, F (0, c) x ^ 2 ≤ 1 / 4 * (part A B B x * dir ε 0 A c x ^ 2 + part A B A x * dir ε 0 B c x ^ 2) :=
        fun c => by
          have e : part A B A x = 1 - part A B B x := by linarith
          have h2 : 0 ≤ part A B B x * part A B A x * (dir ε 0 A c x - dir ε 0 B c x) ^ 2 := by positivity
          simp only [F]
          rw [e] at h2 ⊢
          nlinarith
      refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left dA tB, mul_le_mul_of_nonneg_left dB tA]
    have e3 : -(4 / ‖A - B‖) ≤ ∑ c, dpart A B B c x * (dir ε 0 A c x - dir ε 0 B c x) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => dpart A B B c x)
        (fun c => dir ε 0 A c x - dir ε 0 B c x)
      have h2 : ∑ c, (dir ε 0 A c x - dir ε 0 B c x) ^ 2 ≤ 2 ^ 2 := by
        have h3 : ∀ c, (dir ε 0 A c x - dir ε 0 B c x) ^ 2 ≤ 2 * dir ε 0 A c x ^ 2 + 2 * dir ε 0 B c x ^ 2 :=
          fun c => by nlinarith [sq_nonneg (dir ε 0 A c x + dir ε 0 B c x)]
        refine (Finset.sum_le_sum fun c _ => h3 c).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
      have h3 := h1.trans (mul_le_mul (dpart_sq h x) h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      rw [← mul_pow, show 2 / ‖A - B‖ * 2 = 4 / ‖A - B‖ by ring] at h3
      exact (abs_le.mp (abs_le_of_sq_le_sq h3 (by positivity))).1
    have a1 := mul_le_mul_of_nonneg_left (approx_le hε 0 A x) tB
    have a2 := mul_le_mul_of_nonneg_left (approx_le hε 0 B x) tA
    have a3 : 0 ≤ ε / 2 * (part A B B x * qi ε 0 A x ^ 3 + part A B A x * qi ε 0 B x ^ 3) := by
      have := (qi_pos hε 0 A x).le
      have := (qi_pos hε 0 B x).le
      positivity
    rw [e1, ionW]
    have e4 : 4 / ‖A - B‖ = 2 * (2 / ‖A - B‖) := by ring
    rw [e4] at e3 ⊢
    linarith

theorem approx_tendsto {ε : ℕ → ℝ} (hlim : Tendsto ε atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun n => r / (r ^ 2 + ε n)) atTop (𝓝 (1 / r)) := by
  by_cases h : r = 0
  · simp [h]
  · have h1 : Tendsto (fun n => r ^ 2 + ε n) atTop (𝓝 (r ^ 2)) := by
      simpa using tendsto_const_nhds.add hlim
    have h2 := (tendsto_const_nhds (x := r)).div h1 (pow_ne_zero 2 h)
    have e : r / r ^ 2 = 1 / r := by field_simp
    rw [e] at h2; exact h2

/-- The energy of H₂⁺ is at most `4/r` below that of a hydrogen atom. -/
theorem h2plus_ge_atom (h : 0 < ‖A - B‖) : -(1 / 4 + 4 / ‖A - B‖) ≤ h2plus A B := by
  refine groundEnergy_ge_of_form fun f hf => ?_
  let W : Config 1 → ℝ := fun x => part A B B x * (1 / ‖pos x 0 - A‖) + part A B A x * (1 / ‖pos x 0 - B‖) + 2 / ‖A - B‖
  have hp : ∀ C : R3, Measurable fun x : Config 1 => ‖pos x 0 - C‖ := fun C =>
    ((pos_meas 0).sub measurable_const).norm
  have hpart : ∀ C, Measurable (part A B C) := fun C => (part_temperate h C).1.continuous.measurable
  refine energy_ge_of_weight (W := W) (fullPot_formBdd 0 (nuclear_isPotential _ _)) (by positivity) hf ?_
    (Eventually.of_forall fun x => ?_)
  · have hW : Measurable W := (((hpart B).mul ((hp A).const_div 1)).add ((hpart A).mul ((hp B).const_div 1))).add_const _
    refine form_ineq_of_schwartz hW.ennreal_ofReal ENNReal.ofReal_ne_top (fun φ => ?_) f
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine weight_fatou (A := fun n => ionW A B (1 / ((n : ℝ) + 1))) (fun n => ?_) (fun x => ?_) _ fun n =>
      ion_schwartz_reg h (by positivity) φ
    · exact (((hpart B).mul ((hp A).div (((hp A).pow_const 2).add_const _))).add
        ((hpart A).mul ((hp B).div (((hp B).pow_const 2).add_const _)))).add_const _
    · exact (((approx_tendsto hlim _).const_mul _).add ((approx_tendsto hlim _).const_mul _)).add_const _
  · have ts := part_add h x
    have hP := pq_pos h x
    have h1 := pq_mul h x
    have h2 := pq_le h x
    have e : -fullPot 0 (nuclear (fun _ : Fin 2 => 1) ![A, B]) x = 1 / ‖pos x 0 - A‖ + 1 / ‖pos x 0 - B‖ := by
      simp only [fullPot_eq, attraction, repulsion, zero_mul, zero_sub, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hc : ∀ r : ℝ, r ^ 2 * pq A B x / 2 * (1 / r) = r * pq A B x / 2 := fun r => by
      by_cases hr : r = 0
      · simp [hr]
      · field_simp
    have h3 : (‖pos x 0 - A‖ + ‖pos x 0 - B‖) * pq A B x / 2 ≤ 2 / ‖A - B‖ := by
      have h4 : ((‖pos x 0 - A‖ + ‖pos x 0 - B‖) * pq A B x / 2) ^ 2 ≤ pq A B x := by
        nlinarith [mul_nonneg (sq_nonneg (‖pos x 0 - A‖ - ‖pos x 0 - B‖)) (sq_nonneg (pq A B x))]
      have h5 : pq A B x ≤ (2 / ‖A - B‖) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; linarith
      exact le_of_sq_le_sq (h4.trans h5) (by positivity)
    have hA := hc ‖pos x 0 - A‖
    have hB := hc ‖pos x 0 - B‖
    have tA : part A B A x = 1 - part A B B x := by linarith
    have tB : part A B B x = 1 - part A B A x := by linarith
    rw [e]
    change _ ≤ part A B B x * (1 / ‖pos x 0 - A‖) + part A B A x * (1 / ‖pos x 0 - B‖) + 2 / ‖A - B‖
    change part A B A x * (1 / ‖pos x 0 - A‖) = _ at hA
    change part A B B x * (1 / ‖pos x 0 - B‖) = _ at hB
    have k1 : 1 / ‖pos x 0 - A‖ = part A B B x * (1 / ‖pos x 0 - A‖) + part A B A x * (1 / ‖pos x 0 - A‖) := by
      rw [← add_mul, ts, one_mul]
    have k2 : 1 / ‖pos x 0 - B‖ = part A B B x * (1 / ‖pos x 0 - B‖) + part A B A x * (1 / ‖pos x 0 - B‖) := by
      rw [← add_mul, ts, one_mul]
    linarith

end

/-- A second proton never raises the electronic energy. -/
theorem h2plus_le_atom (A B : R3) : h2plus A B ≤ -(1 / 4) := by
  have h1 := hydrogen_ground one_pos A
  norm_num at h1

  refine le_trans ?_ h1.le
  refine groundEnergy_mono fun x => ?_
  have : 0 ≤ 1 / ‖pos x 0 - B‖ := by positivity
  simp only [fullPot_eq, attraction, repulsion, zero_mul, zero_sub, Fin.sum_univ_two, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- **Dissociation of H₂⁺**, with an explicit rate. -/
theorem h2plus_dissociation {A B : R3} (h : A ≠ B) :
    -(1 / 4) - 4 / ‖A - B‖ ≤ h2plus A B ∧ h2plus A B ≤ -(1 / 4) :=
  ⟨by linarith [h2plus_ge_atom (norm_pos_iff.mpr (sub_ne_zero.mpr h))], h2plus_le_atom A B⟩

/-- When one proton goes to infinity the energy, with or without the proton repulsion, tends to that of the
hydrogen atom. -/
theorem h2plus_tendsto (A : R3) : Tendsto (h2plus A) (Bornology.cobounded R3) (𝓝 (-(1 / 4))) ∧
    Tendsto (fun B => h2plus A B + 1 / ‖A - B‖) (Bornology.cobounded R3) (𝓝 (-(1 / 4))) := by
  have h1 : Tendsto (fun B : R3 => ‖A - B‖) (Bornology.cobounded R3) atTop := by
    refine tendsto_atTop_mono (fun B => ?_) (tendsto_atTop_add_const_right _ (-‖A‖) tendsto_norm_cobounded_atTop)
    have := norm_sub_norm_le B A
    rw [norm_sub_rev A B]; linarith
  have h2 : Tendsto (fun B : R3 => 1 / ‖A - B‖) (Bornology.cobounded R3) (𝓝 0) := by
    simp only [one_div]; exact h1.inv_tendsto_atTop
  have h3 : Tendsto (h2plus A) (Bornology.cobounded R3) (𝓝 (-(1 / 4))) := by
    have h4 : Tendsto (fun B : R3 => -(1 / 4) - 4 * (1 / ‖A - B‖)) (Bornology.cobounded R3) (𝓝 (-(1 / 4))) := by
      have h5 := (h2.const_mul 4).const_sub (-(1 / 4))
      rwa [mul_zero, sub_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 tendsto_const_nhds ?_
      (Eventually.of_forall fun B => h2plus_le_atom A B)
    filter_upwards [h1.eventually_gt_atTop 0] with B hB
    have := h2plus_ge_atom hB
    have e : 4 / ‖A - B‖ = 4 * (1 / ‖A - B‖) := by ring
    rw [← e]; linarith
  have h6 := h3.add h2
  rw [add_zero] at h6
  exact ⟨h3, h6⟩

end PhysChem.Quantum
