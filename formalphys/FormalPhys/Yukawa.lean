import FormalPhys.Anomalies

/-!
# Standard Model: Yukawa structure, fermion masses, and quark mixing

* **Gauge invariance of the Yukawa couplings.** With the hypercharges forced by anomaly
  cancellation (`Anomalies.hypercharges_forced`), the up-type coupling `Q uᶜ H` is invariant
  exactly when `Y(H) = 1/2`. That one Higgs doublet then also makes the down-type `Q dᶜ H†` and
  lepton `L eᶜ H†` couplings invariant, and its lower component is electrically neutral, so the
  vacuum `⟨H⟩ = (0, v/√2)` preserves electromagnetism.
* **Masses and Higgs couplings.** `y/√2 (v + h) ψ̄ψ = m ψ̄ψ (1 + h/v)` with `m = y v/√2`: the Higgs
  couples to each fermion in proportion to its mass.
* **CKM matrix.** The standard parametrization `V = R₂₃ U₁₃(δ) R₁₂` is unitary. Counting
  parameters (Kobayashi–Maskawa), an `n`-generation mixing matrix has `n(n−1)/2` angles and
  `(n−1)(n−2)/2` CP phases. CP violation therefore needs at least three generations, and three
  give exactly one phase.
-/

namespace FormalPhys.Yukawa

/-- Hypercharge of the trilinear couplings (left-handed Weyl convention). -/
def up (yQ yu yH : ℚ) : ℚ := yQ + yu + yH
def down (yQ yd yH : ℚ) : ℚ := yQ + yd - yH
def lepton (yL ye yH : ℚ) : ℚ := yL + ye - yH

/-- **The Higgs hypercharge is forced, and one doublet serves all three Yukawas.** -/
theorem higgs_hypercharge (yH : ℚ) :
    up (1/6) (-2/3) yH = 0 ↔ yH = 1/2 := by
  unfold up; constructor <;> intro h <;> linarith

theorem yukawas_invariant :
    up (1/6) (-2/3) (1/2) = 0 ∧ down (1/6) (1/3) (1/2) = 0 ∧ lepton (-1/2) 1 (1/2) = 0 := by
  norm_num [up, down, lepton]

/-- With `Y(H) = 1/2`, the components of `H` have charges `Q = T₃ + Y = 1, 0`: the vacuum
expectation value sits in the neutral component. -/
theorem higgs_charges : (1/2 + 1/2 : ℚ) = 1 ∧ (-1/2 + 1/2 : ℚ) = 0 := by norm_num

/-- **Mass and Higgs coupling.** Expanding the Yukawa term about the vacuum gives a mass
`m = y v/√2` and a Higgs coupling `m/v`, proportional to the mass. -/
theorem mass_and_coupling (y v h : ℝ) (hv : v ≠ 0) :
    y / Real.sqrt 2 * (v + h) = (y * v / Real.sqrt 2) * (1 + h / v) := by
  field_simp; ring

/-- **Kobayashi–Maskawa counting.** The `(n−1)²` physical parameters of an `n × n` mixing matrix
(`n²` minus the `2n−1` removable quark phases) split into `n(n−1)/2` rotation angles and
`(n−1)(n−2)/2` phases. -/
theorem km_count (n : ℚ) :
    n ^ 2 - (2 * n - 1) = (n - 1) ^ 2 ∧
      (n - 1) ^ 2 = n * (n - 1) / 2 + (n - 1) * (n - 2) / 2 := by
  constructor <;> ring

/-- Two generations: one angle (Cabibbo) and no CP phase; three: three angles and one phase. -/
theorem km_values :
    (2 * 1 / 2, 1 * 0 / 2) = (1, 0) ∧ (3 * 2 / 2, 2 * 1 / 2) = (3, 1) := by decide

section CKM

open Complex Matrix

/-- The three elementary factors of the standard CKM parametrization. -/
noncomputable def R12 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos θ : ℂ), Real.sin θ, 0; -(Real.sin θ : ℂ), Real.cos θ, 0; 0, 0, 1]
noncomputable def R23 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (Real.cos θ : ℂ), Real.sin θ; 0, -(Real.sin θ : ℂ), Real.cos θ]
noncomputable def U13 (θ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos θ : ℂ), 0, Real.sin θ * exp (-(δ * I)); 0, 1, 0;
     -(Real.sin θ : ℂ) * exp (δ * I), 0, Real.cos θ]

/-- The CKM matrix `V = R₂₃(θ₂₃) U₁₃(θ₁₃, δ) R₁₂(θ₁₂)`. -/
noncomputable def V (θ12 θ13 θ23 δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  R23 θ23 * U13 θ13 δ * R12 θ12

theorem cs (θ : ℝ) : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
  exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq θ] :
    Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)

theorem ee (δ : ℝ) : exp (-(δ * I)) * exp (δ * I) = 1 := by
  rw [← Complex.exp_add]; simp

theorem conj_e (δ : ℝ) : (starRingEnd ℂ) (exp (δ * I)) = exp (-(δ * I)) := by
  rw [← Complex.exp_conj]; simp

theorem conj_e' (δ : ℝ) : (starRingEnd ℂ) (exp (-(δ * I))) = exp (δ * I) := by
  rw [← Complex.exp_conj]; simp

set_option hygiene false in
macro "ckm_tac" : tactic => `(tactic| (
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, conj_e, conj_e',
      Complex.conj_ofReal, Matrix.vecHead, Matrix.vecTail, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;>
    (try linear_combination cs _) <;>
    (try linear_combination (Real.sin _ * Real.sin _ : ℂ) * ee _ + cs _) <;>
    (try ring1)))

theorem R12_unitary (θ : ℝ) : R12 θ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  unfold R12; ckm_tac
theorem R23_unitary (θ : ℝ) : R23 θ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  unfold R23; ckm_tac
theorem U13_unitary (θ δ : ℝ) : U13 θ δ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  unfold U13; ckm_tac

/-- **The CKM matrix is unitary** for all angles and every CP phase `δ`. -/
theorem V_unitary (θ12 θ13 θ23 δ : ℝ) : V θ12 θ13 θ23 δ ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (R23_unitary θ23) (U13_unitary θ13 δ))
    (R12_unitary θ12)

end CKM

end FormalPhys.Yukawa
