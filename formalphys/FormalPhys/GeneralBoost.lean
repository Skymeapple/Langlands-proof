import FormalPhys.RotationMeasure

/-!
# Invariance of `d³p/ω` under boosts in every direction

`LorentzMeasure3.lean` proves invariance of `d³p/ω` under boosts along `z`, and
`RotationMeasure.lean` under every volume- and energy-preserving linear map. Here the two are
combined into invariance under **the boost of any rapidity along any unit vector `n`**:
`B_n(φ) p = p + ((cosh φ − 1)(n·p) + sinh φ ω(p)) n`.

* `householder`: the reflection `H p = p − 2(u·p)/(u·u) u` is a linear involution preserving
  the dot product, hence energy (`H_Ω`), and `det_H`: `|det H| = 1` (from `H² = 1`, no matrix
  computation);
* `H_ez`: for `u = e_z − n` it maps `e_z` to `n`;
* `boostZ_eq_general`: `boostZ` is `B_{e_z}`, and `conj`: **`B_n = H ∘ B_{e_z} ∘ H`**;
* `energy`: `ω(B_n p) = ω(p) cosh φ + (n·p) sinh φ`, so `B_n` maps the mass shell to itself;
* `invariant_general`: **`∫ g(B_n p) d³p/ω = ∫ g(p) d³p/ω`** for every unit `n` and every
  rapidity;
* `unitary_general`: the spin-0 boost `ψ ↦ ψ ∘ B_n` preserves the `L²(d³p/ω)` inner product.
-/

noncomputable section

open Real MeasureTheory

namespace FormalPhys.GeneralBoost

open FormalPhys.LorentzMeasure3 FormalPhys.RotationMeasure

variable {m : ℝ}

/-- The Euclidean dot product on momentum space `P = (ℝ × ℝ) × ℝ`. -/
def dot (p q : P) : ℝ := p.1.1 * q.1.1 + p.1.2 * q.1.2 + p.2 * q.2

theorem Ω_eq_dot (p : P) : Ω m p = √(m ^ 2 + dot p p) := by
  unfold Ω dot; congr 1; ring

/-- The unit vector along `z`. -/
def ez : P := ((0, 0), 1)

/-- The boost of rapidity `φ` along the unit vector `n`. -/
def boost (m : ℝ) (n : P) (φ : ℝ) (p : P) : P :=
  p + ((cosh φ - 1) * dot n p + sinh φ * Ω m p) • n

theorem boostZ_eq_general (φ : ℝ) (p : P) : boostZ m φ p = boost m ez φ p := by
  obtain ⟨⟨a, b⟩, c⟩ := p
  simp only [boostZ, boost, dot, ez, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ext <;> simp; ring

/-! ### Householder reflections -/

/-- The Householder reflection along `u` (with `u·u ≠ 0`). -/
def Hfun (u : P) (p : P) : P := p - (2 * dot u p / dot u u) • u

theorem dot_smul_left (c : ℝ) (p q : P) : dot (c • p) q = c * dot p q := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dot_sub_left (p q r : P) : dot (p - q) r = dot p r - dot q r := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

theorem dot_comm (p q : P) : dot p q = dot q p := by unfold dot; ring

theorem dot_H_left {u : P} (hu : dot u u ≠ 0) (p q : P) :
    dot (Hfun u p) q = dot p q - 2 * dot u p * dot u q / dot u u := by
  rw [Hfun, dot_sub_left, dot_smul_left]; field_simp

theorem H_symm {u : P} (hu : dot u u ≠ 0) (p q : P) : dot (Hfun u p) q = dot p (Hfun u q) := by
  rw [dot_H_left hu, dot_comm p (Hfun u q), dot_H_left hu, dot_comm q p]; ring

theorem H_invol {u : P} (hu : dot u u ≠ 0) (p : P) : Hfun u (Hfun u p) = p := by
  have h1 : dot u (Hfun u p) = -dot u p := by
    rw [dot_comm, dot_H_left hu, dot_comm p u]; field_simp; ring
  unfold Hfun at h1 ⊢
  rw [h1]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp

theorem H_dot {u : P} (hu : dot u u ≠ 0) (p : P) : dot (Hfun u p) (Hfun u p) = dot p p := by
  rw [H_symm hu, H_invol hu]

theorem H_Ω {u : P} (hu : dot u u ≠ 0) (p : P) : Ω m (Hfun u p) = Ω m p := by
  rw [Ω_eq_dot, Ω_eq_dot, H_dot hu]

/-- The reflection as a linear involution. -/
def householder (u : P) (hu : dot u u ≠ 0) : P ≃ₗ[ℝ] P :=
  LinearEquiv.ofInvolutive
    { toFun := Hfun u
      map_add' := fun p q => by
        unfold Hfun
        have : dot u (p + q) = dot u p + dot u q := by
          simp only [dot, Prod.fst_add, Prod.snd_add]; ring
        rw [this, show 2 * (dot u p + dot u q) / dot u u
          = 2 * dot u p / dot u u + 2 * dot u q / dot u u by ring, add_smul]; abel
      map_smul' := fun c p => by
        show Hfun u (c • p) = c • Hfun u p
        unfold Hfun
        have : dot u (c • p) = c * dot u p := by rw [dot_comm, dot_smul_left, dot_comm]
        rw [this, smul_sub, smul_smul]; congr 2; ring }
    (H_invol hu)

theorem householder_apply (u : P) (hu : dot u u ≠ 0) (p : P) :
    householder u hu p = Hfun u p := rfl

/-- `|det H| = 1`, since `H ∘ H = id`. -/
theorem det_H (u : P) (hu : dot u u ≠ 0) :
    |LinearMap.det ((householder u hu : P ≃ₗ[ℝ] P) : P →ₗ[ℝ] P)| = 1 := by
  set d := LinearMap.det ((householder u hu : P ≃ₗ[ℝ] P) : P →ₗ[ℝ] P)
  have hcomp : ((householder u hu : P ≃ₗ[ℝ] P) : P →ₗ[ℝ] P) ∘ₗ
      ((householder u hu : P ≃ₗ[ℝ] P) : P →ₗ[ℝ] P) = LinearMap.id := by
    ext <;> simp [householder_apply, H_invol hu]
  have hsq : d * d = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have : |d| * |d| = 1 := by rw [← abs_mul, hsq, abs_one]
  nlinarith [abs_nonneg d]

theorem H_lin (u : P) (hu : dot u u ≠ 0) (x y : P) (k : ℝ) :
    Hfun u (x + k • y) = Hfun u x + k • Hfun u y := by
  rw [← householder_apply u hu, LinearEquiv.map_add, LinearEquiv.map_smul]; rfl

theorem eq_of_dot_zero {v : P} (h : dot v v = 0) : v = 0 := by
  simp only [dot] at h
  have h1 : v.1.1 = 0 := by
    nlinarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2]
  have h2 : v.1.2 = 0 := by
    nlinarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2]
  have h3 : v.2 = 0 := by
    nlinarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2, mul_self_nonneg v.2]
  exact Prod.ext (Prod.ext h1 h2) h3

theorem H_ez {n : P} (hn : dot n n = 1) (hu : dot (ez - n) (ez - n) ≠ 0) :
    Hfun (ez - n) ez = n := by
  have h1 : dot (ez - n) ez = 1 - dot ez n := by
    simp only [dot, ez, Prod.fst_sub, Prod.snd_sub]; ring
  have h2 : dot (ez - n) (ez - n) = 2 * (1 - dot ez n) := by
    simp only [dot, ez, Prod.fst_sub, Prod.snd_sub] at hn ⊢; linear_combination hn
  have h3 : 1 - dot ez n ≠ 0 := by
    intro h; rw [h2, h, mul_zero] at hu; exact hu rfl
  unfold Hfun
  rw [h1, h2, show 2 * (1 - dot ez n) / (2 * (1 - dot ez n)) = 1 by field_simp, one_smul]
  abel

/-- **Conjugation:** `B_n = H ∘ B_{e_z} ∘ H` with `H` the reflection exchanging `e_z` and `n`. -/
theorem conj {n : P} (hn : dot n n = 1) (hu : dot (ez - n) (ez - n) ≠ 0) (φ : ℝ) (p : P) :
    boost m n φ p = Hfun (ez - n) (boostZ m φ (Hfun (ez - n) p)) := by
  rw [boostZ_eq_general]
  have e1 : dot ez (Hfun (ez - n) p) = dot n p := by
    rw [dot_comm, H_symm hu, dot_comm, H_ez hn hu]
  unfold boost
  rw [e1, H_Ω hu, H_lin _ hu, H_invol hu, H_ez hn hu]

/-- The boost maps the mass shell to itself: `ω(B_n p) = ω(p) cosh φ + (n·p) sinh φ`. -/
theorem energy (hm : 0 < m) {n : P} (hn : dot n n = 1) (φ : ℝ) (p : P) :
    Ω m (boost m n φ p) = Ω m p * cosh φ + dot n p * sinh φ := by
  by_cases hu : dot (ez - n) (ez - n) = 0
  · have hne : n = ez := (sub_eq_zero.1 (eq_of_dot_zero hu)).symm
    subst hne
    rw [← boostZ_eq_general, boostZ_energy hm]
    simp [dot, ez]
  · rw [conj hn hu, H_Ω hu, boostZ_energy hm, H_Ω hu]
    congr 2
    rw [show (Hfun (ez - n) p).2 = dot ez (Hfun (ez - n) p) by simp [dot, ez], dot_comm,
      H_symm hu, dot_comm, H_ez hn hu]

/-- Reflections preserve Lebesgue measure. -/
theorem H_preserving (u : P) (hu : dot u u ≠ 0) :
    MeasurePreserving (householder u hu) volume volume := by
  have hdet0 : LinearMap.det ((householder u hu : P ≃ₗ[ℝ] P) : P →ₗ[ℝ] P) ≠ 0 := by
    intro h; have := det_H u hu; rw [h, abs_zero] at this; exact zero_ne_one this
  haveI : (volume : Measure P).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
  refine ⟨(householder u hu).toContinuousLinearEquiv.continuous.measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure P) hdet0
  rw [abs_inv, det_H u hu, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

/-- **Invariance of `d³p/ω` under every boost.** -/
theorem invariant_general (hm : 0 < m) {n : P} (hn : dot n n = 1) (φ : ℝ) (g : P → ℝ)
    (hint : Integrable fun p => g p / Ω m p)
    (hint' : Integrable fun p => g (boost m n φ p) / Ω m p) :
    ∫ p, g (boost m n φ p) / Ω m p = ∫ p, g p / Ω m p := by
  by_cases hu : dot (ez - n) (ez - n) = 0
  · have hne : n = ez := (sub_eq_zero.1 (eq_of_dot_zero hu)).symm
    subst hne
    simp_rw [← boostZ_eq_general] at hint' ⊢
    exact invariant_measure3 hm φ g hint hint'
  · set H := householder (ez - n) hu
    have hdet := det_H (ez - n) hu
    have hΩ : ∀ p, Ω m (H p) = Ω m p := fun p => H_Ω hu p
    have hpres := H_preserving (ez - n) hu
    have hemb : MeasurableEmbedding H := H.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    -- step 1: substitute `p = H q`
    have s1 : ∫ p, g (boost m n φ p) / Ω m p
        = ∫ q, (g ∘ H) (boostZ m φ q) / Ω m q := by
      rw [← linear_invariant H hdet hΩ (fun p => g (boost m n φ p))]
      congr 1; funext q
      simp only [Function.comp, conj hn hu, householder_apply, H, H_invol hu]
    -- integrability of the pulled-back functions
    have i1 : Integrable fun q => (g ∘ H) q / Ω m q := by
      have := (hpres.integrable_comp_emb hemb).2 hint
      refine this.congr (Filter.Eventually.of_forall fun q => ?_)
      simp [Function.comp, hΩ]
    have i2 : Integrable fun q => (g ∘ H) (boostZ m φ q) / Ω m q := by
      have := (hpres.integrable_comp_emb hemb).2 hint'
      refine this.congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Function.comp, conj hn hu, householder_apply, H, H_invol hu, H_Ω hu]
    rw [s1, invariant_measure3 hm φ (g ∘ H) i1 i2]
    exact linear_invariant H hdet hΩ g

/-- **Unitarity** of the spin-0 representation of every boost on `L²(d³p/ω)`. -/
theorem unitary_general (hm : 0 < m) {n : P} (hn : dot n n = 1) (φ : ℝ) (ψ χ : P → ℝ)
    (hint : Integrable fun p => ψ p * χ p / Ω m p)
    (hint' : Integrable fun p => ψ (boost m n φ p) * χ (boost m n φ p) / Ω m p) :
    ∫ p, ψ (boost m n φ p) * χ (boost m n φ p) / Ω m p = ∫ p, ψ p * χ p / Ω m p :=
  invariant_general hm hn φ (fun p => ψ p * χ p) hint hint'

end FormalPhys.GeneralBoost
