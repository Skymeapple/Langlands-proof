import FormalPhys.SmearedFields

/-!
# Free fields smeared over spacetime: the Klein–Gordon equation in the sense of distributions

`SmearedFields.lean` smears the Fock-space field with mode functions.  Here the field is
smeared with **spacetime** test functions, written mode by mode: a test function is a family
`h k : ℝ → ℂ` of compactly supported `C²` time profiles (the spatial Fourier coefficients of
`f(t, ·)`), and with the mode frequencies `ω k`,

  `h̃ k = ∫ e^{i ω_k t} h_k(t) dt`,  `φ(h) = φ_{modes}(h̃)` (`sfield`).

* `kg_mode`: `∫ e^{iωt} (h'' + ω² h) dt = 0` (two integrations by parts);
* `kg_field`: **`φ((∂_t² + ω²) h) = 0`**: the smeared free field satisfies the Klein–Gordon
  equation `(□ + m²) φ = 0` in the sense of distributions (with `ω_k² = κ_k² + m²`, the spatial
  part `−∂_x² + m²` acting on mode `k` as `ω_k²`);
* `time_covariance`: translating the test function in time by `s` multiplies `h̃ k` by
  `e^{i ω_k s}`: time-translation covariance, `φ(h(· − s)) = e^{iHs} φ(h) e^{−iHs}` on modes;
* `spacetime_commutator`: `[φ(h), φ(g)] = ⟨h̃, g̃⟩ − ⟨g̃, h̃⟩`, a c-number: the CCR as an
  operator-valued distribution on spacetime.
-/

noncomputable section

open Complex MeasureTheory FormalPhys.FockSpace FormalPhys.SmearedFields

namespace FormalPhys.SpacetimeSmearing

/-- `e^{iωt}`. -/
def phase (ω t : ℝ) : ℂ := exp (((ω * t : ℝ) : ℂ) * I)

theorem hasDerivAt_phase (ω t : ℝ) : HasDerivAt (phase ω) (ω * I * phase ω t) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((ω * s : ℝ) : ℂ) * I) (ω * I) t := by
    have := ((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const I
    simpa using this
  have := h1.cexp
  unfold phase
  convert this using 1
  ring

theorem continuous_phase (ω : ℝ) : Continuous (phase ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_phase ω t).continuousAt

theorem phase_add (ω s t : ℝ) : phase ω (s + t) = phase ω s * phase ω t := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- One integration by parts against `e^{iωt}`. -/
theorem ibp {ω : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    ∫ t, phase ω t * deriv u t = -(ω * I) * ∫ t, phase ω t * u t := by
  have hd : ∀ t, HasDerivAt u (deriv u t) t :=
    fun t => (hu.differentiable le_rfl t).hasDerivAt
  have hcu : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hsd : HasCompactSupport (deriv u) := hs.deriv
  have i1 : Integrable (phase ω * deriv u) :=
    ((continuous_phase ω).mul hcu).integrable_of_hasCompactSupport hsd.mul_left
  have i2 : Integrable ((fun t => ω * I * phase ω t) * u) :=
    ((continuous_const.mul (continuous_phase ω)).mul hu.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  have i3 : Integrable (phase ω * u) :=
    ((continuous_phase ω).mul hu.continuous).integrable_of_hasCompactSupport hs.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (hasDerivAt_phase ω) hd i1 i2 i3
  rw [h, ← integral_mul_left]
  rw [← integral_neg]
  congr 1; funext t; ring

/-- **Klein–Gordon on each mode**: `∫ e^{iωt}(h'' + ω²h) = 0`. -/
theorem kg_mode {ω : ℝ} {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h) (hs : HasCompactSupport h) :
    ∫ t, phase ω t * (deriv (deriv h) t + (ω : ℂ) ^ 2 * h t) = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv h) := hh.iterate_deriv' 1 1
  have hcd : Continuous (deriv (deriv h)) := hd1.continuous_deriv le_rfl
  have i1 : Integrable fun t => phase ω t * deriv (deriv h) t :=
    ((continuous_phase ω).mul hcd).integrable_of_hasCompactSupport hs.deriv.deriv.mul_left
  have i2 : Integrable fun t => phase ω t * ((ω : ℂ) ^ 2 * h t) :=
    ((continuous_phase ω).mul (continuous_const.mul hh.continuous)).integrable_of_hasCompactSupport
      (hs.mul_left).mul_left
  simp only [mul_add]
  rw [integral_add i1 i2, ibp hd1 hs.deriv, ibp (hh.of_le (by norm_num)) hs]
  have : ∫ t, phase ω t * ((ω : ℂ) ^ 2 * h t) = (ω : ℂ) ^ 2 * ∫ t, phase ω t * h t := by
    rw [← integral_mul_left]; congr 1; funext t; ring
  rw [this]
  ring_nf
  rw [I_sq]
  ring

/-- Mode transform `h̃ k = ∫ e^{iω_k t} h_k(t) dt`. -/
def tilde (ω : ℕ → ℝ) (h : ℕ → ℝ → ℂ) (k : ℕ) : ℂ := ∫ t, phase (ω k) t * h k t

/-- The field smeared with a spacetime test function. -/
def sfield (S : Finset ℕ) (ω : ℕ → ℝ) (h : ℕ → ℝ → ℂ) (ψ : Occ → ℂ) (n : Occ) : ℂ :=
  field S (tilde ω h) ψ n

/-- **The Klein–Gordon equation in the sense of distributions**: `φ((∂_t² + ω²)h) = 0`. -/
theorem kg_field (S : Finset ℕ) (ω : ℕ → ℝ) {h : ℕ → ℝ → ℂ} (hh : ∀ k, ContDiff ℝ 2 (h k))
    (hs : ∀ k, HasCompactSupport (h k)) (ψ : Occ → ℂ) (n : Occ) :
    sfield S ω (fun k t => deriv (deriv (h k)) t + (ω k : ℂ) ^ 2 * h k t) ψ n = 0 := by
  have h0 : tilde ω (fun k t => deriv (deriv (h k)) t + (ω k : ℂ) ^ 2 * h k t) = fun _ => 0 := by
    funext k; exact kg_mode (hh k) (hs k)
  unfold sfield
  rw [h0]
  simp [field, annF, creF]

/-- **Time-translation covariance**: `(h(· − s))~ = e^{iωs} h̃`. -/
theorem time_covariance (ω : ℕ → ℝ) (h : ℕ → ℝ → ℂ) (s : ℝ) (k : ℕ) :
    tilde ω (fun j t => h j (t - s)) k = phase (ω k) s * tilde ω h k := by
  unfold tilde
  have e : (fun t => phase (ω k) t * h k (t - s)) =
      fun t => phase (ω k) s * (phase (ω k) (t - s) * h k (t - s)) := by
    funext t
    rw [← mul_assoc, ← phase_add]
    congr 2; ring
  rw [e, integral_mul_left, integral_sub_right_eq_self (fun t => phase (ω k) t * h k t) s]

/-- **The CCR as a spacetime distribution**: `[φ(h), φ(g)] = ⟨h̃, g̃⟩ − ⟨g̃, h̃⟩`. -/
theorem spacetime_commutator (S : Finset ℕ) (ω : ℕ → ℝ) (h g : ℕ → ℝ → ℂ) (ψ : Occ → ℂ)
    (n : Occ) :
    sfield S ω h (sfield S ω g ψ) n - sfield S ω g (sfield S ω h ψ) n =
      (inner S (tilde ω h) (tilde ω g) - inner S (tilde ω g) (tilde ω h)) * ψ n :=
  field_commutator S _ _ ψ n

end FormalPhys.SpacetimeSmearing
