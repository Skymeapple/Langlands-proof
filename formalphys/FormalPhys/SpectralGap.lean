import FormalPhys.SpectralCalculus

/-!
# Spectral projections across spectral gaps

Let `T` be an unbounded self-adjoint operator and `f(T)` its continuous functional calculus
(`SpectralCalculus.fT`).  Its spectrum is `σ(T) = ρ(σ(U) ∖ {1})`, the image of the spectrum of
the Cayley transform under the inverse Cayley map (`spec`).

* **Locality**: `f(T)` only depends on `f` restricted to `σ(T)` (`fT_congr`).
* **Spectral projections**: suppose `σ(T)` misses two open intervals `(c₁, d₁)` and
  `(c₂, d₂)` with `d₁ ≤ c₂`.  The tent function `τ`, equal to `1` on `[d₁, c₂]` and `0` off
  `(c₁, d₂)`, satisfies `τ² = τ` on `σ(T)`, so `P = τ(T)` is an **orthogonal projection**:
  `P² = P` (`proj_idem`) and `P* = P` (`proj_selfAdjoint`).  It is the spectral projection
  `1_{[d₁, c₂]}(T)` onto the part of the spectrum isolated by the two gaps, and does not
  depend on the choice of gaps (`proj_indep`).  It commutes with the resolvent
  (`proj_comm_resolvent`) and with every `f(T)` (`proj_comm`).
* **Detection**: `P = 0` if and only if `σ(T) ∩ [d₁, c₂] = ∅` (`proj_eq_zero_iff`).

This is the projection-valued spectral theorem for every set that is a union of spectral
components separated by gaps (e.g. an isolated eigenvalue, a band, or the part of the spectrum
below a gap: if `σ(T) ⊆ [m, ∞)` take `c₁ < d₁ < m`).  The general Borel case remains open in
the library.
-/

noncomputable section

open Complex ContinuousLinearMap Filter Topology Set

namespace FormalPhys.SpectralGap

open SAResolvent SpectralCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T)

/-- The spectrum of `T`: the inverse Cayley image of `σ(U) ∖ {1}`. -/
def spec : Set ℝ := ρ '' (spectrum ℂ (U hS) \ {1})

/-- **Locality** of the functional calculus. -/
theorem fT_congr {f h : ℝ → ℂ} (L : ℂ) (he : ∀ x ∈ spec hS, f x = h x) :
    fT hS f L = fT hS h L := by
  unfold fT
  apply cfc_congr
  intro z hz
  by_cases h1 : z = 1
  · simp [g, h1]
  · rw [g_of_ne h1, g_of_ne h1, he _ ⟨z, ⟨hz, h1⟩, rfl⟩]

/-! ### The tent function -/

variable (c₁ d₁ c₂ d₂ : ℝ)

/-- `1` on `[d₁, c₂]`, `0` off `(c₁, d₂)`, linear in between. -/
def tent (x : ℝ) : ℝ := max 0 (min 1 (min ((x - c₁) / (d₁ - c₁)) ((d₂ - x) / (d₂ - c₂))))

variable {c₁ d₁ c₂ d₂}

theorem continuous_tent : Continuous (tent c₁ d₁ c₂ d₂) := by
  unfold tent; fun_prop

theorem tent_left (h1 : c₁ < d₁) {x : ℝ} (hx : x ≤ c₁) : tent c₁ d₁ c₂ d₂ x = 0 := by
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem tent_right (h2 : c₂ < d₂) {x : ℝ} (hx : d₂ ≤ x) : tent c₁ d₁ c₂ d₂ x = 0 := by
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem tent_mid (h1 : c₁ < d₁) (h2 : c₂ < d₂) {x : ℝ} (hx : d₁ ≤ x) (hx' : x ≤ c₂) :
    tent c₁ d₁ c₂ d₂ x = 1 := by
  have ha : 1 ≤ (x - c₁) / (d₁ - c₁) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hb : 1 ≤ (d₂ - x) / (d₂ - c₂) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold tent
  rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one]

/-- The complex symbol. -/
def τ (c₁ d₁ c₂ d₂ : ℝ) (x : ℝ) : ℂ := (tent c₁ d₁ c₂ d₂ x : ℂ)

theorem adm_τ (h1 : c₁ < d₁) (h2 : c₂ < d₂) : Adm (τ c₁ d₁ c₂ d₂) 0 := by
  refine ⟨continuous_ofReal.comp continuous_tent, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isCompact_Icc (a := c₁) (b := d₂)).compl_mem_cocompact] with x hx
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · simp [τ, tent_left h1 hx.le]
  · simp [τ, tent_right h2 hx.le]

/-- The gap hypothesis: `σ(T)` misses `(c₁, d₁)` and `(c₂, d₂)`. -/
structure Gaps (hS : SA T) (c₁ d₁ c₂ d₂ : ℝ) : Prop where
  h1 : c₁ < d₁
  h2 : c₂ < d₂
  h12 : d₁ ≤ c₂
  gap1 : ∀ x ∈ spec hS, x ∉ Ioo c₁ d₁
  gap2 : ∀ x ∈ spec hS, x ∉ Ioo c₂ d₂

theorem τ_dichotomy (hg : Gaps hS c₁ d₁ c₂ d₂) {x : ℝ} (hx : x ∈ spec hS) :
    (τ c₁ d₁ c₂ d₂ x = 0 ∧ x ∉ Icc d₁ c₂) ∨ (τ c₁ d₁ c₂ d₂ x = 1 ∧ x ∈ Icc d₁ c₂) := by
  have g1 := hg.gap1 x hx
  have g2 := hg.gap2 x hx
  simp only [mem_Ioo, not_and_or, not_lt] at g1 g2
  have h1 := hg.h1; have h2 := hg.h2
  by_cases hl : x ≤ c₁
  · left; refine ⟨by simp [τ, tent_left h1 hl], fun h => by linarith [h.1]⟩
  by_cases hr : d₂ ≤ x
  · left; refine ⟨by simp [τ, tent_right h2 hr], fun h => by linarith [h.2]⟩
  push_neg at hl hr
  have hd1 : d₁ ≤ x := by rcases g1 with g | g <;> linarith
  have hc2 : x ≤ c₂ := by rcases g2 with g | g <;> linarith
  right; exact ⟨by simp [τ, tent_mid h1 h2 hd1 hc2], ⟨hd1, hc2⟩⟩

/-! ### The spectral projection -/

/-- `P = 1_{[d₁, c₂]}(T)`. -/
def proj (c₁ d₁ c₂ d₂ : ℝ) : H →L[ℂ] H := fT hS (τ c₁ d₁ c₂ d₂) 0

theorem proj_idem (hg : Gaps hS c₁ d₁ c₂ d₂) :
    proj hS c₁ d₁ c₂ d₂ * proj hS c₁ d₁ c₂ d₂ = proj hS c₁ d₁ c₂ d₂ := by
  have ha := adm_τ hg.h1 hg.h2
  unfold proj
  rw [← fT_mul hS ha ha, mul_zero]
  apply fT_congr
  intro x hx
  rcases τ_dichotomy hS hg hx with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

theorem proj_selfAdjoint : IsSelfAdjoint (proj hS c₁ d₁ c₂ d₂) :=
  fT_selfAdjoint hS (fun x => by simp [τ]) (by simp)

/-- `P` is an orthogonal projection. -/
theorem proj_orthogonal (hg : Gaps hS c₁ d₁ c₂ d₂) :
    IsIdempotentElem (proj hS c₁ d₁ c₂ d₂) ∧ IsSelfAdjoint (proj hS c₁ d₁ c₂ d₂) :=
  ⟨proj_idem hS hg, proj_selfAdjoint hS⟩

/-- `P` depends only on the spectral set `σ(T) ∩ [d₁, c₂]`, not on the gaps chosen. -/
theorem proj_indep {c₁' d₁' c₂' d₂' : ℝ} (hg : Gaps hS c₁ d₁ c₂ d₂)
    (hg' : Gaps hS c₁' d₁' c₂' d₂')
    (hsame : ∀ x ∈ spec hS, x ∈ Icc d₁ c₂ ↔ x ∈ Icc d₁' c₂') :
    proj hS c₁ d₁ c₂ d₂ = proj hS c₁' d₁' c₂' d₂' := by
  unfold proj
  apply fT_congr
  intro x hx
  have hs := hsame x hx
  rcases τ_dichotomy hS hg hx with ⟨h, hm⟩ | ⟨h, hm⟩ <;>
    rcases τ_dichotomy hS hg' hx with ⟨h', hm'⟩ | ⟨h', hm'⟩
  · rw [h, h']
  · exact absurd (hs.2 hm') hm
  · exact absurd (hs.1 hm) hm'
  · rw [h, h']

/-- `P` commutes with every operator of the functional calculus. -/
theorem proj_comm (hg : Gaps hS c₁ d₁ c₂ d₂) {f : ℝ → ℂ} {L : ℂ} (hf : Adm f L) :
    proj hS c₁ d₁ c₂ d₂ * fT hS f L = fT hS f L * proj hS c₁ d₁ c₂ d₂ := by
  have ha := adm_τ hg.h1 hg.h2
  unfold proj
  rw [← fT_mul hS ha hf, ← fT_mul hS hf ha, zero_mul, mul_zero]
  congr 1
  funext x; ring

/-- `P` commutes with the resolvent `(T + i)⁻¹`, hence reduces `T`. -/
theorem proj_comm_resolvent (hg : Gaps hS c₁ d₁ c₂ d₂) :
    proj hS c₁ d₁ c₂ d₂ * R hS 1 = R hS 1 * proj hS c₁ d₁ c₂ d₂ := by
  rw [← fT_resolvent hS]
  exact proj_comm hS hg adm_resolvent

/-- **Detection**: the spectral projection vanishes exactly when `σ(T) ∩ [d₁, c₂] = ∅`. -/
theorem proj_eq_zero_iff (hg : Gaps hS c₁ d₁ c₂ d₂) :
    proj hS c₁ d₁ c₂ d₂ = 0 ↔ ∀ x ∈ spec hS, x ∉ Icc d₁ c₂ := by
  have ha := adm_τ hg.h1 hg.h2
  constructor
  · intro h0 x hx hm
    obtain ⟨z, ⟨hz, hz1⟩, rfl⟩ := hx
    have hz1' : z ≠ 1 := hz1
    have hmem : (1 : ℂ) ∈ spectrum ℂ (proj hS c₁ d₁ c₂ d₂) := by
      unfold proj fT
      rw [cfc_map_spectrum (g (τ c₁ d₁ c₂ d₂) 0) (U hS) (by infer_instance)
        (continuousOn_g_spec hS ha)]
      refine ⟨z, hz, ?_⟩
      rw [g_of_ne hz1']
      simp [τ, tent_mid hg.h1 hg.h2 hm.1 hm.2]
    rw [h0, spectrum.mem_iff] at hmem
    apply hmem
    simp
  · intro h
    have e : proj hS c₁ d₁ c₂ d₂ = fT hS (fun _ => (0 : ℂ)) 0 := by
      unfold proj
      apply fT_congr
      intro x hx
      rcases τ_dichotomy hS hg hx with ⟨h', -⟩ | ⟨-, hm⟩
      · exact h'
      · exact absurd hm (h x hx)
    rw [e]
    unfold fT
    rw [show g (fun _ : ℝ => (0 : ℂ)) 0 = fun _ => 0 by funext z; simp [g]]
    exact cfc_const_zero ℂ (U hS)

end FormalPhys.SpectralGap
