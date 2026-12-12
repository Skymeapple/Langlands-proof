import FormalPhys.SpectralMeasure

/-!
# The spectrum is the support of the spectral projections

For a self-adjoint operator `T` (`SA T`):

* the Cayley map `c(x) = (x − i)/(x + i)` inverts `ρ` (`cayley_ρ`, `ρ_cayley'`), so
  `σ(T) = c⁻¹(σ(U))` (`spec_eq_preimage`) and **the spectrum is closed** (`isClosed_spec`);
* a point of the spectrum carries every window: `λ ∈ σ(T) ⟹ 1_{(λ−ε, λ+ε)}(T) ≠ 0`
  (`P_ne_zero`), by positivity of the calculus and the spectral mapping theorem for a tent
  peaked at `λ`;
* hence **`λ ∈ σ(T) ⟺ 1_{(λ−ε, λ+ε)}(T) ≠ 0` for every `ε > 0`** (`mem_spec_iff`): the spectrum is
  the support of the projection-valued measure;
* **the spectrum is the set of possible measurement outcomes**: for `λ ∈ σ(T)` and every
  `ε > 0` there is a unit state `ψ` found in `(λ − ε, λ + ε)` with probability `1`
  (`exists_localized`), and the spectral measure `μ_ψ` of that state gives the window full
  mass (`μ_localized`).
-/

open Complex ContinuousLinearMap Filter Topology Set

namespace FormalPhys.SpectralSupport

open SAResolvent SpectralCalculus SpectralGap SpectralInterval SpectralMeasure

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T)

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Closedness of the spectrum -/

/-- The Cayley map `c(x) = (x − i)/(x + i)`. -/
def cayley (x : ℝ) : ℂ := ((x : ℂ) - I) / ((x : ℂ) + I)

theorem add_I_ne (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem continuous_cayley : Continuous cayley :=
  (continuous_ofReal.sub continuous_const).div (continuous_ofReal.add continuous_const) add_I_ne

theorem cayley_ρ {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) (h1 : z ≠ 1) : cayley (ρ z) = z := by
  have hd : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold cayley
  rw [ρ_cayley hz h1]
  have hw : I * (1 + z) / (1 - z) + I = 2 * I / (1 - z) := by field_simp; ring
  rw [hw, div_eq_iff (div_ne_zero (by simp) hd)]
  field_simp
  ring

theorem cayley_mem_sphere (x : ℝ) : cayley x ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, cayley, norm_div]
  have h : ‖(x : ℂ) - I‖ = ‖(x : ℂ) + I‖ := by
    simp only [Complex.norm_eq_abs, Complex.abs_apply, Complex.normSq_apply, Complex.sub_re,
      Complex.ofReal_re, Complex.I_re, Complex.sub_im, Complex.ofReal_im, Complex.I_im,
      Complex.add_re, Complex.add_im]
    ring_nf
  rw [h, div_self (norm_ne_zero_iff.2 (add_I_ne x))]

theorem cayley_ne_one (x : ℝ) : cayley x ≠ 1 := by
  rw [cayley, Ne, div_eq_one_iff_eq (add_I_ne x)]
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

theorem ρ_cayley' (x : ℝ) : ρ (cayley x) = x := by
  apply Complex.ofReal_injective
  rw [ρ_cayley (cayley_mem_sphere x) (cayley_ne_one x), cayley]
  have hx := add_I_ne x
  have h1 : (1 : ℂ) - ((x : ℂ) - I) / ((x : ℂ) + I) = 2 * I / ((x : ℂ) + I) := by
    field_simp; ring
  have h2 : (1 : ℂ) + ((x : ℂ) - I) / ((x : ℂ) + I) = 2 * x / ((x : ℂ) + I) := by
    field_simp; ring
  rw [h1, h2]
  field_simp
  ring_nf

/-- `σ(T) = c⁻¹(σ(U))`. -/
theorem spec_eq_preimage : spec hS = cayley ⁻¹' spectrum ℂ (U hS) := by
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
    show cayley (ρ z) ∈ spectrum ℂ (U hS)
    rw [cayley_ρ (spectrum_U hS hz) hz1]
    exact hz
  · intro hx
    exact ⟨cayley x, ⟨hx, cayley_ne_one x⟩, ρ_cayley' x⟩

/-- **The spectrum of a self-adjoint operator is closed.** -/
theorem isClosed_spec : IsClosed (spec hS) := by
  rw [spec_eq_preimage]
  exact (spectrum.isClosed (U hS)).preimage continuous_cayley

/-! ### Spectral points carry every window -/

theorem win {l ε : ℝ} (hε : 0 < ε) : l - ε < l + ε := by linarith

theorem radm_tent {c₁ d₁ c₂ d₂ : ℝ} (h1 : c₁ < d₁) (h2 : c₂ < d₂) :
    RAdm (tent c₁ d₁ c₂ d₂) := by
  refine ⟨continuous_tent, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(isCompact_Icc (a := c₁) (b := d₂)).compl_mem_cocompact] with x hx
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact (tent_left h1 hx.le).symm
  · exact (tent_right h2 hx.le).symm

/-- **A spectral point carries every window**: `λ ∈ σ(T) ⟹ 1_{(λ−ε, λ+ε)}(T) ≠ 0`. -/
theorem P_ne_zero {l ε : ℝ} (hl : l ∈ spec hS) (hε : 0 < ε) : P hS (win (l := l) hε) ≠ 0 := by
  intro h0
  set a := l - ε
  set b := l + ε
  have hab : a < b := win hε
  have he1 : l - ε / 2 < l := by linarith
  have he2 : l < l + ε / 2 := by linarith
  set f := tent (l - ε / 2) l l (l + ε / 2)
  have hf : RAdm f := radm_tent he1 he2
  have hδ : δ a b 1 = ε / 2 := by simp only [a, b, δ]; push_cast; ring
  -- `f ≤ t₁`
  have hpos : ∀ x, 0 ≤ t a b 1 x - f x := fun x => by
    by_cases hx : l - ε / 2 ≤ x ∧ x ≤ l + ε / 2
    · rw [t_one hab 1 (by rw [hδ]; linarith [hx.1]) (by rw [hδ]; linarith [hx.2])]
      have hf1 : f x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      linarith
    · rw [not_and_or, not_le, not_le] at hx
      have hf0 : f x = 0 := by
        rcases hx with hx | hx
        · exact tent_left he1 hx.le
        · exact tent_right he2 hx.le
      rw [hf0]; linarith [t_nonneg (a := a) (b := b) 1 x]
  -- `f(T) = 0`
  have hzero : op hS f = 0 := by
    ext ψ
    have hp := op_nonneg hS ((radm_t hab 1).sub hf) hpos ψ
    rw [op_sub hS (radm_t hab 1) hf, sub_apply, inner_sub_left, map_sub] at hp
    have hq := q_le_P hS ψ hab 1
    rw [h0] at hq
    simp only [zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hq
    unfold q Pn at hq
    have hsq := op_sq_le hS hf (fun x => le_max_left _ _) (fun x => max_le zero_le_one
      (min_le_left _ _)) ψ
    have h3 : ‖op hS f ψ‖ = 0 := by nlinarith [norm_nonneg (op hS f ψ)]
    rw [zero_apply]
    exact norm_eq_zero.1 h3
  -- spectral mapping: `1 = f(λ) ∈ σ(f(T))`
  obtain ⟨z, ⟨hz, hz1⟩, rfl⟩ := hl
  have hz1' : z ≠ 1 := hz1
  have hmem : (1 : ℂ) ∈ spectrum ℂ (op hS f) := by
    unfold op fT
    rw [cfc_map_spectrum (g (fun x => (f x : ℂ)) 0) (U hS) (by infer_instance)
      (continuousOn_g_spec hS hf.adm)]
    refine ⟨z, hz, ?_⟩
    rw [g_of_ne hz1']
    simp [f, tent_mid he1 he2 le_rfl le_rfl]
  rw [hzero, spectrum.mem_iff] at hmem
  apply hmem
  simp

/-- **The spectrum is the support of the spectral projections**:
`λ ∈ σ(T) ⟺ 1_{(λ−ε, λ+ε)}(T) ≠ 0` for every `ε > 0`. -/
theorem mem_spec_iff (l : ℝ) :
    l ∈ spec hS ↔ ∀ ε (hε : 0 < ε), P hS (win (l := l) hε) ≠ 0 := by
  constructor
  · intro hl ε hε
    exact P_ne_zero hS hl hε
  · intro h
    by_contra hl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_spec hS).isOpen_compl l hl
    apply h ε hε
    apply P_eq_zero hS (win hε)
    intro x hx hxI
    have : x ∈ Metric.ball l ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hxI.1, hxI.2]
    exact hball this hx

/-- **Spectral points are possible measurement outcomes**: for `λ ∈ σ(T)` and `ε > 0` there is a
unit state found in `(λ − ε, λ + ε)` with probability one. -/
theorem exists_localized {l ε : ℝ} (hl : l ∈ spec hS) (hε : 0 < ε) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ P hS (win (l := l) hε) ψ = ψ := by
  set Pw := P hS (win (l := l) hε)
  have hne := P_ne_zero hS hl hε
  obtain ⟨φ, hφ⟩ : ∃ φ, Pw φ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (ContinuousLinearMap.ext hall)
  have hn : ‖Pw φ‖ ≠ 0 := norm_ne_zero_iff.2 hφ
  refine ⟨((‖Pw φ‖⁻¹ : ℝ) : ℂ) • Pw φ, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hn]
  · rw [map_smul, ← mul_apply, (P_idem hS (win (l := l) hε)).eq]

/-- The spectral measure of such a state gives the window full mass `1`. -/
theorem μ_localized {l ε : ℝ} (hε : 0 < ε) {ψ : H} (hψ : ‖ψ‖ = 1)
    (hP : P hS (win (l := l) hε) ψ = ψ) :
    SpectralMeasure.μ hS ψ (Ioo (l - ε) (l + ε)) = 1 := by
  rw [μ_Ioo hS ψ (win hε), hP, hψ]
  simp

end

end FormalPhys.SpectralSupport
