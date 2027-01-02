/-
Pilot H: the uniformization theorem for lattices (Silverman, AEC, Ch. VI, Thm 5.1).

`PilotH.latticeUniformization`:
  ∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b

This is verbatim the named classical hypothesis `Iut.Multiradial.PrimeStrip.LatticeUniformization`
of the LANA repository lana-agents/iut (Iut/Multiradial/PrimeStrip/ArcLattice.lean, debt line
`LatticeUniformization` in scripts/debts.txt), stated with Mathlib's `PeriodPair.g₂ = 60 G₄`,
`PeriodPair.g₃ = 140 G₆` at the same Mathlib revision (v4.32.0).

Proof outline.
1. For `τ ∈ ℍ` and `c ≠ 0`, the period pair `(c, cτ)` has `G_k = c⁻ᵏ · 2ζ(k) · E_k(τ)`
   (Mathlib's `tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries`), so with `ζ(4) = π⁴/90`,
   `ζ(6) = π⁶/945`: `g₂ = c⁻⁴ (4π⁴/3) E₄(τ)`, `g₃ = c⁻⁶ (8π⁶/27) E₆(τ)`.
2. `J(τ) := E₄(τ)³ / Δ(τ)` is surjective onto `ℂ`: it is holomorphic (`Δ ≠ 0`), invariant under
   `SL(2, ℤ)`, and `‖J‖ → ∞` at `i∞` (`E₄ → 1`, `Δ → 0`). Its image is open (open mapping
   theorem) and closed (every value of norm `≤ R` is taken on a compact piece of the fundamental
   domain), hence all of `ℂ`.
3. Mathlib's `Δ = (E₄³ − E₆²)/1728` gives `g₂³ − 27 g₃² = c⁻¹² (4π⁴/3)³ · 1728 Δ(τ)`, so `J`
   controls the ratio `g₂³ : g₃²`; a suitable `c` then matches `(a, b)` exactly.
-/
import Mathlib

open UpperHalfPlane ModularForm EisensteinSeries ModularGroup Filter Topology Complex
open scoped MatrixGroups Real Modular

set_option autoImplicit false

noncomputable section

namespace PilotH.Uniformization

/-! ### 1. Lattice sums as sums over `ℤ × ℤ` -/

theorem G_eq_tsum_prod (L : PeriodPair) (k : ℕ) :
    L.G k = ∑' p : ℤ × ℤ, (((p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) ^ k)⁻¹ := by
  rw [PeriodPair.G, ← (L.latticeEquivProd.symm.toEquiv).tsum_eq]
  congr 1
  ext p
  simp [L.latticeEquiv_symm_apply]

/-- The period pair `(c, c τ)`. -/
def lat (c : ℂ) (hc : c ≠ 0) (τ : ℍ) : PeriodPair where
  ω₁ := c
  ω₂ := c * τ
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Complex.real_smul] at h
    have h' : (c : ℂ) * ((s : ℂ) + t * τ) = 0 := by linear_combination h
    have h2 : (s : ℂ) + t * τ = 0 := (mul_eq_zero.mp h').resolve_left hc
    have him := congrArg Complex.im h2
    have hre := congrArg Complex.re h2
    simp at him hre
    have ht : t = 0 := by
      rcases him with h | h
      · exact h
      · exact absurd h τ.im_pos.ne'
    subst ht
    simp at hre
    exact ⟨hre, rfl⟩

theorem tsum_prod_eq_tsum_eisSummand (k : ℕ) (τ : ℍ) :
    ∑' p : ℤ × ℤ, (((p.1 : ℂ) + p.2 * (τ : ℂ)) ^ k)⁻¹ =
      ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun v => (v 1, v 0)
      invFun := fun p => ![p.2, p.1]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  rw [← e.tsum_eq]
  congr 1
  ext v
  simp only [eisSummand, e, Equiv.coe_fn_mk, zpow_neg, zpow_natCast]
  ring_nf

theorem eisensteinSeries_eq_two_mul_E {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    eisensteinSeries (N := 1) 0 k τ = 2 * E hk τ := by
  have : E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [this]; ring

theorem G_lat {k : ℕ} (hk : 3 ≤ k) (c : ℂ) (hc : c ≠ 0) (τ : ℍ) :
    (lat c hc τ).G k = (c ^ k)⁻¹ * (2 * riemannZeta k * E hk τ) := by
  rw [G_eq_tsum_prod]
  have : ∀ p : ℤ × ℤ, (((p.1 : ℂ) * (lat c hc τ).ω₁ + p.2 * (lat c hc τ).ω₂) ^ k)⁻¹ =
      (c ^ k)⁻¹ * (((p.1 : ℂ) + p.2 * (τ : ℂ)) ^ k)⁻¹ := by
    intro p
    simp only [lat]
    rw [show (p.1 : ℂ) * c + p.2 * (c * τ) = c * (p.1 + p.2 * τ) by ring, mul_pow, mul_inv]
  simp_rw [this]
  rw [tsum_mul_left, tsum_prod_eq_tsum_eisSummand,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk, eisensteinSeries_eq_two_mul_E hk]
  ring

/-! ### 2. `ζ(6) = π⁶ / 945` -/

theorem bernoulli'_five : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, bernoulli'_five, Nat.choose]

theorem riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]
  norm_num [hb, Nat.factorial] at h
  rw [h]
  ring

theorem g₂_lat (c : ℂ) (hc : c ≠ 0) (τ : ℍ) :
    (lat c hc τ).g₂ = (c ^ 4)⁻¹ * (4 * π ^ 4 / 3) * E₄ τ := by
  rw [PeriodPair.g₂, G_lat (by norm_num) c hc τ]
  push_cast
  rw [riemannZeta_four]
  ring

theorem g₃_lat (c : ℂ) (hc : c ≠ 0) (τ : ℍ) :
    (lat c hc τ).g₃ = (c ^ 6)⁻¹ * (8 * π ^ 6 / 27) * E₆ τ := by
  rw [PeriodPair.g₃, G_lat (by norm_num) c hc τ]
  push_cast
  rw [riemannZeta_six]
  ring

/-! ### 3. Surjectivity of `J = E₄³ / Δ` -/

/-- The `j`-invariant `E₄³ / Δ`. -/
def J (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

theorem J_smul (g : SL(2, ℤ)) (τ : ℍ) : J (g • τ) = J τ := by
  have h4 := SlashInvariantForm.slash_action_eqn'' E₄
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩) τ
  have hΔ := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩) τ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ≠ 0 := denom_ne_zero _ _
  have e : g • τ = (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ := rfl
  rw [CuspForm.coe_discriminant] at hΔ
  unfold J
  rw [e, h4, hΔ]
  have hΔτ := discriminant_ne_zero τ
  simp only [zpow_ofNat] at *
  field_simp

theorem valueAtInfty_E₄ : valueAtInfty (E₄ : ℍ → ℂ) = 1 := by
  rw [← UpperHalfPlane.qExpansion_coeff_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact E_qExpansion_coeff_zero _ ⟨2, rfl⟩

theorem tendsto_E₄ : Tendsto (fun τ => E₄ τ) atImInfty (𝓝 1) := by
  obtain ⟨c, hc, hO⟩ := ModularFormClass.exp_decay_sub_atImInfty' (Γ := 𝒮ℒ) (k := 4) E₄
  have hexp : Tendsto (fun τ : ℍ => Real.exp (-c * τ.im)) atImInfty (𝓝 0) := by
    have : Tendsto (fun τ : ℍ => -c * τ.im) atImInfty atBot :=
      (tendsto_comap.const_mul_atTop_of_neg (by linarith) : _)
    exact Real.tendsto_exp_atBot.comp this
  have h0 := hO.trans_tendsto hexp
  rw [valueAtInfty_E₄] at h0
  simpa using h0.add_const 1

theorem tendsto_discriminant : Tendsto discriminant atImInfty (𝓝 0) :=
  discriminant_isZeroAtImInfty

theorem tendsto_norm_J : Tendsto (fun τ => ‖J τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ => ‖E₄ τ‖ ^ 3) atImInfty (𝓝 1) := by
    simpa using (tendsto_E₄.norm).pow 3
  have hΔ : Tendsto (fun τ => ‖discriminant τ‖) atImInfty (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_discriminant.norm, ?_⟩
    exact Eventually.of_forall fun τ => norm_pos_iff.mpr (discriminant_ne_zero τ)
  have hinv := tendsto_inv_nhdsGT_zero.comp hΔ
  have := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hE hinv
  refine this.congr fun τ => ?_
  simp [J, div_eq_mul_inv]

/-- The upper half plane in `ℂ`. -/
def U : Set ℂ := {z : ℂ | 0 < z.im}

theorem isOpen_U : IsOpen U := isOpen_lt continuous_const Complex.continuous_im

theorem convex_U : Convex ℝ U := by
  intro x hx y hy a b ha hb hab
  simp only [U, Set.mem_setOf_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at *
  rcases ha.eq_or_lt with rfl | ha'
  · simp at hab; subst hab; simpa using hy
  · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]

/-- `J` as a function on `ℂ`. -/
def g (z : ℂ) : ℂ := J (ofComplex z)

theorem differentiableOn_g : DifferentiableOn ℂ g U := by
  have h4 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)
  rw [CuspForm.coe_discriminant] at hΔ
  have := (h4.pow 3).div hΔ (fun z _ => discriminant_ne_zero _)
  exact this.congr fun z _ => rfl

theorem g_coe (τ : ℍ) : g τ = J τ := by simp [g, ofComplex_apply]

theorem range_J_eq : Set.range J = g '' U := by
  ext w
  constructor
  · rintro ⟨τ, rfl⟩; exact ⟨τ, τ.im_pos, g_coe τ⟩
  · rintro ⟨z, -, rfl⟩; exact ⟨_, rfl⟩

theorem isOpen_range_J : IsOpen (Set.range J) := by
  have han : AnalyticOnNhd ℂ g U := differentiableOn_g.analyticOnNhd isOpen_U
  rcases han.is_constant_or_isOpen convex_U.isPreconnected with ⟨w, hw⟩ | hopen
  · exfalso
    obtain ⟨τ, hτ⟩ := (tendsto_norm_J.eventually_gt_atTop ‖w‖).exists
    have := hw τ τ.im_pos
    rw [g_coe] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · rw [range_J_eq]; exact hopen U subset_rfl isOpen_U

theorem mem_fd_im (τ : ℍ) (h : τ ∈ 𝒟) : 1 / 2 ≤ τ.im := by
  have h3 := three_le_four_mul_im_sq_of_mem_fd h
  nlinarith [τ.im_pos]

theorem isClosed_range_J_inter (R : ℝ) : IsClosed (Set.range J ∩ Metric.closedBall 0 R) := by
  obtain ⟨M, hM⟩ := (atImInfty_mem _).mp (tendsto_norm_J.eventually_gt_atTop R)
  set M' := max M 1
  let K : Set ℂ := {z | |z.re| ≤ 1 / 2} ∩ {z | 1 / 2 ≤ z.im} ∩ {z | z.im ≤ M'}
  have hKc : IsClosed K :=
    ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)).inter
      (isClosed_le Complex.continuous_im continuous_const)
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / 2 + M')).subset ?_
    rintro z ⟨⟨h1, h2⟩, h3⟩
    simp only [Set.mem_setOf_eq] at h1 h2 h3
    rw [Metric.mem_closedBall, dist_zero_right]
    have habs : |z.im| ≤ M' := by rw [abs_of_nonneg (by linarith)]; exact h3
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hKU : K ⊆ U := fun z hz => by
    have := hz.1.2; simp only [Set.mem_setOf_eq] at this; show 0 < z.im; linarith
  have hgK : ContinuousOn g K := (differentiableOn_g.continuousOn).mono hKU
  have hK' : IsCompact (K ∩ g ⁻¹' Metric.closedBall 0 R) :=
    hK.of_isClosed_subset (hgK.preimage_isClosed_of_isClosed hKc Metric.isClosed_closedBall)
      Set.inter_subset_left
  have heq : Set.range J ∩ Metric.closedBall 0 R = g '' (K ∩ g ⁻¹' Metric.closedBall 0 R) := by
    ext w
    constructor
    · rintro ⟨⟨τ, rfl⟩, hw⟩
      obtain ⟨γ, hγ⟩ := exists_smul_mem_fd τ
      refine ⟨(γ • τ : ℍ), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp only [Set.mem_setOf_eq]; exact hγ.2
      · exact mem_fd_im _ hγ
      · simp only [Set.mem_setOf_eq]
        by_contra hlt
        push_neg at hlt
        have := hM (γ • τ) (le_trans (le_max_left _ _) hlt.le)
        rw [Set.mem_setOf_eq, J_smul] at this
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        linarith
      · simp only [Set.mem_preimage, g_coe, J_smul]; exact hw
      · rw [g_coe, J_smul]
    · rintro ⟨z, ⟨hzK, hzB⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, hzB⟩
  rw [heq]
  exact (hK'.image_of_continuousOn (hgK.mono Set.inter_subset_left)).isClosed

theorem isClosed_range_J : IsClosed (Set.range J) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  have hsub : w ∈ closure (Set.range J ∩ Metric.closedBall 0 (‖w‖ + 1)) := by
    rw [mem_closure_iff_nhds] at hw ⊢
    intro t ht
    obtain ⟨x, hxt, hxS⟩ := hw (t ∩ Metric.ball w 1)
      (Filter.inter_mem ht (Metric.ball_mem_nhds w one_pos))
    refine ⟨x, hxt.1, hxS, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := hxt.2
    rw [Metric.mem_ball, dist_eq_norm] at this
    linarith [norm_le_norm_add_norm_sub' x w, norm_sub_rev x w]
  rw [(isClosed_range_J_inter _).closure_eq] at hsub
  exact hsub.1

theorem J_surjective : Function.Surjective J := by
  intro w
  have h : Set.range J = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_range_J, isOpen_range_J⟩ ⟨_, ⟨UpperHalfPlane.I, rfl⟩⟩
  have : w ∈ Set.range J := by rw [h]; trivial
  exact this

/-! ### 4. The uniformization theorem -/

theorem exists_lat (a b : ℂ) (hab : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ (c : ℂ) (hc : c ≠ 0) (τ : ℍ), (lat c hc τ).g₂ = a ∧ (lat c hc τ).g₃ = b := by
  obtain ⟨τ, hτ⟩ := J_surjective (1728 * a ^ 3 / (a ^ 3 - 27 * b ^ 2))
  set E := E₄ τ
  set F := E₆ τ
  have hΔ : discriminant τ = (E ^ 3 - F ^ 2) / 1728 := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hEF : E ^ 3 - F ^ 2 ≠ 0 := by
    intro h; apply discriminant_ne_zero τ; rw [hΔ, h]; simp
  have key : 27 * E ^ 3 * b ^ 2 = a ^ 3 * F ^ 2 := by
    have hτ' : E ^ 3 / discriminant τ = 1728 * a ^ 3 / (a ^ 3 - 27 * b ^ 2) := hτ
    rw [hΔ] at hτ'
    have hD' : a ^ 3 - 27 * b ^ 2 ≠ 0 := hab
    field_simp at hτ'
    linear_combination (-1 : ℂ) * hτ'
  set α : ℂ := 4 * π ^ 4 / 3
  set β : ℂ := 8 * π ^ 6 / 27
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : α ≠ 0 := by simp [α, hπ]
  have hβ : β ≠ 0 := by simp [β, hπ]
  have hαβ : α ^ 3 = 27 * β ^ 2 := by simp only [α, β]; ring
  -- find `u ≠ 0` with `u² α E = a` and `u³ β F = b`
  obtain ⟨u, hu, hu2, hu3⟩ : ∃ u : ℂ, u ≠ 0 ∧ u ^ 2 * α * E = a ∧ u ^ 3 * β * F = b := by
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := by intro hb; apply hab; simp [hb]
      have hE : E = 0 := by
        have : 27 * E ^ 3 * b ^ 2 = 0 := by rw [key]; ring
        simpa [hb] using this
      have hF : F ≠ 0 := by intro hF; apply hEF; simp [hE, hF]
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (b / (β * F)) (by norm_num : 0 < 3)
      have hu0 : u ^ 3 ≠ 0 := by rw [hu]; exact div_ne_zero hb (mul_ne_zero hβ hF)
      refine ⟨u, fun h => hu0 (by rw [h]; ring), by simp [hE], ?_⟩
      rw [hu]; field_simp
    by_cases hb : b = 0
    · subst hb
      have hF : F = 0 := by
        have : a ^ 3 * F ^ 2 = 0 := by rw [← key]; ring
        simpa [ha] using this
      have hE : E ≠ 0 := by intro hE; apply hEF; simp [hE, hF]
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (a / (α * E)) (by norm_num : 0 < 2)
      have hu0 : u ^ 2 ≠ 0 := by rw [hu]; exact div_ne_zero ha (mul_ne_zero hα hE)
      refine ⟨u, fun h => hu0 (by rw [h]; ring), ?_, by simp [hF]⟩
      rw [hu]; field_simp
    · have hE : E ≠ 0 := by
        intro hE
        have : a ^ 3 * F ^ 2 = 0 := by rw [← key, hE]; ring
        have hF : F = 0 := by simpa [ha] using this
        apply hEF; simp [hE, hF]
      have hF : F ≠ 0 := by
        intro hF
        have : 27 * E ^ 3 * b ^ 2 = 0 := by rw [key, hF]; ring
        simp [hE, hb] at this
      refine ⟨b * α * E / (a * β * F), by simp [ha, hb, hα, hβ, hE, hF], ?_, ?_⟩
      · field_simp
        linear_combination (64 / 729 * (π : ℂ) ^ 12) * key
      · field_simp
        linear_combination (64 / 729 * (π : ℂ) ^ 12) * key
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by norm_num : 0 < 2)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hu hc.symm
  refine ⟨c, hc0, τ, ?_, ?_⟩
  · rw [g₂_lat, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
    rw [← hu2]; simp only [α, E]; field_simp
  · rw [g₃_lat, show c ^ 6 = (c ^ 2) ^ 3 by ring, hc]
    rw [← hu3]; simp only [β, F]; field_simp

end PilotH.Uniformization

/-- **The uniformization theorem for lattices** (Silverman, AEC, Ch. VI, Thm 5.1); verbatim the
statement `Iut.Multiradial.PrimeStrip.LatticeUniformization` of lana-agents/iut. -/
theorem PilotH.latticeUniformization :
    ∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b := by
  intro a b hab
  obtain ⟨c, hc, τ, h2, h3⟩ := PilotH.Uniformization.exists_lat a b hab
  exact ⟨_, h2, h3⟩

/-- The body of `Iut.Multiradial.PrimeStrip.LatticeUniformization` (lana-agents/iut,
`Iut/Multiradial/PrimeStrip/ArcLattice.lean`, line 60), copied verbatim. -/
def PilotH.LANALatticeUniformization : Prop :=
  ∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b

theorem PilotH.lanaLatticeUniformization_holds : PilotH.LANALatticeUniformization :=
  PilotH.latticeUniformization
