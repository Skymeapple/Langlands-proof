import FormalPhys.LinearODEBanach
import FormalPhys.BoltzmannCoupled

/-!
# The untruncated photon hierarchy coupled to the metric is well posed

`BoltzmannCoupled.lean` treats the photon hierarchy truncated at any `ℓ_max`. Here the hierarchy
is kept **infinite**: the multipoles `(F_ℓ)_{ℓ ≥ 2}` form a bounded sequence `G ∈ ℓ^∞`
(`G j = F_{j+2}`). The free-streaming coefficients `kℓ/(2ℓ+1)` and `k(ℓ+1)/(2ℓ+1)` are bounded by
`|k|`, so streaming is a **bounded operator** on `ℓ^∞` (`wshift`, `norm_wshift`). The whole
right-hand side is a sum of fixed bounded operators with continuous scalar coefficients, so it is
norm-continuous in time (`continuous_A`), and the Banach-space linear ODE theorem applies:

* `exists_solution`, `unique`: **for every initial state with bounded multipoles and every time
  interval there is exactly one solution** of the infinite coupled photon–baryon–metric system,
  with an opacity of any time dependence;
* `multipole_eq`: the multipole equations are
  `F_ℓ' = k/(2ℓ+1)(ℓF_{ℓ−1} − (ℓ+1)F_{ℓ+1}) − κ_ℓ F_ℓ` for every `ℓ ≥ 2`, with `kF₁ = 4θ_γ/3`;
* `einstein_constraint`: the `00` Einstein equation holds along solutions.
-/

open Set BoundedContinuousFunction

namespace FormalPhys.BoltzmannInfinite

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open FormalPhys.BoltzmannCoupled (Bg)

/-- Bounded multipole sequences. -/
abbrev MSeq := ℕ →ᵇ ℝ

/-- The state `(φ, δ_γ, θ_γ, δ_b, θ_b, G)`. -/
abbrev State := ℝ × ℝ × ℝ × ℝ × ℝ × MSeq

instance iTA1 : TopologicalAddGroup (State →L[ℝ] ℝ) := inferInstance
instance iCA1 : ContinuousAdd (State →L[ℝ] ℝ) := TopologicalAddGroup.toContinuousAdd
instance iCS1 : ContinuousSub (State →L[ℝ] ℝ) := TopologicalAddGroup.to_continuousSub
instance iSM1 : ContinuousSMul ℝ (State →L[ℝ] ℝ) := inferInstance
instance iTA2 : TopologicalAddGroup (State →L[ℝ] MSeq) := inferInstance
instance iCA2 : ContinuousAdd (State →L[ℝ] MSeq) := TopologicalAddGroup.toContinuousAdd
instance iCS2 : ContinuousSub (State →L[ℝ] MSeq) := TopologicalAddGroup.to_continuousSub
instance iSM2 : ContinuousSMul ℝ (State →L[ℝ] MSeq) := inferInstance

/-! ### Weighted shifts on `ℓ^∞` -/

theorem abs_wG_le {w : ℕ → ℝ} {σ : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ j, |w j| ≤ C) (G : MSeq)
    (j : ℕ) : |w j * G (σ j)| ≤ C * ‖G‖ := by
  rw [abs_mul]
  have := G.norm_coe_le_norm (σ j)
  rw [Real.norm_eq_abs] at this
  exact mul_le_mul (hw j) this (abs_nonneg _) hC

/-- The weighted shift `(W G) j = w j · G (σ j)`. -/
noncomputable def wshift (w : ℕ → ℝ) (σ : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ j, |w j| ≤ C) :
    MSeq →L[ℝ] MSeq :=
  LinearMap.mkContinuous
    { toFun := fun G => mkOfDiscrete (fun j => w j * G (σ j)) (2 * (C * ‖G‖)) fun x y => by
        rw [Real.dist_eq]
        show |w x * G (σ x) - w y * G (σ y)| ≤ _
        have h1 := abs_wG_le (σ := σ) hC hw G x
        have h2 := abs_wG_le (σ := σ) hC hw G y
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      map_add' := fun G H => by ext j; simp [mul_add]
      map_smul' := fun c G => by ext j; simp; ring }
    C fun G => by
      rw [norm_le (mul_nonneg hC (norm_nonneg _))]
      intro j
      simp only [LinearMap.coe_mk, AddHom.coe_mk, mkOfDiscrete_apply, Real.norm_eq_abs]
      exact abs_wG_le hC hw G j

theorem wshift_apply (w : ℕ → ℝ) (σ : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ j, |w j| ≤ C)
    (G : MSeq) (j : ℕ) : wshift w σ C hC hw G j = w j * G (σ j) := rfl

/-- `δ₀ = (1, 0, 0, …)`. -/
noncomputable def δ0 : MSeq :=
  mkOfDiscrete (fun j => if j = 0 then (1 : ℝ) else 0) 1 fun x y => by
    rw [Real.dist_eq]; dsimp only; split_ifs <;> norm_num

theorem stream_bound (k : ℝ) (j : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * (j : ℝ) + 5) :
    |k * a / (2 * (j : ℝ) + 5)| ≤ |k| := by
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 5 := by positivity
  rw [abs_div, abs_mul, abs_of_nonneg ha0, abs_of_pos hpos, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hpos).2 ha)

variable (B : Bg)

/-- Upward streaming: `G j ↦ −k(j+3)/(2j+5) G(j+1)`. -/
noncomputable def up : MSeq →L[ℝ] MSeq :=
  wshift (fun j => -(B.k * ((j : ℝ) + 3) / (2 * (j : ℝ) + 5))) (· + 1) |B.k| (abs_nonneg _)
    fun j => by rw [abs_neg]; exact stream_bound B.k j _ (by positivity) (by linarith [j.cast_nonneg (α := ℝ)])

/-- Downward streaming: `G j ↦ k(j+2)/(2j+5) G(j−1)` for `j ≥ 1`. -/
noncomputable def down : MSeq →L[ℝ] MSeq :=
  wshift (fun j => if j = 0 then 0 else B.k * ((j : ℝ) + 2) / (2 * (j : ℝ) + 5)) (· - 1) |B.k|
    (abs_nonneg _) fun j => by
      dsimp only
      split_ifs
      · simp
      · exact stream_bound B.k j _ (by positivity) (by linarith [j.cast_nonneg (α := ℝ)])

/-- The damping profile: `9/10` for `ℓ = 2`, `1` for `ℓ ≥ 3`. -/
noncomputable def dmp : MSeq →L[ℝ] MSeq :=
  wshift (fun j => if j = 0 then 9 / 10 else 1) id 1 zero_le_one fun j => by
    dsimp only
    split_ifs <;> norm_num [abs_of_pos]

/-! ### The coefficient operator -/

noncomputable def pφ : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
noncomputable def pδγ : State →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
noncomputable def pθγ : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
noncomputable def pδb : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
noncomputable def pθb : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))))
noncomputable def pG : State →L[ℝ] MSeq :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))))

/-- The shear `σ = F₂/2`. -/
noncomputable def σL : State →L[ℝ] ℝ := (1 / 2 : ℝ) • (evalCLM ℝ 0).comp pG

/-- Coefficients of `φ' = c₁ δ_γ + c₂ δ_b + c₃ φ + c₄ σ`. -/
noncomputable def c1 (t : ℝ) : ℝ := -B.gγ t / (3 * B.H t)
noncomputable def c2 (t : ℝ) : ℝ := -B.gb t / (3 * B.H t)
noncomputable def c3 (t : ℝ) : ℝ := -B.k ^ 2 / (3 * B.H t) - B.H t
noncomputable def c4 (t : ℝ) : ℝ := 4 * B.H t * B.gγ t / B.k ^ 2

noncomputable def φd (t : ℝ) : State →L[ℝ] ℝ :=
  c1 B t • pδγ + c2 B t • pδb + c3 B t • pφ + c4 B t • σL

noncomputable def ψL (t : ℝ) : State →L[ℝ] ℝ := pφ - (4 * B.gγ t / B.k ^ 2) • σL

noncomputable def δγd (t : ℝ) : State →L[ℝ] ℝ := (-4 / 3 : ℝ) • pθγ + (4 : ℝ) • φd B t

noncomputable def θγd (t : ℝ) : State →L[ℝ] ℝ :=
  B.k ^ 2 • ((1 / 4 : ℝ) • pδγ - σL) + B.k ^ 2 • ψL B t + B.κ t • (pθb - pθγ)

noncomputable def δbd (t : ℝ) : State →L[ℝ] ℝ := -pθb + (3 : ℝ) • φd B t

noncomputable def θbd (t : ℝ) : State →L[ℝ] ℝ :=
  (-B.H t) • pθb + (B.cs2 t * B.k ^ 2) • pδb + (B.r t * B.κ t) • (pθγ - pθb) + B.k ^ 2 • ψL B t

noncomputable def Gd (t : ℝ) : State →L[ℝ] MSeq :=
  (up B + down B).comp pG + ((8 / 15 : ℝ) • pθγ).smulRight δ0 - B.κ t • (dmp.comp pG)

/-- The coefficient operator `A(t)`. -/
noncomputable def A (t : ℝ) : State →L[ℝ] State :=
  (φd B t).prod ((δγd B t).prod ((θγd B t).prod ((δbd B t).prod ((θbd B t).prod (Gd B t)))))

/-! ### Continuity in time -/

theorem cont_c1 : Continuous (c1 B) :=
  Continuous.div (B.cgγ.neg) (continuous_const.mul B.cH) fun t => mul_ne_zero three_ne_zero (B.hH t)
theorem cont_c2 : Continuous (c2 B) :=
  Continuous.div (B.cgb.neg) (continuous_const.mul B.cH) fun t => mul_ne_zero three_ne_zero (B.hH t)
theorem cont_c3 : Continuous (c3 B) :=
  (Continuous.div continuous_const (continuous_const.mul B.cH)
    fun t => mul_ne_zero three_ne_zero (B.hH t)).sub B.cH
theorem cont_c4 : Continuous (c4 B) :=
  ((continuous_const.mul B.cH).mul B.cgγ).div_const _

theorem cont_φd : Continuous (φd B) := by
  unfold φd
  exact (((cont_c1 B).smul continuous_const).add ((cont_c2 B).smul continuous_const)).add
    ((cont_c3 B).smul continuous_const) |>.add ((cont_c4 B).smul continuous_const)

theorem cont_ψL : Continuous (ψL B) := by
  unfold ψL
  exact continuous_const.sub (((continuous_const.mul B.cgγ).div_const _).smul continuous_const)

/-- **`A` is norm-continuous in time.** -/
theorem continuous_A : Continuous (A B) := by
  have hprod : ∀ {M₁ M₂ : Type} [NormedAddCommGroup M₁] [NormedSpace ℝ M₁] [NormedAddCommGroup M₂]
      [NormedSpace ℝ M₂] {f : ℝ → State →L[ℝ] M₁} {g : ℝ → State →L[ℝ] M₂},
      Continuous f → Continuous g → Continuous fun t => (f t).prod (g t) := fun hf hg =>
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hf.prod_mk hg)
  have hδγ : Continuous (δγd B) := continuous_const.add (continuous_const.smul (cont_φd B))
  have hθγ : Continuous (θγd B) :=
    (continuous_const.add (continuous_const.smul (cont_ψL B))).add (B.cκ.smul continuous_const)
  have hδb : Continuous (δbd B) := continuous_const.add (continuous_const.smul (cont_φd B))
  have hθb : Continuous (θbd B) :=
    (((B.cH.neg.smul continuous_const).add ((B.ccs2.mul continuous_const).smul continuous_const)).add
      ((B.cr.mul B.cκ).smul continuous_const)).add (continuous_const.smul (cont_ψL B))
  have hG : Continuous (Gd B) := continuous_const.sub (B.cκ.smul continuous_const)
  exact hprod (cont_φd B) (hprod hδγ (hprod hθγ (hprod hδb (hprod hθb hG))))

/-! ### Well-posedness -/

/-- **Existence** for the infinite coupled system. -/
theorem exists_solution {T : ℝ} (hT : 0 ≤ T) (X₀ : State) :
    ∃ X : ℝ → State, X 0 = X₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt X (A B t (X t)) (Icc 0 T) t := by
  obtain ⟨X, h0, hX⟩ := LinearODEBanach.exists_solution (A B) (fun _ => 0) (continuous_A B)
    continuous_const hT X₀
  exact ⟨X, h0, fun t ht => by simpa using hX t ht⟩

/-- **Uniqueness** for the infinite coupled system. -/
theorem unique {T : ℝ} {X Y : ℝ → State}
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (A B t (X t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (A B t (Y t)) (Icc 0 T) t) (h0 : X 0 = Y 0) :
    EqOn X Y (Icc 0 T) :=
  LinearODE.unique (A B) (fun _ => 0) (continuous_A B) (fun t ht => by simpa using hX t ht)
    (fun t ht => by simpa using hY t ht) h0

/-! ### The equations -/

theorem A_G (t : ℝ) (X : State) : (A B t X).2.2.2.2.2 = Gd B t X := rfl

/-- **The multipole equations** for every `ℓ = j + 2 ≥ 2`. -/
theorem multipole_eq (t : ℝ) (X : State) (j : ℕ) :
    (A B t X).2.2.2.2.2 j =
      (if j = 0 then 8 / 15 * X.2.2.1
        else B.k * ((j : ℝ) + 2) / (2 * (j : ℝ) + 5) * X.2.2.2.2.2 (j - 1))
      - B.k * ((j : ℝ) + 3) / (2 * (j : ℝ) + 5) * X.2.2.2.2.2 (j + 1)
      - (if j = 0 then 9 / 10 else 1) * B.κ t * X.2.2.2.2.2 j := by
  rw [A_G]
  simp only [Gd, up, down, dmp, δ0, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, wshift_apply,
    mkOfDiscrete_apply, pG, pθγ, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, id]
  split_ifs <;> ring

/-- **The `00` Einstein equation** `k²φ + 3ℋ(φ' + ℋψ) = −(g_γδ_γ + g_bδ_b)`. -/
theorem einstein_constraint (t : ℝ) (X : State) :
    B.k ^ 2 * X.1 + 3 * B.H t * ((A B t X).1 + B.H t * ψL B t X)
      = -(B.gγ t * X.2.1 + B.gb t * X.2.2.2.1) := by
  have hH := B.hH t
  have hk := B.hk
  show B.k ^ 2 * X.1 + 3 * B.H t * (φd B t X + B.H t * ψL B t X) = _
  simp only [φd, ψL, c1, c2, c3, c4, σL, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    pφ, pδγ, pδb, pG, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    evalCLM_apply]
  field_simp
  ring

end FormalPhys.BoltzmannInfinite
