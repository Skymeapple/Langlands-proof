import FormalPhys.BoltzmannMB

/-!
# The linear Einstein–Boltzmann system with massive neutrinos is well posed

Extends `BoltzmannMB.lean` (photons with polarization, baryons, cold dark matter, massless
neutrinos, metric) by **massive neutrinos** in the Ma–Bertschinger form (their eq. 57), with
the momentum integral replaced by any quadrature over `Q` momentum nodes `q_j > 0`. For each
node the full untruncated hierarchy `Ψ_{j,ℓ}` (`ℓ ≥ 0`) evolves as
```
Ψ_{j,0}' = −v_j k Ψ_{j,1} − D_j φ',
Ψ_{j,1}' = v_j k/3 (Ψ_{j,0} − 2Ψ_{j,2}) − u_j D_j ψ,
Ψ_{j,ℓ}' = v_j k/(2ℓ+1) (ℓΨ_{j,ℓ−1} − (ℓ+1)Ψ_{j,ℓ+1}),
```
with `v_j = q_j/ε_j`, `ε_j = √(q_j² + a²m²)`, `u_j` the source coefficient (`ε_j k/(3q_j)` in
Ma–Bertschinger, here any continuous function) and `D_j = d ln f₀/d ln q`. The massive
neutrinos feed back on the metric through the quadrature weights: the density
`Σ_j W_j Ψ_{j,0}` enters `φ'` and the shear `Σ_j V_j Ψ_{j,2}` enters `ψ`.

* `speed_le_one`, `continuous_speed`: the physical streaming speed `v = q/√(q² + a²m²)`
  lies in `(0, 1]` (neutrinos are not superluminal) and is continuous in time for any
  continuous scale factor; so streaming is `v_j(t)` times the bounded operator `str0`;
* `continuous_A`: the coefficient operator is norm-continuous;
* `exists_solution`, `unique`: **every initial state with bounded multipoles has exactly
  one evolution on every time interval**, for every number of momentum nodes;
* `einstein_constraint`: the `00` Einstein equation including the massive-neutrino density.
-/

open Set BoundedContinuousFunction Filter Topology

namespace FormalPhys.BoltzmannMassive

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open FormalPhys.BoltzmannInfinite (MSeq wshift wshift_apply δ0)
open FormalPhys.BoltzmannMB (BgMB str0 str2 δ2)

/-- The physical streaming speed of a neutrino of comoving momentum `q` and mass `m`. -/
noncomputable def speed (q m a : ℝ) : ℝ := q / Real.sqrt (q ^ 2 + a ^ 2 * m ^ 2)

theorem speed_pos {q : ℝ} (hq : 0 < q) (m a : ℝ) : 0 < speed q m a :=
  div_pos hq (Real.sqrt_pos.2 (by positivity))

theorem speed_le_one {q : ℝ} (hq : 0 < q) (m a : ℝ) : speed q m a ≤ 1 := by
  unfold speed
  have hs : 0 < Real.sqrt (q ^ 2 + a ^ 2 * m ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_one hs]
  calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * m)])

theorem continuous_speed {q : ℝ} (hq : 0 < q) (m : ℝ) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous fun t => speed q m (a t) := by
  unfold speed
  refine continuous_const.div ((continuous_const.add ((ha.pow 2).mul continuous_const)).sqrt)
    fun t => (Real.sqrt_pos.2 (by positivity)).ne'

/-- `δ₁ = (0, 1, 0, …)`. -/
noncomputable def δ1 : MSeq :=
  mkOfDiscrete (fun j => if j = 1 then (1 : ℝ) else 0) 1 fun x y => by
    rw [Real.dist_eq]; dsimp only; split_ifs <;> norm_num

/-- Background with `Q` massive-neutrino momentum nodes. -/
structure BgNu (Q : ℕ) extends BgMB where
  v : Fin Q → ℝ → ℝ
  u : Fin Q → ℝ → ℝ
  W : Fin Q → ℝ → ℝ
  V : Fin Q → ℝ → ℝ
  D : Fin Q → ℝ
  cv : ∀ j, Continuous (v j)
  cu : ∀ j, Continuous (u j)
  cW : ∀ j, Continuous (W j)
  cV : ∀ j, Continuous (V j)

variable {Q : ℕ}

/-- The state: nine scalars, three multipole sequences and one hierarchy per momentum node. -/
abbrev State (Q : ℕ) := (Fin 9 → ℝ) × MSeq × MSeq × MSeq × (Fin Q → MSeq)

instance iTA1 : TopologicalAddGroup (State Q →L[ℝ] ℝ) := inferInstance
instance iCA1 : ContinuousAdd (State Q →L[ℝ] ℝ) := TopologicalAddGroup.toContinuousAdd
instance iCS1 : ContinuousSub (State Q →L[ℝ] ℝ) := TopologicalAddGroup.to_continuousSub
instance iSM1 : ContinuousSMul ℝ (State Q →L[ℝ] ℝ) := inferInstance
instance iTA2 : TopologicalAddGroup (State Q →L[ℝ] MSeq) := inferInstance
instance iCA2 : ContinuousAdd (State Q →L[ℝ] MSeq) := TopologicalAddGroup.toContinuousAdd
instance iCS2 : ContinuousSub (State Q →L[ℝ] MSeq) := TopologicalAddGroup.to_continuousSub
instance iSM2 : ContinuousSMul ℝ (State Q →L[ℝ] MSeq) := inferInstance
instance iTA3 : TopologicalAddGroup (State Q →L[ℝ] (Fin 9 → ℝ)) := inferInstance
instance iCA3 : ContinuousAdd (State Q →L[ℝ] (Fin 9 → ℝ)) := TopologicalAddGroup.toContinuousAdd
instance iTA4 : TopologicalAddGroup (State Q →L[ℝ] (Fin Q → MSeq)) := inferInstance
instance iCA4 : ContinuousAdd (State Q →L[ℝ] (Fin Q → MSeq)) :=
  TopologicalAddGroup.toContinuousAdd

theorem continuous_prod_clm {M₁ M₂ : Type*} [NormedAddCommGroup M₁] [NormedSpace ℝ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℝ M₂] {f : ℝ → State Q →L[ℝ] M₁}
    {g : ℝ → State Q →L[ℝ] M₂} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => (f t).prod (g t) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hf.prod_mk hg)

/-! ### Coordinates -/

noncomputable def sc : State Q →L[ℝ] (Fin 9 → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin 9 → ℝ) (MSeq × MSeq × MSeq × (Fin Q → MSeq))
noncomputable def rest : State Q →L[ℝ] (MSeq × MSeq × MSeq × (Fin Q → MSeq)) :=
  ContinuousLinearMap.snd ℝ (Fin 9 → ℝ) (MSeq × MSeq × MSeq × (Fin Q → MSeq))
noncomputable def s (i : Fin 9) : State Q →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp sc
noncomputable def pF : State Q →L[ℝ] MSeq :=
  (ContinuousLinearMap.fst ℝ MSeq (MSeq × MSeq × (Fin Q → MSeq))).comp rest
noncomputable def rest2 : State Q →L[ℝ] (MSeq × MSeq × (Fin Q → MSeq)) :=
  (ContinuousLinearMap.snd ℝ MSeq (MSeq × MSeq × (Fin Q → MSeq))).comp rest
noncomputable def pG : State Q →L[ℝ] MSeq :=
  (ContinuousLinearMap.fst ℝ MSeq (MSeq × (Fin Q → MSeq))).comp rest2
noncomputable def rest3 : State Q →L[ℝ] (MSeq × (Fin Q → MSeq)) :=
  (ContinuousLinearMap.snd ℝ MSeq (MSeq × (Fin Q → MSeq))).comp rest2
noncomputable def pN : State Q →L[ℝ] MSeq :=
  (ContinuousLinearMap.fst ℝ MSeq (Fin Q → MSeq)).comp rest3
noncomputable def pHall : State Q →L[ℝ] (Fin Q → MSeq) :=
  (ContinuousLinearMap.snd ℝ MSeq (Fin Q → MSeq)).comp rest3
noncomputable def pH (j : Fin Q) : State Q →L[ℝ] MSeq :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Q => MSeq) j).comp pHall

noncomputable def σγ : State Q →L[ℝ] ℝ := (1 / 2 : ℝ) • (evalCLM ℝ 0).comp pF
noncomputable def σν : State Q →L[ℝ] ℝ := (1 / 2 : ℝ) • (evalCLM ℝ 0).comp pN
noncomputable def PiL : State Q →L[ℝ] ℝ :=
  (evalCLM ℝ 0).comp pF + (evalCLM ℝ 0).comp pG + (evalCLM ℝ 2).comp pG

variable (B : BgNu Q)

/-- Massive-neutrino density `Σ_j W_j Ψ_{j,0}` and shear `Σ_j V_j Ψ_{j,2}`. -/
noncomputable def rhoH (t : ℝ) : State Q →L[ℝ] ℝ := ∑ j, B.W j t • (evalCLM ℝ 0).comp (pH j)
noncomputable def shH (t : ℝ) : State Q →L[ℝ] ℝ := ∑ j, B.V j t • (evalCLM ℝ 2).comp (pH j)

/-! ### The coefficient operator -/

noncomputable def ψL (t : ℝ) : State Q →L[ℝ] ℝ :=
  s 0 - (4 / B.k ^ 2) • (B.gγ t • σγ + B.gν t • σν + shH B t)

noncomputable def φd (t : ℝ) : State Q →L[ℝ] ℝ :=
  (-1 / (3 * B.H t)) • (B.gγ t • s 1 + B.gb t • s 3 + B.gν t • s 5 + B.gc t • s 7
    + rhoH B t + B.k ^ 2 • s 0) - B.H t • ψL B t

noncomputable def comps (t : ℝ) : Fin 9 → State Q →L[ℝ] ℝ :=
  ![φd B t,
    (-4 / 3 : ℝ) • s 2 + (4 : ℝ) • φd B t,
    B.k ^ 2 • ((1 / 4 : ℝ) • s 1 - σγ) + B.k ^ 2 • ψL B t + B.κ t • (s 4 - s 2),
    -s 4 + (3 : ℝ) • φd B t,
    (-B.H t) • s 4 + (B.cs2 t * B.k ^ 2) • s 3 + (B.r t * B.κ t) • (s 2 - s 4)
      + B.k ^ 2 • ψL B t,
    (-4 / 3 : ℝ) • s 6 + (4 : ℝ) • φd B t,
    B.k ^ 2 • ((1 / 4 : ℝ) • s 5 - σν) + B.k ^ 2 • ψL B t,
    -s 8 + (3 : ℝ) • φd B t,
    (-B.H t) • s 8 + B.k ^ 2 • ψL B t]

noncomputable def Fd (t : ℝ) : State Q →L[ℝ] MSeq :=
  (str2 B.toBgMB).comp pF + ((8 / 15 : ℝ) • s 2).smulRight δ0 - B.κ t • pF
    + (B.κ t / 10) • (PiL.smulRight δ0)

noncomputable def Gd (t : ℝ) : State Q →L[ℝ] MSeq :=
  (str0 B.toBgMB).comp pG
    + B.κ t • (-pG + ((1 / 2 : ℝ) • PiL).smulRight δ0 + ((1 / 10 : ℝ) • PiL).smulRight δ2)

noncomputable def Nd : State Q →L[ℝ] MSeq :=
  (str2 B.toBgMB).comp pN + ((8 / 15 : ℝ) • s 6).smulRight δ0

/-- One massive-neutrino hierarchy: streaming at speed `v_j` plus metric sources. -/
noncomputable def Hj (j : Fin Q) (t : ℝ) : State Q →L[ℝ] MSeq :=
  B.v j t • (str0 B.toBgMB).comp (pH j) - B.D j • (φd B t).smulRight δ0
    - (B.u j t * B.D j) • (ψL B t).smulRight δ1

/-- Insertion of one node's hierarchy. -/
noncomputable def ins (j : Fin Q) : MSeq →L[ℝ] (Fin Q → MSeq) :=
  ⟨LinearMap.single ℝ (fun _ : Fin Q => MSeq) j, by exact continuous_single (π := fun _ : Fin Q => MSeq) j⟩

noncomputable def Hd (t : ℝ) : State Q →L[ℝ] (Fin Q → MSeq) :=
  ∑ j, (ins j).comp (Hj B j t)

noncomputable def scal (t : ℝ) : State Q →L[ℝ] (Fin 9 → ℝ) :=
  ∑ i, (comps B t i).smulRight (Pi.single i (1 : ℝ))

theorem scal_apply (t : ℝ) (X : State Q) (j : Fin 9) : scal B t X j = comps B t j X := by
  simp [scal, Finset.sum_apply, Pi.single_apply]

theorem Hd_apply (t : ℝ) (X : State Q) (j : Fin Q) : Hd B t X j = Hj B j t X := by
  simp [Hd, ins, Finset.sum_apply, Pi.single_apply, LinearMap.single_apply]

/-- The coefficient operator `A(t)`. -/
noncomputable def A (t : ℝ) : State Q →L[ℝ] State Q :=
  (scal B t).prod ((Fd B t).prod ((Gd B t).prod ((Nd B).prod (Hd B t))))

/-! ### Continuity and well-posedness -/

theorem cont_rhoH : Continuous (rhoH B) :=
  continuous_finset_sum _ fun j _ => (B.cW j).smul continuous_const

theorem cont_shH : Continuous (shH B) :=
  continuous_finset_sum _ fun j _ => (B.cV j).smul continuous_const

theorem cont_ψL : Continuous (ψL B) :=
  continuous_const.sub (continuous_const.smul
    (((B.cgγ.smul continuous_const).add (B.cgν.smul continuous_const)).add (cont_shH B)))

theorem cont_φd : Continuous (φd B) := by
  have hinv : Continuous fun t => -1 / (3 * B.H t) :=
    Continuous.div continuous_const (continuous_const.mul B.cH)
      fun t => mul_ne_zero three_ne_zero (B.hH t)
  exact (hinv.smul ((((((B.cgγ.smul continuous_const).add (B.cgb.smul continuous_const)).add
    (B.cgν.smul continuous_const)).add (B.cgc.smul continuous_const)).add (cont_rhoH B)).add
    continuous_const)).sub (B.cH.smul (cont_ψL B))

theorem cont_comps (i : Fin 9) : Continuous fun t => comps B t i := by
  have hφ := cont_φd B
  have hψ := cont_ψL B
  fin_cases i
  · exact hφ
  · exact continuous_const.add (continuous_const.smul hφ)
  · exact (continuous_const.add (continuous_const.smul hψ)).add (B.cκ.smul continuous_const)
  · exact continuous_const.add (continuous_const.smul hφ)
  · exact (((B.cH.neg.smul continuous_const).add
      ((B.ccs2.mul continuous_const).smul continuous_const)).add
      ((B.cr.mul B.cκ).smul continuous_const)).add (continuous_const.smul hψ)
  · exact continuous_const.add (continuous_const.smul hφ)
  · exact continuous_const.add (continuous_const.smul hψ)
  · exact continuous_const.add (continuous_const.smul hφ)
  · exact (B.cH.neg.smul continuous_const).add (continuous_const.smul hψ)

theorem smulRight_cont {f : ℝ → State Q →L[ℝ] ℝ} (hf : Continuous f) (x : MSeq) :
    Continuous fun t => (f t).smulRight x :=
  ((ContinuousLinearMap.smulRightL ℝ (State Q) MSeq).continuous.comp hf).clm_apply
    continuous_const

theorem cont_Hj (j : Fin Q) : Continuous (Hj B j) :=
  (((B.cv j).smul continuous_const).sub
    (continuous_const.smul (smulRight_cont (cont_φd B) δ0))).sub
    ((((B.cu j).mul continuous_const)).smul (smulRight_cont (cont_ψL B) δ1))

/-- **`A` is norm-continuous in time.** -/
theorem continuous_A : Continuous (A B) := by
  have hF : Continuous (Fd B) :=
    (continuous_const.sub (B.cκ.smul continuous_const)).add
      ((B.cκ.div_const _).smul continuous_const)
  have hG : Continuous (Gd B) := continuous_const.add (B.cκ.smul continuous_const)
  have hS : Continuous (scal B) := by
    unfold scal
    refine continuous_finset_sum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (State Q) (Fin 9 → ℝ)).continuous.comp
      (cont_comps B i)).clm_apply continuous_const
  have hH : Continuous (Hd B) := by
    unfold Hd
    exact continuous_finset_sum _ fun j _ => continuous_const.clm_comp (cont_Hj B j)
  exact continuous_prod_clm hS (continuous_prod_clm hF
    (continuous_prod_clm hG (continuous_prod_clm continuous_const hH)))

/-- **Existence** with massive neutrinos. -/
theorem exists_solution {T : ℝ} (hT : 0 ≤ T) (X₀ : State Q) :
    ∃ X : ℝ → State Q, X 0 = X₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt X (A B t (X t)) (Icc 0 T) t := by
  obtain ⟨X, h0, hX⟩ := LinearODEBanach.exists_solution (A B) (fun _ => 0) (continuous_A B)
    continuous_const hT X₀
  exact ⟨X, h0, fun t ht => by simpa using hX t ht⟩

/-- **Uniqueness** with massive neutrinos. -/
theorem unique {T : ℝ} {X Y : ℝ → State Q}
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (A B t (X t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (A B t (Y t)) (Icc 0 T) t) (h0 : X 0 = Y 0) :
    EqOn X Y (Icc 0 T) :=
  LinearODE.unique (A B) (fun _ => 0) (continuous_A B) (fun t ht => by simpa using hX t ht)
    (fun t ht => by simpa using hY t ht) h0

/-- **The `00` Einstein equation with massive neutrinos**
`k²φ + 3ℋ(φ' + ℋψ) = −(g_γδ_γ + g_bδ_b + g_νδ_ν + g_cδ_c + Σ_j W_j Ψ_{j,0})`. -/
theorem einstein_constraint (t : ℝ) (X : State Q) :
    B.k ^ 2 * X.1 0 + 3 * B.H t * ((A B t X).1 0 + B.H t * ψL B t X)
      = -(B.gγ t * X.1 1 + B.gb t * X.1 3 + B.gν t * X.1 5 + B.gc t * X.1 7
          + rhoH B t X) := by
  have hH := B.hH t
  have e : (A B t X).1 0 = φd B t X := by
    show scal B t X 0 = _
    rw [scal_apply]; rfl
  rw [e]
  simp only [φd, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, s, sc, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  field_simp
  ring

/-- The massive-neutrino monopole equation `Ψ_{j,0}' = −v_j k Ψ_{j,1} − D_j φ'` along `A`. -/
theorem monopole_eq (t : ℝ) (X : State Q) (j : Fin Q) :
    (A B t X).2.2.2.2 j 0 = B.v j t * (str0 B.toBgMB (X.2.2.2.2 j)) 0
      - B.D j * φd B t X - B.u j t * B.D j * ψL B t X * δ1 0 := by
  show Hd B t X j 0 = _
  rw [Hd_apply]
  simp [Hj, pH, pHall, rest3, rest2, rest, δ0]
  ring

end FormalPhys.BoltzmannMassive
