import FormalPhys.BoltzmannInfinite

/-!
# The full linear Einstein–Boltzmann system (Ma–Bertschinger, Newtonian gauge) is well posed

One Fourier mode `k ≠ 0` of the linearised Einstein–Boltzmann system with **photons including
polarization, baryons, cold dark matter, massless neutrinos and the metric**, all hierarchies
**untruncated** (multipoles in `ℓ^∞`), and Thomson scattering with an opacity `κ(η)` of any
time dependence. The state is `(φ, δ_γ, θ_γ, δ_b, θ_b, δ_ν, θ_ν, δ_c, θ_c)` together with the
photon temperature multipoles `F_ℓ` (`ℓ ≥ 2`), the polarization multipoles `G_ℓ` (`ℓ ≥ 0`) and
the neutrino multipoles `N_ℓ` (`ℓ ≥ 2`). With `σ_γ = F₂/2`, `σ_ν = N₂/2`, `Π = F₂ + G₀ + G₂`:

* `ψ = φ − 4(g_γσ_γ + g_νσ_ν)/k²`,
  `φ' = (−(g_γδ_γ + g_bδ_b + g_νδ_ν + g_cδ_c) − k²φ)/(3ℋ) − ℋψ`;
* `δ_γ' = −4θ_γ/3 + 4φ'`, `θ_γ' = k²(δ_γ/4 − σ_γ) + k²ψ + κ(θ_b − θ_γ)`;
* `δ_b' = −θ_b + 3φ'`, `θ_b' = −ℋθ_b + c_s²k²δ_b + rκ(θ_γ − θ_b) + k²ψ`;
* `δ_ν' = −4θ_ν/3 + 4φ'`, `θ_ν' = k²(δ_ν/4 − σ_ν) + k²ψ`;
* `δ_c' = −θ_c + 3φ'`, `θ_c' = −ℋθ_c + k²ψ`;
* `F_ℓ' = k/(2ℓ+1)(ℓF_{ℓ−1} − (ℓ+1)F_{ℓ+1}) − κF_ℓ + κΠ/10 δ_{ℓ2}`, `kF₁ = 4θ_γ/3`;
* `G_ℓ' = k/(2ℓ+1)(ℓG_{ℓ−1} − (ℓ+1)G_{ℓ+1}) + κ(−G_ℓ + Π/2 δ_{ℓ0} + Π/10 δ_{ℓ2})`;
* `N_ℓ' = k/(2ℓ+1)(ℓN_{ℓ−1} − (ℓ+1)N_{ℓ+1})`, `kN₁ = 4θ_ν/3`.

All streaming operators are bounded weighted shifts, so the coefficient operator is
norm-continuous in time (`continuous_A`), and:

* `exists_solution`, `unique`: **every initial state with bounded multipoles has exactly one
  evolution on every time interval**;
* `einstein_constraint`: the `00` Einstein equation holds along it.
-/

open Set BoundedContinuousFunction Filter Topology

namespace FormalPhys.BoltzmannMB

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

open FormalPhys.BoltzmannInfinite (MSeq wshift wshift_apply δ0)

/-- The background, with neutrino and dark-matter densities `g_ν = 4πGa²ρ̄_ν`, `g_c = 4πGa²ρ̄_c`. -/
structure BgMB extends FormalPhys.BoltzmannCoupled.Bg where
  gν : ℝ → ℝ
  gc : ℝ → ℝ
  cgν : Continuous gν
  cgc : Continuous gc

/-- The state: nine scalars and three multipole sequences. -/
abbrev State := (Fin 9 → ℝ) × MSeq × MSeq × MSeq

instance iTA1 : TopologicalAddGroup (State →L[ℝ] ℝ) := inferInstance
instance iCA1 : ContinuousAdd (State →L[ℝ] ℝ) := TopologicalAddGroup.toContinuousAdd
instance iCS1 : ContinuousSub (State →L[ℝ] ℝ) := TopologicalAddGroup.to_continuousSub
instance iSM1 : ContinuousSMul ℝ (State →L[ℝ] ℝ) := inferInstance
instance iTA2 : TopologicalAddGroup (State →L[ℝ] MSeq) := inferInstance
instance iCA2 : ContinuousAdd (State →L[ℝ] MSeq) := TopologicalAddGroup.toContinuousAdd
instance iCS2 : ContinuousSub (State →L[ℝ] MSeq) := TopologicalAddGroup.to_continuousSub
instance iSM2 : ContinuousSMul ℝ (State →L[ℝ] MSeq) := inferInstance
instance iTA3 : TopologicalAddGroup (State →L[ℝ] (Fin 9 → ℝ)) := inferInstance
instance iCA3 : ContinuousAdd (State →L[ℝ] (Fin 9 → ℝ)) := TopologicalAddGroup.toContinuousAdd

/-! ### Continuity of operator families into products -/

theorem continuous_prod_clm {M₁ M₂ : Type*} [NormedAddCommGroup M₁] [NormedSpace ℝ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℝ M₂] {f : ℝ → State →L[ℝ] M₁} {g : ℝ → State →L[ℝ] M₂}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun t => (f t).prod (g t) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hf.prod_mk hg)

/-! ### Fixed operators -/

theorem bound_div (k a d : ℝ) (ha0 : 0 ≤ a) (hd : 0 < d) (ha : a ≤ d) : |k * a / d| ≤ |k| := by
  rw [abs_div, abs_mul, abs_of_nonneg ha0, abs_of_pos hd, mul_div_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hd).2 ha)

/-- `δ₂ = (0, 0, 1, 0, …)`. -/
noncomputable def δ2 : MSeq :=
  mkOfDiscrete (fun j => if j = 2 then (1 : ℝ) else 0) 1 fun x y => by
    rw [Real.dist_eq]; dsimp only; split_ifs <;> norm_num

theorem hb_up2 (k : ℝ) : ∀ j : ℕ, |-(k * ((j : ℝ) + 3) / (2 * (j : ℝ) + 5))| ≤ |k| := fun j => by
  rw [abs_neg]; exact bound_div _ _ _ (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem hb_dn2 (k : ℝ) :
    ∀ j : ℕ, |(if j = 0 then 0 else k * ((j : ℝ) + 2) / (2 * (j : ℝ) + 5))| ≤ |k| := fun j => by
  split_ifs
  · simp
  · exact bound_div _ _ _ (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem hb_up0 (k : ℝ) : ∀ j : ℕ, |-(k * ((j : ℝ) + 1) / (2 * (j : ℝ) + 1))| ≤ |k| := fun j => by
  rw [abs_neg]; exact bound_div _ _ _ (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem hb_dn0 (k : ℝ) :
    ∀ j : ℕ, |(if j = 0 then 0 else k * (j : ℝ) / (2 * (j : ℝ) + 1))| ≤ |k| := fun j => by
  split_ifs
  · simp
  · exact bound_div _ _ _ (Nat.cast_nonneg j) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])

variable (B : BgMB)

/-- Streaming for multipoles `ℓ = j + 2` (temperature, neutrinos). -/
noncomputable def str2 : MSeq →L[ℝ] MSeq :=
  wshift (fun j => -(B.k * ((j : ℝ) + 3) / (2 * (j : ℝ) + 5))) (· + 1) |B.k| (abs_nonneg _)
      (hb_up2 B.k)
    + wshift (fun j => if j = 0 then 0 else B.k * ((j : ℝ) + 2) / (2 * (j : ℝ) + 5)) (· - 1)
      |B.k| (abs_nonneg _) (hb_dn2 B.k)

/-- Streaming for multipoles `ℓ = j` (polarization). -/
noncomputable def str0 : MSeq →L[ℝ] MSeq :=
  wshift (fun j => -(B.k * ((j : ℝ) + 1) / (2 * (j : ℝ) + 1))) (· + 1) |B.k| (abs_nonneg _)
      (hb_up0 B.k)
    + wshift (fun j => if j = 0 then 0 else B.k * (j : ℝ) / (2 * (j : ℝ) + 1)) (· - 1)
      |B.k| (abs_nonneg _) (hb_dn0 B.k)

/-- The scalar coordinates. -/
noncomputable def s (i : Fin 9) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 9 → ℝ) (MSeq × MSeq × MSeq))
noncomputable def pF : State →L[ℝ] MSeq :=
  (ContinuousLinearMap.fst ℝ MSeq (MSeq × MSeq)).comp
    (ContinuousLinearMap.snd ℝ (Fin 9 → ℝ) (MSeq × MSeq × MSeq))
noncomputable def pG : State →L[ℝ] MSeq :=
  (ContinuousLinearMap.fst ℝ MSeq MSeq).comp ((ContinuousLinearMap.snd ℝ MSeq (MSeq × MSeq)).comp
    (ContinuousLinearMap.snd ℝ (Fin 9 → ℝ) (MSeq × MSeq × MSeq)))
noncomputable def pN : State →L[ℝ] MSeq :=
  (ContinuousLinearMap.snd ℝ MSeq MSeq).comp ((ContinuousLinearMap.snd ℝ MSeq (MSeq × MSeq)).comp
    (ContinuousLinearMap.snd ℝ (Fin 9 → ℝ) (MSeq × MSeq × MSeq)))

noncomputable def σγ : State →L[ℝ] ℝ := (1 / 2 : ℝ) • (evalCLM ℝ 0).comp pF
noncomputable def σν : State →L[ℝ] ℝ := (1 / 2 : ℝ) • (evalCLM ℝ 0).comp pN
noncomputable def PiL : State →L[ℝ] ℝ :=
  (evalCLM ℝ 0).comp pF + (evalCLM ℝ 0).comp pG + (evalCLM ℝ 2).comp pG

/-! ### The coefficient operator -/

noncomputable def ψL (t : ℝ) : State →L[ℝ] ℝ :=
  s 0 - (4 / B.k ^ 2) • (B.gγ t • σγ + B.gν t • σν)

noncomputable def φd (t : ℝ) : State →L[ℝ] ℝ :=
  (-1 / (3 * B.H t)) • (B.gγ t • s 1 + B.gb t • s 3 + B.gν t • s 5 + B.gc t • s 7
    + B.k ^ 2 • s 0) - B.H t • ψL B t

/-- The nine scalar equations. -/
noncomputable def comps (t : ℝ) : Fin 9 → State →L[ℝ] ℝ :=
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

noncomputable def Fd (t : ℝ) : State →L[ℝ] MSeq :=
  (str2 B).comp pF + ((8 / 15 : ℝ) • s 2).smulRight δ0 - B.κ t • pF
    + (B.κ t / 10) • (PiL.smulRight δ0)

noncomputable def Gd (t : ℝ) : State →L[ℝ] MSeq :=
  (str0 B).comp pG
    + B.κ t • (-pG + ((1 / 2 : ℝ) • PiL).smulRight δ0 + ((1 / 10 : ℝ) • PiL).smulRight δ2)

noncomputable def Nd : State →L[ℝ] MSeq := (str2 B).comp pN + ((8 / 15 : ℝ) • s 6).smulRight δ0

/-- The scalar block `Σᵢ eᵢ ⊗ compsᵢ`. -/
noncomputable def scal (t : ℝ) : State →L[ℝ] (Fin 9 → ℝ) :=
  ∑ i, (comps B t i).smulRight (Pi.single i (1 : ℝ))

theorem scal_apply (t : ℝ) (X : State) (j : Fin 9) : scal B t X j = comps B t j X := by
  simp [scal, Finset.sum_apply, Pi.single_apply]

/-- The coefficient operator `A(t)`. -/
noncomputable def A (t : ℝ) : State →L[ℝ] State :=
  (scal B t).prod ((Fd B t).prod ((Gd B t).prod (Nd B)))

/-! ### Continuity and well-posedness -/

theorem cont_ψL : Continuous (ψL B) :=
  continuous_const.sub (continuous_const.smul
    ((B.cgγ.smul continuous_const).add (B.cgν.smul continuous_const)))

theorem cont_φd : Continuous (φd B) := by
  have hinv : Continuous fun t => -1 / (3 * B.H t) :=
    Continuous.div continuous_const (continuous_const.mul B.cH)
      fun t => mul_ne_zero three_ne_zero (B.hH t)
  exact (hinv.smul (((((B.cgγ.smul continuous_const).add (B.cgb.smul continuous_const)).add
    (B.cgν.smul continuous_const)).add (B.cgc.smul continuous_const)).add continuous_const)).sub
    (B.cH.smul (cont_ψL B))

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

/-- **`A` is norm-continuous in time.** -/
theorem continuous_A : Continuous (A B) := by
  have hF : Continuous (Fd B) :=
    (continuous_const.sub (B.cκ.smul continuous_const)).add
      ((B.cκ.div_const _).smul continuous_const)
  have hG : Continuous (Gd B) := continuous_const.add (B.cκ.smul continuous_const)
  have hS : Continuous (scal B) := by
    unfold scal
    refine continuous_finset_sum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ State (Fin 9 → ℝ)).continuous.comp
      (cont_comps B i)).clm_apply continuous_const
  exact continuous_prod_clm hS
    (continuous_prod_clm hF (continuous_prod_clm hG continuous_const))

/-- **Existence** for the full linear Einstein–Boltzmann system. -/
theorem exists_solution {T : ℝ} (hT : 0 ≤ T) (X₀ : State) :
    ∃ X : ℝ → State, X 0 = X₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt X (A B t (X t)) (Icc 0 T) t := by
  obtain ⟨X, h0, hX⟩ := LinearODEBanach.exists_solution (A B) (fun _ => 0) (continuous_A B)
    continuous_const hT X₀
  exact ⟨X, h0, fun t ht => by simpa using hX t ht⟩

/-- **Uniqueness** for the full linear Einstein–Boltzmann system. -/
theorem unique {T : ℝ} {X Y : ℝ → State}
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (A B t (X t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (A B t (Y t)) (Icc 0 T) t) (h0 : X 0 = Y 0) :
    EqOn X Y (Icc 0 T) :=
  LinearODE.unique (A B) (fun _ => 0) (continuous_A B) (fun t ht => by simpa using hX t ht)
    (fun t ht => by simpa using hY t ht) h0

/-- **The `00` Einstein equation**
`k²φ + 3ℋ(φ' + ℋψ) = −(g_γδ_γ + g_bδ_b + g_νδ_ν + g_cδ_c)`. -/
theorem einstein_constraint (t : ℝ) (X : State) :
    B.k ^ 2 * X.1 0 + 3 * B.H t * ((A B t X).1 0 + B.H t * ψL B t X)
      = -(B.gγ t * X.1 1 + B.gb t * X.1 3 + B.gν t * X.1 5 + B.gc t * X.1 7) := by
  have hH := B.hH t
  have e : (A B t X).1 0 = φd B t X := by
    show scal B t X 0 = _
    rw [scal_apply]; rfl
  rw [e]
  simp only [φd, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, s, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  field_simp
  ring

end FormalPhys.BoltzmannMB
