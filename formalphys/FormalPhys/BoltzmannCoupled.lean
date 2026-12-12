import FormalPhys.LinearODE

/-!
# The coupled photon–baryon–metric system with time-dependent opacity is well posed

One Fourier mode `k ≠ 0` of the linearised Einstein–Boltzmann system in conformal Newtonian
gauge (Ma–Bertschinger variables, no polarization, no neutrinos), with the photon hierarchy
truncated at an arbitrary `ℓ_max = m + 1` (`F_{ℓ_max+1} = 0`). The state is
`(φ, δ_γ, θ_γ, δ_b, θ_b, (F_ℓ)_{2 ≤ ℓ ≤ ℓ_max})`, with photon shear `σ = F₂/2`. The background
enters only through continuous functions of conformal time: the conformal Hubble rate `ℋ ≠ 0`,
the opacity `κ = a n_e σ_T` (**any time dependence**), `g_γ = 4πGa²ρ̄_γ`, `g_b = 4πGa²ρ̄_b`,
`r = 4ρ̄_γ/3ρ̄_b` and the baryon sound speed `c_s²`. The equations are

* `ψ = φ − 4 g_γ σ / k²` (anisotropic stress),
* `φ' = (−(g_γ δ_γ + g_b δ_b) − k² φ)/(3ℋ) − ℋ ψ` (the `00` Einstein equation solved for `φ'`),
* `δ_γ' = −4θ_γ/3 + 4φ'`, `θ_γ' = k²(δ_γ/4 − σ) + k²ψ + κ(θ_b − θ_γ)`,
* `δ_b' = −θ_b + 3φ'`, `θ_b' = −ℋθ_b + c_s²k²δ_b + rκ(θ_γ − θ_b) + k²ψ`,
* `F_ℓ' = k/(2ℓ+1)(ℓF_{ℓ−1} − (ℓ+1)F_{ℓ+1}) − κ_ℓ F_ℓ`, `F₁ = 4θ_γ/3k`, `κ₂ = 9κ/10`,
  `κ_ℓ = κ` for `ℓ ≥ 3`.

Results:

* `rhs_linear`: the right-hand side is linear in the state, with coefficients continuous in time
  (`continuous_A`);
* `exists_solution`, `unique`: **for every initial state and every time interval there is
  exactly one solution**;
* `einstein_constraint`: along it, the `00` Einstein equation
  `k²φ + 3ℋ(φ' + ℋψ) = −(g_γδ_γ + g_bδ_b)` holds exactly.
-/

open Set

namespace FormalPhys.BoltzmannCoupled

/-- The background: continuous functions of conformal time. -/
structure Bg where
  k : ℝ
  hk : k ≠ 0
  H : ℝ → ℝ
  κ : ℝ → ℝ
  gγ : ℝ → ℝ
  gb : ℝ → ℝ
  r : ℝ → ℝ
  cs2 : ℝ → ℝ
  hH : ∀ t, H t ≠ 0
  cH : Continuous H
  cκ : Continuous κ
  cgγ : Continuous gγ
  cgb : Continuous gb
  cr : Continuous r
  ccs2 : Continuous cs2

variable (m : ℕ)

/-- The state `(φ, δ_γ, θ_γ, δ_b, θ_b, F)`, `F j = F_{j+2}`. -/
abbrev State := ℝ × ℝ × ℝ × ℝ × ℝ × (Fin m → ℝ)

variable {m}

/-- `F_{j+2}`, with the truncation `F_{ℓ_max+1} = 0`. -/
def Fget (F : Fin m → ℝ) (j : ℕ) : ℝ := if h : j < m then F ⟨j, h⟩ else 0

theorem Fget_add (F G : Fin m → ℝ) (j : ℕ) : Fget (F + G) j = Fget F j + Fget G j := by
  unfold Fget; split_ifs <;> simp

theorem Fget_smul (c : ℝ) (F : Fin m → ℝ) (j : ℕ) : Fget (c • F) j = c * Fget F j := by
  unfold Fget; split_ifs <;> simp

variable (B : Bg)

/-- Photon shear `σ = F₂/2`. -/
noncomputable def σ (X : State m) : ℝ := Fget X.2.2.2.2.2 0 / 2

/-- The potential `ψ = φ − 4 g_γ σ / k²`. -/
noncomputable def ψ (t : ℝ) (X : State m) : ℝ := X.1 - 4 * B.gγ t * σ X / B.k ^ 2

/-- `φ'` from the `00` Einstein equation. -/
noncomputable def φdot (t : ℝ) (X : State m) : ℝ :=
  (-(B.gγ t * X.2.1 + B.gb t * X.2.2.2.1) - B.k ^ 2 * X.1) / (3 * B.H t) - B.H t * ψ B t X

/-- `F_{ℓ−1}` for `ℓ = j + 2`, with `F₁ = 4θ_γ/3k`. -/
noncomputable def Fprev (X : State m) (j : ℕ) : ℝ :=
  if j = 0 then 4 * X.2.2.1 / (3 * B.k) else Fget X.2.2.2.2.2 (j - 1)

/-- The damping of `F_ℓ`: `9κ/10` for `ℓ = 2`, `κ` otherwise. -/
noncomputable def damp (t : ℝ) (j : ℕ) : ℝ := if j = 0 then 9 / 10 * B.κ t else B.κ t

/-- The right-hand side of the coupled system. -/
noncomputable def rhs (t : ℝ) (X : State m) : State m :=
  (φdot B t X,
   -(4 / 3) * X.2.2.1 + 4 * φdot B t X,
   B.k ^ 2 * (X.2.1 / 4 - σ X) + B.k ^ 2 * ψ B t X + B.κ t * (X.2.2.2.2.1 - X.2.2.1),
   -X.2.2.2.2.1 + 3 * φdot B t X,
   -B.H t * X.2.2.2.2.1 + B.cs2 t * B.k ^ 2 * X.2.2.2.1
     + B.r t * B.κ t * (X.2.2.1 - X.2.2.2.2.1) + B.k ^ 2 * ψ B t X,
   fun j => B.k / (2 * ((j : ℕ) + 2 : ℝ) + 1) * (((j : ℕ) + 2 : ℝ) * Fprev B X j
       - ((j : ℕ) + 3 : ℝ) * Fget X.2.2.2.2.2 ((j : ℕ) + 1))
     - damp B t j * Fget X.2.2.2.2.2 j)

theorem σ_add (X Y : State m) : σ (X + Y) = σ X + σ Y := by
  simp only [σ, Prod.snd_add, Fget_add]; ring

theorem σ_smul (c : ℝ) (X : State m) : σ (c • X) = c * σ X := by
  simp only [σ, Prod.smul_snd, Fget_smul]; ring

theorem ψ_add (t : ℝ) (X Y : State m) : ψ B t (X + Y) = ψ B t X + ψ B t Y := by
  simp only [ψ, σ_add, Prod.fst_add]; ring

theorem ψ_smul (t c : ℝ) (X : State m) : ψ B t (c • X) = c * ψ B t X := by
  simp only [ψ, σ_smul, Prod.smul_fst, smul_eq_mul]; ring

theorem φdot_add (t : ℝ) (X Y : State m) : φdot B t (X + Y) = φdot B t X + φdot B t Y := by
  simp only [φdot, ψ_add, Prod.fst_add, Prod.snd_add]; ring

theorem φdot_smul (t c : ℝ) (X : State m) : φdot B t (c • X) = c * φdot B t X := by
  simp only [φdot, ψ_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem Fprev_add (X Y : State m) (j : ℕ) : Fprev B (X + Y) j = Fprev B X j + Fprev B Y j := by
  unfold Fprev; split_ifs
  · simp only [Prod.snd_add, Prod.fst_add]; ring
  · simp only [Prod.snd_add, Fget_add]

theorem Fprev_smul (c : ℝ) (X : State m) (j : ℕ) : Fprev B (c • X) j = c * Fprev B X j := by
  unfold Fprev; split_ifs
  · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.smul_snd, Fget_smul]

/-- **The right-hand side is linear in the state.** -/
noncomputable def rhsL (t : ℝ) : State m →ₗ[ℝ] State m where
  toFun := rhs B t
  map_add' X Y := by
    simp only [rhs, φdot_add, ψ_add, σ_add, Fprev_add, Fget_add, Prod.fst_add, Prod.snd_add,
      Prod.mk_add_mk]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (funext fun j => ?_)))))
    simp only [Pi.add_apply]; ring
  map_smul' c X := by
    simp only [rhs, φdot_smul, ψ_smul, σ_smul, Fprev_smul, Fget_smul, Prod.smul_fst,
      Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, smul_eq_mul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (funext fun j => ?_)))))
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem rhs_linear (t : ℝ) (c₁ c₂ : ℝ) (X Y : State m) :
    rhs B t (c₁ • X + c₂ • Y) = c₁ • rhs B t X + c₂ • rhs B t Y := by
  have := (rhsL B t).map_add (c₁ • X) (c₂ • Y)
  rw [(rhsL B t).map_smul, (rhsL B t).map_smul] at this
  exact this

/-- The coefficient operator `A(t)`. -/
noncomputable def A (t : ℝ) : State m →L[ℝ] State m := LinearMap.toContinuousLinearMap (rhsL B t)

theorem A_apply (t : ℝ) (X : State m) : A B t X = rhs B t X := rfl

theorem continuous_rhs (X : State m) : Continuous fun t => rhs B t X := by
  have cH := B.cH; have cκ := B.cκ; have cgγ := B.cgγ; have cgb := B.cgb
  have cr := B.cr; have ccs2 := B.ccs2
  have cψ : Continuous fun t => ψ B t X := by unfold ψ; fun_prop
  have cφ : Continuous fun t => φdot B t X := by
    unfold φdot
    refine Continuous.sub ?_ (cH.mul cψ)
    exact Continuous.div (by fun_prop) (by fun_prop) fun t => mul_ne_zero three_ne_zero (B.hH t)
  have cd : ∀ j : ℕ, Continuous fun t => damp B t j := fun j => by
    unfold damp; split_ifs <;> fun_prop
  unfold rhs
  refine Continuous.prod_mk cφ (Continuous.prod_mk (by fun_prop) (Continuous.prod_mk
    (by fun_prop) (Continuous.prod_mk (by fun_prop) (Continuous.prod_mk (by fun_prop)
      (continuous_pi fun j => ?_)))))
  exact Continuous.sub continuous_const ((cd j).mul continuous_const)

/-- **The coefficients are continuous in time.** -/
theorem continuous_A : Continuous (A (m := m) B) :=
  continuous_clm_apply.2 fun X => continuous_rhs B X

/-- **Existence**: every initial state evolves on every interval `[0, T]`. -/
theorem exists_solution {T : ℝ} (hT : 0 ≤ T) (X₀ : State m) :
    ∃ X : ℝ → State m, X 0 = X₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt X (rhs B t (X t)) (Icc 0 T) t := by
  obtain ⟨X, h0, hX⟩ := LinearODE.exists_solution (A B) (fun _ => 0) (continuous_A B)
    continuous_const hT X₀
  exact ⟨X, h0, fun t ht => by simpa [A_apply] using hX t ht⟩

/-- **Uniqueness** of the evolution. -/
theorem unique {T : ℝ} {X Y : ℝ → State m}
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (rhs B t (X t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (rhs B t (Y t)) (Icc 0 T) t) (h0 : X 0 = Y 0) :
    EqOn X Y (Icc 0 T) :=
  LinearODE.unique (A B) (fun _ => 0) (continuous_A B) (fun t ht => by simpa [A_apply] using hX t ht)
    (fun t ht => by simpa [A_apply] using hY t ht) h0

/-- **The `00` Einstein equation holds** with `φ' = (rhs t X).1`. -/
theorem einstein_constraint (t : ℝ) (X : State m) :
    B.k ^ 2 * X.1 + 3 * B.H t * ((rhs B t X).1 + B.H t * ψ B t X)
      = -(B.gγ t * X.2.1 + B.gb t * X.2.2.2.1) := by
  have hH := B.hH t
  simp only [rhs, φdot]
  field_simp
  ring

/-- Along a solution, the metric potential evolves by the Einstein equation. -/
theorem einstein_along {T : ℝ} {X : ℝ → State m}
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (rhs B t (X t)) (Icc 0 T) t) (t : ℝ)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (X s).1) (rhs B t (X t)).1 (Icc 0 T) t ∧
      B.k ^ 2 * (X t).1 + 3 * B.H t * ((rhs B t (X t)).1 + B.H t * ψ B t (X t))
        = -(B.gγ t * (X t).2.1 + B.gb t * (X t).2.2.2.1) :=
  ⟨(hasFDerivAt_fst.comp_hasDerivWithinAt t (hX t ht) :), einstein_constraint B t (X t)⟩

end FormalPhys.BoltzmannCoupled
