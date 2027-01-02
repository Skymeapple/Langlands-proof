# Definitions used by the five statements

Copied from `formal/PhysChem/`. Everything else in the statements is from Mathlib v4.37.1.

## A. Reaction networks (N9, N9a)

`ReactionNetwork.lean`

```lean
structure Network (S R : Type*) where
  src : R → S → ℕ
  tgt : R → S → ℕ
  k : R → ℝ
  k_nonneg : ∀ r, 0 ≤ k r
```

`ReactionNetwork.lean`

```lean
/-- The monomial `x^y = ∏ x_s^{y_s}`. -/
def mono (x : S → ℝ) (y : S → ℕ) : ℝ := ∏ s, x s ^ y s
```

`ReactionNetwork.lean`

```lean
/-- Mass-action flux of reaction `r` at concentrations `x`. -/
def flux (x : S → ℝ) (r : R) : ℝ := N.k r * mono x (N.src r)
```

`ReactionNetwork.lean`

```lean
/-- Right-hand side of the mass-action rate equation `dx_s/dt = Σ_r k_r x^{src r} (tgt - src)`. -/
def rhs (x : S → ℝ) (s : S) : ℝ := ∑ r, N.flux x r * ((N.tgt r s : ℝ) - N.src r s)
```

`DeficiencyZero.lean`

```lean
/-- The flux vector `a` balances every complex. -/
def BalancesComplexes (a : R → ℝ) : Prop :=
  ∀ y : S → ℕ, ∑ r with N.src r = y, a r = ∑ r with N.tgt r = y, a r
```

`DeficiencyZero.lean`

```lean
/-- The flux vector `a` balances every species. -/
def BalancesSpecies (a : R → ℝ) : Prop :=
  ∀ s, ∑ r, a r * ((N.tgt r s : ℝ) - N.src r s) = 0
```

`DeficiencyZero.lean`

```lean
/-- Deficiency zero. -/
def DeficiencyZero : Prop := ∀ a : R → ℝ, N.BalancesSpecies a → N.BalancesComplexes a
```

`DeficiencyZero.lean`

```lean
/-- One reaction step between complexes. -/
def Step (y y' : S → ℕ) : Prop := ∃ r, N.src r = y ∧ N.tgt r = y'
```

`DeficiencyZero.lean`

```lean
/-- Weakly reversible: every reaction can be undone by a chain of reactions. -/
def WeaklyReversible : Prop := ∀ r, Relation.ReflTransGen N.Step (N.tgt r) (N.src r)
```

`DeficiencyFormula.lean`

```lean
/-- The complexes: every left or right side of a reaction. -/
def Cpx := {y : S → ℕ // ∃ r, N.src r = y ∨ N.tgt r = y}
```

`DeficiencyFormula.lean`

```lean
/-- The left side of a reaction. -/
def srcC (r : R) : N.Cpx := ⟨N.src r, r, .inl rfl⟩
```

`DeficiencyFormula.lean`

```lean
/-- The right side of a reaction. -/
def tgtC (r : R) : N.Cpx := ⟨N.tgt r, r, .inr rfl⟩
```

`DeficiencyFormula.lean`

```lean
/-- Linkage classes: complexes up to chains of reactions in either direction. -/
def Linkage := Quot fun y y' : N.Cpx => ∃ r, N.srcC r = y ∧ N.tgtC r = y'
```

`DeficiencyFormula.lean`

```lean
/-- The dimension of the span of the reaction vectors `tgt r - src r`. -/
noncomputable def stoichDim : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun r => fun s => ((N.tgt r s : ℝ) - N.src r s)))
```

`DeficiencyFormula.lean`

```lean
/-- The deficiency `n - ℓ - s`. -/
noncomputable def deficiency : ℤ := (Nat.card N.Cpx : ℤ) - Nat.card N.Linkage - N.stoichDim
```

## B. Coulomb Hamiltonians (M2; also used in C and D)

`FreeHamiltonian.lean`

```lean
/-- Square-integrable wave functions on `E`. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure E)
```

`FreeHamiltonian.lean`

```lean
/-- An `L²` function as a tempered distribution. -/
noncomputable def distr (f : L2 E) : 𝓢'(E, ℂ) := Lp.toTemperedDistributionCLM ℂ volume 2 f
```

`FreeHamiltonian.lean`

```lean
/-- All `f ∈ L²` with `Δ f ∈ L²`. -/
def laplacianDomain : Submodule ℂ (L2 E) where
  carrier := {f | ∃ g : L2 E, distr g = -Δ (distr f)}
  -- proofs of linearity left out here
```

`FreeHamiltonian.lean`

```lean
/-- `-Δ` on `L²(E)`. -/
noncomputable def freeHamiltonian : L2 E →ₗ.[ℂ] L2 E where
  domain := laplacianDomain E
  toFun :=
    { toFun := fun f => f.2.choose
  -- proofs of linearity left out here
```

`KatoRellich.lean`

```lean
/-- `A + B` for `B` defined on the domain of `A`. -/
def addOn (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) : H →ₗ.[ℂ] H := ⟨A.domain, A.toFun + B⟩
```

`Coulomb.lean`

```lean
/-- Configurations of `N` electrons in `ℝ³`. -/
abbrev Config (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)
```

`Coulomb.lean`

```lean
/-- Position of electron `i`. -/
def pos (x : Config N) (i : Fin N) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun c => x (i, c)
```

`Coulomb.lean`

```lean
/-- Pairs of electrons, each counted once. -/
abbrev Pairs (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
```

`Coulomb.lean`

```lean
/-- The Coulomb potential of `N` electrons and nuclei with charges `Z` at `R`. -/
noncomputable def coulomb (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ)
    (x : Config N) : ℝ :=
  -∑ i, ∑ k, Z k / ‖pos x i - R k‖ + g * ∑ p : Pairs N, 1 / ‖pos x p.1.1 - pos x p.1.2‖
```

`Coulomb.lean`

```lean
/-- `u ↦ W u` on the domain of `-Δ`, for a real `W` that maps this domain into `L²`. -/
noncomputable def mulOp (W : E → ℝ)
    (hW : ∀ u : (freeHamiltonian E).domain, MemLp (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume) :
    (freeHamiltonian E).domain →ₗ[ℂ] L2 E where
  toFun u := (hW u).toLp _
  -- proofs of linearity left out here
```

`Coulomb.lean`

```lean
/-- The Schrödinger operator `-Δ + W` on the domain of `-Δ`. -/
noncomputable def schrodinger (W : E → ℝ)
    (hW : ∀ u : (freeHamiltonian E).domain, MemLp (fun x => (W x : ℂ) * (u : L2 E) x) 2 volume) :
    L2 E →ₗ.[ℂ] L2 E := addOn (freeHamiltonian E) (mulOp W hW)
```

`Coulomb.lean`

```lean
/-- The Coulomb Hamiltonian of an atom or molecule, on `{f ∈ L² | Δ f ∈ L²}`. -/
noncomputable def molecularHamiltonian (N : ℕ) (Z : Fin M → ℝ)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ) : L2 (Config N) →ₗ.[ℂ] L2 (Config N) :=
  schrodinger (coulomb Z R g) fun u => ((coulomb_isCoulombSum Z R g).memLp_and_bound u).1
```

## C. Density functional (M5, M5d)

`Compactness.lean`

```lean
/-- `∫ w |f|²`. -/
noncomputable def wint (w : E → ℝ≥0∞) (f : L2 E) : ℝ≥0∞ := ∫⁻ x, w x * ‖f x‖ₑ ^ 2
```

`Compactness.lean`

```lean
noncomputable def kinW (ξ : E) : ℝ≥0∞ := ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2)
```

`Compactness.lean`

```lean
/-- Kinetic energy `∫ |2πξ|² |𝓕 f|²`, in `[0, ∞]`. -/
noncomputable def kin (f : L2 E) : ℝ≥0∞ := wint kinW (𝓕 f : L2 E)
```

`DensityFunctional.lean`

```lean
abbrev R3 := EuclideanSpace ℝ (Fin 3)
```

`DensityFunctional.lean`

```lean
/-- Wave functions of `N` particles with `q` spin states. -/
abbrev Wave := (Fin N → Fin q) → L2 (Config N)
```

`DensityFunctional.lean`

```lean
/-- Exchange of particles: `(swapIso σ x)(i, c) = x(σ⁻¹ i, c)`. -/
noncomputable def swapIso (σ : Equiv.Perm (Fin N)) : Config N ≃ₗᵢ[ℝ] Config N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.prodCongr (Equiv.refl (Fin 3)))
```

`DensityFunctional.lean`

```lean
/-- `f ↦ f ∘ swapIso σ` on `L²`. -/
noncomputable def swapL (σ : Equiv.Perm (Fin N)) : L2 (Config N) →ₗᵢ[ℂ] L2 (Config N) :=
  Lp.compMeasurePreservingₗᵢ ℂ (swapIso σ) (swapIso σ).measurePreserving
```

`DensityFunctional.lean`

```lean
/-- `ψ(x ∘ σ⁻¹, s ∘ σ⁻¹) = sign σ · ψ(x, s)`. -/
def Antisym (ψ : Wave N q) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (s : Fin N → Fin q),
    swapL σ (ψ (s ∘ σ.symm)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ s
```

`DensityFunctional.lean`

```lean
/-- Normalised antisymmetric wave functions. -/
structure IsFermi (ψ : Wave N q) : Prop where
  antisym : Antisym ψ
  norm : ∑ s, ‖ψ s‖ₑ ^ 2 = 1
```

`DensityFunctional.lean`

```lean
/-- `ρ(B) = Σ_i P(x_i ∈ B)`. -/
noncomputable def dens (ψ : Wave N q) : Measure R3 :=
  ∑ s, ∑ i, ((volume : Measure (Config N)).withDensity fun x => ‖ψ s x‖ₑ ^ 2).map fun x => pos x i
```

`DensityFunctional.lean`

```lean
/-- Repulsion `g Σ_{i<j} 1/|x_i - x_j|`. -/
noncomputable def repulsion (g : ℝ) (x : Config N) : ℝ :=
  g * ∑ p : Pairs N, 1 / ‖pos x p.1.1 - pos x p.1.2‖
```

`DensityFunctional.lean`

```lean
/-- Kinetic energy plus repulsion. -/
noncomputable def internal (g : ℝ) (ψ : Wave N q) : ℝ≥0∞ :=
  ∑ s, (kin (ψ s) + wint (fun x => ENNReal.ofReal (repulsion g x)) (ψ s))
```

`DensityFunctional.lean`

```lean
/-- **The Levy–Lieb functional.** -/
noncomputable def levyLieb (g : ℝ) (ρ : Measure R3) : ℝ≥0∞ :=
  ⨅ ψ : {ψ : Wave N q // IsFermi ψ ∧ dens ψ = ρ}, internal g ψ.1
```

`HohenbergKohn.lean`

```lean
/-- The potential of nuclei with charges `Z` at `R`. -/
noncomputable def nuclear (Z : Fin M → ℝ) (R : Fin M → R3) (y : R3) : ℝ := -∑ k, Z k / ‖y - R k‖
```

`HohenbergKohn.lean`

```lean
/-- `ψ` is a ground state for the external potential `v`. -/
structure IsGround (g : ℝ) (v : R3 → ℝ) (ψ : Wave N q) : Prop where
  fermi : IsFermi ψ
  finite : internal g ψ ≠ ⊤
  energy : totalEnergy g v ψ = fermiEnergy N q g v
```

`DensityFunctional.lean`

```lean
/-- `|V f|² ≤ C (⟪f, -Δ f⟫ + |f|²)`. -/
def FormBdd (V : Config N → ℝ) : Prop :=
  Measurable V ∧ ∃ C : ℝ≥0, ∀ f, wint (fun x => ‖V x‖ₑ ^ 2) f ≤ C * (kin f + ‖f‖ₑ ^ 2)
```

`DensityFunctional.lean`

```lean
/-- Admissible external potentials. Bounded potentials and Coulomb potentials of nuclei qualify, see
`isPotential_of_bounded` and `nuclear_isPotential`. -/
def IsPotential (v : R3 → ℝ) : Prop :=
  Measurable v ∧ ∀ i : Fin N, FormBdd fun x => v (pos x i)
```

`DensityFunctional.lean`

```lean
/-- Ground state energy: infimum over all fermionic states with finite internal energy. -/
noncomputable def fermiEnergy (g : ℝ) (v : R3 → ℝ) : ℝ :=
  ⨅ ψ : {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤}, totalEnergy g v ψ.1
```

`DensityFunctional.lean`

```lean
/-- Total energy `⟪ψ, (-Δ + repulsion + Σ v(x_i)) ψ⟫`, for states with finite internal energy. -/
noncomputable def totalEnergy (g : ℝ) (v : R3 → ℝ) (ψ : Wave N q) : ℝ :=
  (internal g ψ).toReal + ∫ y, v y ∂(dens ψ)
```

## D. Energies (M6)

`RayleighRitz.lean`

```lean
/-- Energy expectation `⟪u, T u⟫ / ‖u‖²`. -/
noncomputable def energy (T : H →ₗ.[ℂ] H) (u : T.domain) : ℝ :=
  (⟪(u : H), T u⟫_ℂ).re / ‖(u : H)‖ ^ 2
```

`RayleighRitz.lean`

```lean
noncomputable def groundEnergy (T : H →ₗ.[ℂ] H) : ℝ := ⨅ u : {u : T.domain // u ≠ 0}, energy T u
```

`HydrogenIon.lean`

```lean
/-- One electron and two protons. -/
noncomputable def h2plus (A B : R3) : ℝ := groundEnergy (molecularHamiltonian 1 (fun _ : Fin 2 => 1) ![A, B] 0)
```

`HydrogenIon.lean`

```lean
/-- The Boys function `F₀(t) = ∫₀¹ exp(-t s²) ds`. -/
noncomputable def boys (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (-(t * s ^ 2))
```

`CoulombBound.lean`

```lean
/-- Attraction `Σ_i Σ_k Z_k / |x_i - R_k|`. -/
noncomputable def attraction (Z : Fin M → ℝ) (R : Fin M → R3) (x : Config N) : ℝ :=
  ∑ i, ∑ k, Z k / ‖pos x i - R k‖
```

`HohenbergKohn.lean`

```lean
/-- `∫ V |f|²`. -/
noncomputable def vint (V : Config N → ℝ) (f : L2 (Config N)) : ℝ := ∫ x, V x * ‖f x‖ ^ 2
```

`HohenbergKohn.lean`

```lean
/-- The total potential. -/
noncomputable def fullPot (g : ℝ) (v : R3 → ℝ) (x : Config N) : ℝ :=
  repulsion g x + ∑ i, v (pos x i)
```

## E. Collision operator (L5b)

`Collision.lean`

```lean
/-- Velocities after the collision. -/
def collide (ω : E) (p : E × E) : E × E := (p.1 - ⟪p.1 - p.2, ω⟫_ℝ • ω, p.2 + ⟪p.1 - p.2, ω⟫_ℝ • ω)
```

`HTheorem.lean`

```lean
/-- Unit vectors. -/
abbrev Sph (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
```

`HTheorem.lean`

```lean
/-- Surface measure on the unit sphere. -/
noncomputable def sph : Measure (Sph E) := (volume : Measure E).toSphere
```

`HTheorem.lean`

```lean
/-- `|⟨v - w, ω⟩| (f(v') f(w') - f(v) f(w))`. -/
def J (f : E → ℝ) (q : Sph E × E × E) : ℝ :=
  |⟪q.2.1 - q.2.2, (q.1 : E)⟫_ℝ| *
    (f (collide (q.1 : E) q.2).1 * f (collide (q.1 : E) q.2).2 - f q.2.1 * f q.2.2)
```

`HTheorem.lean`

```lean
/-- **The collision operator.** -/
noncomputable def Q (f : E → ℝ) (v : E) : ℝ := ∫ q : E × Sph E, J f (q.2, v, q.1) ∂(volume.prod sph)
```

`HTheorem.lean`

```lean
/-- The measure `dω dv dw`. -/
noncomputable def mu : Measure (Sph E × E × E) := sph.prod (volume.prod volume)
```

`HTheorem.lean`

```lean
/-- Continuous with a Gaussian upper bound. -/
def GaussBdd (f : E → ℝ) : Prop := Continuous f ∧ ∃ C b : ℝ, 0 < b ∧ ∀ v, |f v| ≤ C * Real.exp (-b * ‖v‖ ^ 2)
```

`HTheorem.lean`

```lean
/-- Continuous with at most quadratic growth. -/
def QuadBdd (φ : E → ℝ) : Prop := Continuous φ ∧ ∃ K : ℝ, ∀ v, |φ v| ≤ K * (1 + ‖v‖ ^ 2)
```

`HTheorem.lean`

```lean
/-- A continuous density between two Gaussians. -/
def IsState (f : E → ℝ) : Prop := GaussBdd f ∧ ∃ c g : ℝ, 0 < c ∧ ∀ v, c * Real.exp (-g * ‖v‖ ^ 2) ≤ f v
```

`HTheorem.lean`

```lean
/-- `ρ exp(-β |v - u|²)`. -/
noncomputable def maxwellian (ρ β : ℝ) (u v : E) : ℝ := ρ * Real.exp (-β * ‖v - u‖ ^ 2)
```
