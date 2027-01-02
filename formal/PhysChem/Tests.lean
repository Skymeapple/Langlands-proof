import PhysChem.DeficiencyZero
import PhysChem.DeficiencyFormula
import PhysChem.Existence
import PhysChem.Ising2D
import PhysChem.Relaxation
import PhysChem.NewtonLimit
import PhysChem.Ising1D
import PhysChem.Stability
import PhysChem.RayleighRitz
import PhysChem.CoherentState
import PhysChem.FermiState
import PhysChem.CoulombBound
import PhysChem.Hydrogen
import PhysChem.Gaussian
import PhysChem.Helium
import PhysChem.HydrogenIon
import PhysChem.Persistence
import PhysChem.Dissociation
import PhysChem.HydrogenState
import PhysChem.IsingHigh
import PhysChem.Virial
import PhysChem.Collision
import PhysChem.HTheorem
import PhysChem.BoltzmannLocal
import PhysChem.Scattering
import PhysChem.CloseContacts
import PhysChem.ShortStep
import PhysChem.TorusFlow
import PhysChem.BoltzmannTorus
import PhysChem.ChaoticData

/-! # Checks that the definitions mean what they say, and that hypotheses are needed -/

namespace PhysChem.Tests

open Finset Real Network

/-- `A ⇌ B`, forward rate `a`, backward rate `b`. -/
def iso (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Network (Fin 2) (Fin 2) where
  src := ![![1, 0], ![0, 1]]
  tgt := ![![0, 1], ![1, 0]]
  k := ![a, b]
  k_nonneg := by intro r; fin_cases r <;> simpa

/-- The rate equation of `A ⇌ B` is `dA/dt = -aA + bB`. -/
example (a b : ℝ) (ha hb) (x : Fin 2 → ℝ) : (iso a b ha hb).rhs x 0 = -a * x 0 + b * x 1 := by
  simp [rhs, flux, mono, iso, Fin.sum_univ_two, Fin.prod_univ_two]

/-- `2A → B` at rate `k`: `dA/dt = -2kA²`, so stoichiometry and mass action are both seen. -/
example (k : ℝ) (hk : 0 ≤ k) (x : Fin 2 → ℝ) :
    (⟨fun _ : Fin 1 => ![2, 0], fun _ => ![0, 1], fun _ => k, fun _ => hk⟩ :
      Network (Fin 2) (Fin 1)).rhs x 0 = -2 * k * x 0 ^ 2 := by
  simp [rhs, flux, mono, Fin.prod_univ_two]; ring

/-- Non-vacuity: `(b, a)` is a complex-balanced point of `A ⇌ B`. -/
theorem iso_balanced (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (iso a b ha hb).ComplexBalanced ![b, a] := by
  intro y
  have h1 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
  rw [sum_filter, sum_filter]
  simp only [Fin.sum_univ_two, flux, mono, iso, Fin.prod_univ_two]
  by_cases e1 : (![1, 0] : Fin 2 → ℕ) = y
  · subst e1; simp [h1.symm, mul_comm]
  · by_cases e2 : (![0, 1] : Fin 2 → ℕ) = y
    · subst e2; simp [h1, mul_comm]
    · simp [e1, e2]

/-- The irreversible reaction `A → B`. -/
def oneWay : Network (Fin 2) (Fin 1) where
  src _ := ![1, 0]
  tgt _ := ![0, 1]
  k _ := 1
  k_nonneg _ := zero_le_one

theorem oneWay_deficiencyZero : oneWay.DeficiencyZero := by
  intro a h y
  have h0 := h 0
  simp [oneWay] at h0
  rw [sum_filter, sum_filter]
  simp [h0]

theorem oneWay_not_weaklyReversible : ¬ oneWay.WeaklyReversible := by
  intro h
  rcases Relation.ReflTransGen.cases_head (h 0) with e | ⟨z, ⟨r, hr, _⟩, _⟩
  · exact absurd (congrFun e 0) (by simp [oneWay])
  · exact absurd (congrFun hr 0) (by simp [oneWay])

/-- The "no equilibrium" theorem applies to a concrete network. -/
example (c : Fin 2 → ℝ) (hc : ∀ s, 0 < c s) : oneWay.rhs c ≠ 0 :=
  oneWay_deficiencyZero.no_equilibrium (fun _ => zero_lt_one) oneWay_not_weaklyReversible c hc

/-- `A → B` and `2A → 2B`: four complexes, two linkage classes, one reaction vector up to scale. -/
def doubled : Network (Fin 2) (Fin 2) where
  src r := ![r.val + 1, 0]
  tgt r := ![0, r.val + 1]
  k _ := 1
  k_nonneg _ := zero_le_one

/-- Its textbook deficiency is not zero, and the definition of this repository sees that. -/
example : doubled.deficiency ≠ 0 ∧ oneWay.deficiency = 0 := by
  refine ⟨fun h => ?_, oneWay.deficiencyZero_iff.1 oneWay_deficiencyZero⟩
  have h1 := doubled.deficiencyZero_iff.2 h ![2, -1] (fun s => by
    fin_cases s <;> simp [doubled] <;> norm_num) ![1, 0]
  simp [sum_filter, doubled] at h1

/-- `A ⇌ B` is weakly reversible. -/
theorem iso_weaklyReversible (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (iso a b ha hb).WeaklyReversible := by
  intro r
  fin_cases r
  · exact .single ⟨1, rfl, rfl⟩
  · exact .single ⟨0, rfl, rfl⟩

/-- `A ⇌ B` has deficiency zero. -/
theorem iso_deficiencyZero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (iso a b ha hb).DeficiencyZero := by
  intro v h y
  have h0 := h 0
  simp [iso, Fin.sum_univ_two] at h0
  have e : v 0 = v 1 := by linarith
  rw [sum_filter, sum_filter]
  simp only [Fin.sum_univ_two, iso, e]
  exact add_comm _ _

/-- The full theorem applies to `A ⇌ B`: one equilibrium for each positive starting state. -/
example (p : Fin 2 → ℝ) (hp : ∀ s, 0 < p s) :
    ∃! x : Fin 2 → ℝ, (∀ s, 0 < x s) ∧ (iso 3 5 (by norm_num) (by norm_num)).rhs x = 0 ∧
      ∃ v : Fin 2 → ℝ, ∀ s, x s - p s = ∑ r, v r *
        (((iso 3 5 (by norm_num) (by norm_num)).tgt r s : ℝ) -
          (iso 3 5 (by norm_num) (by norm_num)).src r s) :=
  (iso_deficiencyZero _ _ _ _).existsUnique_equilibrium (iso_weaklyReversible _ _ _ _)
    (fun r => by fin_cases r <;> simp [iso]) hp

/-- `no_drift` needs the siphon hypothesis: `A → B` conserves `A + B > 0`, yet the amount of `B`
is increased and never decreased. -/
theorem noCriticalSiphon_needed :
    ∃ (m w : Fin 2 → ℝ), (∀ s, 0 < m s) ∧ oneWay.IsLaw m ∧
      (∀ r, dot w (oneWay.src r) ≤ dot w (oneWay.tgt r)) ∧ ¬ oneWay.IsLaw w := by
  refine ⟨fun _ => 1, ![0, 1], fun _ => zero_lt_one, fun r => ?_, fun r => ?_, fun h => ?_⟩
  · simp [dot, oneWay, Fin.sum_univ_two]
  · simp [dot, oneWay, Fin.sum_univ_two]
  · have := h 0; simp [dot, oneWay, Fin.sum_univ_two] at this

/-- Conservativity is needed too: in `∅ → A` there is no siphon at all, yet `A` only grows. -/
theorem conservative_needed :
    ∃ N : Network (Fin 1) (Fin 1), N.NoCriticalSiphon ∧
      ∃ w : Fin 1 → ℝ, (∀ r, dot w (N.src r) ≤ dot w (N.tgt r)) ∧ ¬ N.IsLaw w := by
  refine ⟨⟨fun _ => ![0], fun _ => ![1], fun _ => 1, fun _ => zero_le_one⟩, ?_,
    fun _ => 1, fun r => by simp [dot], fun h => by have := h 0; simp [dot] at this⟩
  rintro P ⟨s, hs⟩ hP
  obtain ⟨s', _, h⟩ := hP 0 ⟨s, hs, by simp⟩
  simp at h

/-- Two sites, no field: `Z = 2e^{2K} + 2e^{-2K}` (each of the two bonds is counted). -/
example (K : ℝ) : Ising.Z K 0 1 = 2 * exp (2 * K) + 2 * exp (-2 * K) := by
  have e1 : exp (2 * K) = exp K ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have e2 : exp (-2 * K) = exp (-K) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h : √(exp (-2 * K)) = exp (-K) := by rw [e2, sqrt_sq (exp_pos _).le]
  rw [Ising.Z_eq]
  simp only [Ising.lamPlus, Ising.lamMinus, Ising.disc, sinh_zero, cosh_zero]
  norm_num
  rw [← neg_mul, h, e1, e2]; ring

/-- A particle at rest has no kinetic energy. -/
example : kineticEnergy 1 1 0 = 0 := by simp [kineticEnergy, gamma]

/-! ## Peierls: two sites `0 - 1`, with `1` on the boundary -/

section
open Peierls

/-- With one edge and the far end fixed to `+`, `P(-) = e^{-β} / (e^{β} + e^{-β})`. -/
example (β : ℝ) : probMinus (V := Fin 2) (fun _ : Fin 1 => 0) (fun _ => 1) β {1} 0 =
    exp (-β) / (exp β + exp (-β)) := by
  have h1 : (configs ({1} : Finset (Fin 2))).filter (fun σ => σ 0 = false) = {![false, true]} := by
    decide
  have h2 : configs ({1} : Finset (Fin 2)) = {![true, true], ![false, true]} := by decide
  have h3 : (![true, true] : Fin 2 → Bool) ≠ ![false, true] := by decide
  rw [probMinus, h1, h2, sum_singleton, sum_pair h3]
  simp [weight, Peierls.spin]

/-- `{0}` is a contour set there, so the sum in the Peierls inequality is not empty. -/
example : IsContourSet (V := Fin 2) (fun _ : Fin 1 => 0) (fun _ => 1) {1} 0 {0} where
  mem := by simp
  disj := by simp
  conn := by intro x hx; rw [mem_singleton.mp hx]
  compl := by
    intro x hx
    have : x = 1 := by fin_cases x <;> simp_all
    exact ⟨1, by simp, by rw [this]⟩

end

/-! ## Contours on the box -/

section
open Peierls

/-- In the box `{0,1,2}²` the middle site alone is a contour set, with a cut of 4 edges. -/
theorem middle_isContourSet :
    IsContourSet (boxU 2) (boxV 2) (boxB 2) (1, 1) {(1, 1)} where
  mem := by simp
  disj := by decide
  conn := by intro x hx; rw [mem_singleton.mp hx]
  compl := by
    intro x hx
    have : ∀ x : Site 2, x ∉ ({(1, 1)} : Finset (Site 2)) → x ∈ boxB 2 := by decide
    exact ⟨x, this x hx, .refl⟩

theorem middle_cut : (cut (boxU 2) (boxV 2) {(1, 1)}).card = 4 := by decide

open Classical in
/-- So the sets counted in `card_contourSets_le` do exist. -/
example : ({(1, 1)} : Finset (Site 2)) ∈ univ.filter fun A : Finset (Site 2) =>
    IsContourSet (boxU 2) (boxV 2) (boxB 2) (1, 1) A ∧ (cut (boxU 2) (boxV 2) A).card = 4 :=
  mem_filter.mpr ⟨mem_univ _, middle_isContourSet, middle_cut⟩

/-- The eight sites around the middle of the box `{0,…,4}²`: connected, but with a hole. -/
def ring8 : Finset (Site 4) := {(1, 1), (2, 1), (3, 1), (1, 2), (3, 2), (1, 3), (2, 3), (3, 3)}

/-- `cut_unsplittable` needs the condition on the complement: around a ring the cut splits into an
inner and an outer contour with no common unit square. -/
theorem holeFree_needed : ∃ T ⊆ cutE ring8, T.Nonempty ∧ T ≠ cutE ring8 ∧
    ∀ t ∈ T, ∀ k, nb t k ∈ cutE ring8 → nb t k ∈ T := by
  refine ⟨{(1, 2, false), (2, 2, false), (2, 1, true), (2, 2, true)}, ?_, ?_, ?_, ?_⟩ <;> decide

end

/-- Low temperature is needed: at `β = 0` the middle spin of the box `{0,1,2}²` has mean zero. -/
theorem lowTemperature_needed : Peierls.magnetisation 2 0 (1, 1) = 0 := by
  have h1 : (Peierls.configs (Peierls.boxB 2)).card = 2 := by decide +kernel
  have h2 : ((Peierls.configs (Peierls.boxB 2)).filter fun σ => σ (1, 1) = false).card = 1 := by
    decide +kernel
  rw [Peierls.magnetisation_eq, Peierls.probMinus]
  simp [Peierls.weight, h1, h2]

/-! ## Trajectories -/

theorem iso_conservative (a b : ℝ) (ha hb) : (iso a b ha hb).Conservative :=
  ⟨fun _ => 1, fun _ => one_pos, fun r => by
    fin_cases r <;> simp [dot, iso, Fin.sum_univ_two]⟩

/-- So `A ⇌ B` started at `(1, 2)` has a positive trajectory for all time. -/
example : ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![1, 2] ∧ (iso 1 1 zero_le_one zero_le_one).IsSolution x :=
  (iso_conservative 1 1 _ _).exists_solution fun s => by fin_cases s <;> simp

/-- `2X → 3X`, i.e. `dX/dt = X²`. -/
def explosive : Network (Fin 1) (Fin 1) where
  src := fun _ _ => 2
  tgt := fun _ _ => 3
  k := fun _ => 1
  k_nonneg := fun _ => zero_le_one

/-- Conservativity is needed: `2X → 3X` started at `1` blows up at `t = 1`. -/
theorem existence_needs_conservative : ¬ ∃ x : ℝ → Fin 1 → ℝ, x 0 = (fun _ => 1) ∧ explosive.IsSolution x := by
  rintro ⟨x, h0, hx⟩
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun τ => (x τ 0)⁻¹ + τ) 0 t := by
    intro t ht
    have hp := (hx.pos t ht 0).ne'
    have h := ((hx.deriv t ht 0).inv hp).add (hasDerivAt_id t)
    have e : explosive.rhs (x t) 0 = x t 0 ^ 2 := by
      simp [rhs, flux, mono, explosive]; ring
    rw [e, neg_div, div_self (pow_ne_zero 2 hp), neg_add_cancel] at h
    exact h
  have h := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (fun τ hτ => (hd τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ hτ.1).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hp := inv_pos.mpr (hx.pos 1 zero_le_one 0)
  simp only [h0] at h
  norm_num at h
  exact (hx.pos 1 zero_le_one 0).ne' h

/-! ## Stability of `A ⇌ B` at `(1, 1)` -/

section
open Filter Topology

abbrev isoOne := iso 1 1 zero_le_one zero_le_one

theorem isoOne_rate : ∀ r, 0 < isoOne.k r := by intro r; fin_cases r <;> simp [isoOne, iso]

theorem isoOne_balanced (q : ℝ) : isoOne.ComplexBalanced fun _ => q := by
  intro y
  rw [sum_filter, sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [flux, mono, isoOne, iso, add_comm]

/-- `locally_attractive` is not vacuous: some trajectory other than the equilibrium converges. -/
theorem isoOne_converges : ∃ x : ℝ → Fin 2 → ℝ, isoOne.IsSolution x ∧ x 0 ≠ (fun _ => 1) ∧
    Tendsto x atTop (𝓝 fun _ => 1) := by
  obtain ⟨δ, hδ, h⟩ := (isoOne_balanced 1).locally_attractive isoOne_rate fun _ => one_pos
  set e := min (δ / 2) (1 / 2)
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  have he2 : e ≤ δ / 2 := min_le_left _ _
  obtain ⟨x, h0, hx⟩ := (isoOne_balanced 1).exists_solution (x₀ := ![1 - e, 1 + e])
    (fun _ => one_pos) (fun s => by fin_cases s <;> simp <;> linarith)
  refine ⟨x, hx, fun h1 => ?_, h x hx ?_ ⟨![e, 0], fun s => ?_⟩⟩
  · have := congrFun (h0.symm.trans h1) 1
    simp at this; linarith
  · rw [h0, dist_pi_lt_iff hδ]
    intro s
    fin_cases s <;> simp [Real.dist_eq, abs_of_pos he] <;> linarith
  · rw [h0]; fin_cases s <;> simp [isoOne, iso, Fin.sum_univ_two]

/-- The class is needed: arbitrarily close to `(1, 1)` other equilibria stay where they are. -/
theorem class_needed (δ : ℝ) (hδ : 0 < δ) : ∃ x : ℝ → Fin 2 → ℝ, isoOne.IsSolution x ∧
    dist (x 0) (fun _ => 1) < δ ∧ ¬ Tendsto x atTop (𝓝 fun _ => 1) := by
  refine ⟨fun _ _ => 1 + δ / 2, ⟨fun _ _ _ => by positivity, fun t _ s => ?_⟩, ?_, fun h => ?_⟩
  · rw [(isoOne_balanced (1 + δ / 2)).rhs_eq_zero]; exact hasDerivAt_const t _
  · rw [dist_pi_lt_iff hδ]; intro s
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  · have := congrFun (tendsto_nhds_unique tendsto_const_nhds h) 0
    simp at this; linarith

end

/-! ## The Coulomb Hamiltonian -/

section
open Quantum MeasureTheory
open scoped SchwartzMap Laplacian

/-- Two electrons and one nucleus: `-Z/|x₁ - R| - Z/|x₂ - R| + g/|x₁ - x₂|`. -/
theorem helium_potential (Z g : ℝ) (R : EuclideanSpace ℝ (Fin 3)) (x : Config 2) :
    coulomb (M := 1) (fun _ => Z) (fun _ => R) g x =
      -(Z / ‖pos x 0 - R‖ + Z / ‖pos x 1 - R‖) + g * (1 / ‖pos x 0 - pos x 1‖) := by
  have h : (univ : Finset (Pairs 2)) = {⟨(0, 1), by decide⟩} := by decide
  rw [coulomb, h, sum_singleton]
  simp [Fin.sum_univ_two]

/-- Every Schwartz function is in the domain, and there `-Δ` is the classical Laplacian. -/
theorem schwartz_mem_domain {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) (g : ℝ)
    (h : 𝓢(Config N, ℂ)) : ∃ hd : toL2 h ∈ (molecularHamiltonian N Z R g).domain,
      freeHamiltonian (Config N) ⟨toL2 h, hd⟩ = -toL2 (Δ h) := by
  have hd : toL2 h ∈ (freeHamiltonian (Config N)).domain := ⟨-toL2 (Δ h), by
    rw [distr_neg, distr_toL2, distr_toL2, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]⟩
  exact ⟨hd, free_schwartz h _ rfl⟩

/-- Hydrogen: the energy is at least `-Z²` (the true minimum in these units is `-Z²/4`). -/
example (Z : ℝ) (u : (molecularHamiltonian 1 (fun _ : Fin 1 => Z) (fun _ => 0) 0).domain) :
    -|Z| ^ 2 * ‖(u : L2 (Config 1))‖ ^ 2 ≤
      (inner ℂ (u : L2 (Config 1)) (molecularHamiltonian 1 (fun _ : Fin 1 => Z) (fun _ => 0) 0 u)).re := by
  simpa using molecular_bounded_below (fun _ : Fin 1 => Z) (fun _ => 0) 0 u

end

/-! ## Rayleigh–Ritz -/

section
open Quantum MeasureTheory Filter Topology
open scoped SchwartzMap

/-- The convergence theorem is not vacuous: every atom and molecule has a sequence of Schwartz
functions whose Ritz energies converge to the ground state energy. -/
theorem exists_convergent_basis {N M : ℕ} (Z : Fin M → ℝ) (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (g : ℝ) : ∃ φ : ℕ → (freeHamiltonian (Config N)).domain,
      (∀ k, ∃ f : 𝓢(Config N, ℂ), (φ k : L2 (Config N)) = toL2 f) ∧
      Tendsto (fun n => ritzEnergy (molecularHamiltonian N Z R g) (basisSpan φ n)) atTop
        (𝓝 (groundEnergy (molecularHamiltonian N Z R g))) := by
  obtain ⟨l, hl, φ, h1, h2⟩ := exists_complete_schwartz (Config N)
  exact ⟨φ, h1, molecular_ritz_tendsto Z R g hl φ h2⟩

/-- The upper bound needs a nonzero trial function: on the zero space the infimum is `0` by
convention, which is no bound for a negative energy. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) :
    ritzEnergy T ⊥ = 0 := by
  have : IsEmpty {u : (⊥ : Submodule ℂ T.domain) // u ≠ 0} :=
    ⟨fun u => u.2 (Subsingleton.elim _ _)⟩
  exact Real.iInf_of_isEmpty _

/-- One trial function gives its own energy expectation. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H}
    (hT : BoundedBelow T) {u : T.domain} (hu : u ≠ 0) :
    ritzEnergy T (Submodule.span ℂ {u}) ≤ energy T u :=
  ritzEnergy_le_energy hT (Submodule.mem_span_singleton_self u) hu

end

/-! ## Quantum and classical evolution -/

section
open Quantum MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A periodic potential `cos ⟨k, x⟩` is smooth and bounded, so the theorem covers a case in which
classical motion is not free. -/
theorem cos_smoothBounded (k : E) : SmoothBounded fun x : E => Real.cos (innerSL ℝ k x) := by
  refine ⟨Real.contDiff_cos.comp (innerSL ℝ k).contDiff, fun n => ⟨‖innerSL ℝ k‖ ^ n, fun x => ?_⟩⟩
  have h := (innerSL ℝ k).iteratedFDeriv_comp_right (f := Real.cos) (Real.contDiff_cos (n := n)) x
    (i := n) le_rfl
  change ‖iteratedFDeriv ℝ n (Real.cos ∘ innerSL ℝ k) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_iteratedDeriv_cos_le_one n _)

/-- All hypotheses can be met at once, with a potential that is not constant. -/
example {ħ : ℝ} (hħ : 0 < ħ) (k q p : E) : ∃ (L : ℝ) (x y : ℝ → E) (ψ : ℝ → L2 E),
    IsTrajectory (fun x => Real.cos (innerSL ℝ k x)) x y ∧ IsSolution ħ (cos_smoothBounded k) ψ ∧
      ∀ t, ‖ψ t‖ = 1 ∧ phaseSpread ħ (ψ t) (x t) (y t) ≤
        ENNReal.ofReal (ħ * Module.finrank ℝ E * Real.exp ((1 + L) * |t|)) := by
  obtain ⟨L, hL0, hL⟩ := (cos_smoothBounded k).exists_lipschitz
  obtain ⟨x, y, ψ, -, -, h1, -, h2, h3⟩ :=
    coherent_follows_classical hħ hL0 (cos_smoothBounded k) hL q p
  exact ⟨L, x, y, ψ, h1, h2, h3⟩

/-- The spread is not trivially small: around its own centre a coherent state has spread `ħ d`,
which is positive. -/
example {ħ : ℝ} (hħ : 0 < ħ) (q p : EuclideanSpace ℝ (Fin 3)) :
    phaseSpread ħ (coherent hħ q p) q p = ENNReal.ofReal (ħ * 3) := by
  rw [coherent_spread]; simp

end

/-! ## Density functional theory -/

section
open Quantum MeasureTheory

/-- The theorem for two electrons (two spin states) and two protons at distance `1`. -/
example : (⨅ ψ : {ψ : (Fin 2 → Fin 2) →
      (molecularHamiltonian 2 (fun _ : Fin 2 => 1) ![0, EuclideanSpace.single 0 1] 1).domain //
        IsFermi fun s => (ψ s : L2 (Config 2))}, ∑ s, (inner ℂ (ψ.1 s : L2 (Config 2))
          (molecularHamiltonian 2 (fun _ : Fin 2 => 1) ![0, EuclideanSpace.single 0 1] 1 (ψ.1 s))).re) =
    ⨅ ρ : {ρ : Measure R3 // levyLieb 2 2 1 ρ ≠ ⊤}, ((levyLieb 2 2 1 ρ.1).toReal +
      ∫ y, nuclear (fun _ : Fin 2 => 1) ![0, EuclideanSpace.single 0 1] y ∂ρ.1) :=
  levy_lieb_molecule _ _ zero_le_one

/-- The infimum over densities is not over the empty set. -/
example : Nonempty {ρ : Measure R3 // levyLieb 2 2 1 ρ ≠ ⊤} :=
  let ⟨ρ, _, h⟩ := exists_levyLieb_finite 2 two_pos zero_le_one; ⟨⟨ρ, h⟩⟩

/-- A measure of the wrong mass is not the density of any state: the functional is `∞`. -/
example {N q : ℕ} {g : ℝ} {ρ : Measure R3} (h : ρ Set.univ ≠ N) : levyLieb N q g ρ = ⊤ := by
  by_contra hne
  obtain ⟨ψ, h1, h2, -⟩ := levyLieb_attained hne
  exact h (h2 ▸ dens_univ h1)

/-- "Up to a constant" in Hohenberg-Kohn cannot be removed: adding a constant to the potential keeps
every ground state. -/
example {N q : ℕ} {g c : ℝ} {v : R3 → ℝ} (hv : IsPotential N v) {ψ : Wave N q} (h : IsGround g v ψ) :
    IsGround g (fun y => v y + c) ψ := by
  have hw : IsPotential N fun y => v y + c :=
    hv.add (isPotential_of_bounded measurable_const fun _ => le_rfl)
  have e : ∀ φ : Wave N q, IsFermi φ → internal g φ ≠ ⊤ →
      totalEnergy g (fun y => v y + c) φ = totalEnergy g v φ + N * c := fun φ hφ hi => by
    have : IsFiniteMeasure (dens φ) := ⟨by rw [dens_univ hφ]; exact ENNReal.natCast_lt_top N⟩
    rw [totalEnergy, totalEnergy, integral_add (hv.integrable hφ hi) (integrable_const c),
      integral_const, measureReal_def, dens_univ hφ]
    simp [add_assoc]
  refine ⟨h.fermi, h.finite, le_antisymm ?_ (fermiEnergy_le hw h.fermi h.finite)⟩
  have : Nonempty {ψ : Wave N q // IsFermi ψ ∧ internal g ψ ≠ ⊤} := ⟨⟨ψ, h.fermi, h.finite⟩⟩
  refine le_ciInf fun φ => ?_
  rw [e _ h.fermi h.finite, e _ φ.2.1 φ.2.2, h.energy]
  exact add_le_add (fermiEnergy_le hv φ.2.1 φ.2.2) le_rfl

end

/-! ### Energy lower bounds (M6a) -/

section
open PhysChem.Quantum

/-- Helium, as an operator: at least `-2` (that is `-4` Hartree; the measured value is about `-2.90`). -/
example (u : (molecularHamiltonian 2 (fun _ : Fin 1 => 2) 0 1).domain) :
    -2 * ‖(u : L2 (Config 2))‖ ^ 2 ≤
      (inner ℂ (u : L2 (Config 2)) (molecularHamiltonian 2 (fun _ : Fin 1 => 2) 0 1 u)).re := by
  have h := molecular_ge (fun _ => zero_le_two) 0 zero_le_one u
  norm_num at h ⊢; exact h

/-- Two electrons and two protons, at any distance. -/
example (R : Fin 2 → R3) : -2 ≤ fermiEnergy 2 2 1 (nuclear (fun _ : Fin 2 => 1) R) := by
  have h := fermiEnergy_ge (N := 2) (q := 2) (fun _ : Fin 2 => zero_le_one) R zero_le_one
  norm_num at h ⊢; exact h

end

/-! ### Hydrogen (M6b) -/

section
open PhysChem.Quantum

/-- Hydrogen: `-1/4` here is `-1/2` Hartree. -/
example : groundEnergy (molecularHamiltonian 1 (fun _ : Fin 1 => 1) 0 0) = -1 / 4 := by
  refine (hydrogen_ground one_pos 0).trans ?_; norm_num

/-- `Z > 0` is needed: a negative nucleus binds nothing, although `-Z²/4 < 0`. -/
example : groundEnergy (molecularHamiltonian 1 (fun _ : Fin 1 => -1) (fun _ => 0) 0) ≠ -((-1) ^ 2 / 4) := by
  have h : 0 ≤ groundEnergy (molecularHamiltonian 1 (fun _ : Fin 1 => -1) (fun _ => 0) 0) := by
    refine le_groundEnergy fun u => ?_
    rw [operator_energy, zero_mul]
    refine add_nonneg ENNReal.toReal_nonneg (vint_nonneg (fun x => ?_) _)
    rw [fullPot_eq]
    simp [repulsion, attraction, neg_div]
  norm_num; linarith

end

/-! ### Helium (M6c) -/

section
open PhysChem.Quantum

/-- The Gaussian bound for hydrogen is weaker than the exact energy, as it must be. -/
example : (-(1 / 4) : ℝ) ≤ -(2 / (3 * Real.pi)) := by
  have h := atom_upper (N := 1) one_pos (Z := 1) (g := 0) (by norm_num)
  have h0 := hydrogen_ground one_pos 0
  rw [h0] at h
  norm_num at h ⊢; exact h

/-- Without electron repulsion the lower bound `-2` for helium is the exact value. -/
example : groundEnergy (molecularHamiltonian 2 (fun _ : Fin 1 => 2) (fun _ => 0) 0) = -2 := by
  rw [hydrogenic_ground 2 two_pos]; norm_num

/-- The mean inverse distance of two electrons in the same Gaussian is smaller than to the nucleus. -/
example {α : ℝ} (hα : 0 < α) : mi α / √2 < mi α :=
  div_lt_self (mi_pos hα) (Real.lt_sqrt_of_sq_lt (by norm_num))

end

/-! ### A better lower bound for helium (M6d) -/

section
open PhysChem.Quantum

/-- The repulsion hypothesis of `atom_form_ge` cannot be dropped: for hydrogen the conclusion would give
`E ≥ -0.16`, but `E = -1/4`. -/
example : ¬ ∀ f : L2 (Config 1), kin f ≠ ⊤ → -((1 : ℕ) * (1 : ℝ) ^ 2 / 4 - 1 * (1 / 10) + (1 / 10) ^ 2) * ‖f‖ ^ 2 ≤
    (kin f).toReal + vint (fullPot 0 (nuclear (fun _ : Fin 1 => (1 : ℝ)) fun _ => 0)) f := by
  intro h
  have h1 := groundEnergy_ge_of_form h
  rw [hydrogen_ground one_pos 0] at h1
  norm_num at h1

/-- Lithium ion Li⁺. -/
example : -(4.5 - 3 / (5 * √2) + 1 / 50) ≤ fermiEnergy 2 2 1 (nuclear (fun _ : Fin 1 => 3) fun _ => 0) := by
  have h := two_electron_lower (q := 2) (Z := 3) (by norm_num)
  norm_num at h ⊢; exact h

end

/-! ### H₂⁺ (M6) -/

section
open PhysChem.Quantum

/-- There are protons at distance `4`, so the theorem is not empty. -/
example : ‖(0 : R3) - EuclideanSpace.single 0 4‖ = 4 := by simp

example : h2plus 0 (EuclideanSpace.single 0 4) + 1 / 4 < -1 / 4 := by
  have h := h2plus_interval (A := 0) (B := EuclideanSpace.single 0 4) (by simp)
  have := h.2; norm_num at this ⊢; linarith

end

/-! ### Global attraction without critical siphons (L1a) -/

section
open Filter Topology

theorem iso_noCriticalSiphon (a b : ℝ) (ha hb) : (iso a b ha hb).NoCriticalSiphon := by
  rintro P ⟨s, hs⟩ hP
  have h0 := hP 0
  have h1 := hP 1
  simp [iso, Fin.exists_fin_two] at h0 h1
  refine ⟨fun _ => 1, fun r => ?_, fun _ => zero_le_one, ⟨0, one_pos⟩, fun s' hs' => absurd ?_ hs'⟩
  · fin_cases r <;> simp [dot, iso, Fin.sum_univ_two]
  · fin_cases s <;> fin_cases s' <;> simp_all

/-- Every trajectory of `A ⇌ B` with rates `3`, `5` converges to a positive equilibrium. -/
example (x : ℝ → Fin 2 → ℝ) (hx : (iso 3 5 (by norm_num) (by norm_num)).IsSolution x) :
    ∃ c : Fin 2 → ℝ, (∀ s, 0 < c s) ∧ (iso 3 5 (by norm_num) (by norm_num)).rhs c = 0 ∧ Tendsto x atTop (𝓝 c) :=
  (iso_deficiencyZero _ _ _ _).globally_attractive (iso_weaklyReversible _ _ _ _)
    (fun r => by fin_cases r <;> simp [iso]) (iso_noCriticalSiphon _ _ _ _) hx

/-- The siphon hypothesis of `exists_lower_bound` is needed: in `A → B` the trajectory
`(e^(-t), 2 - e^(-t))` is positive and bounded, but `A` tends to zero. -/
example : ∃ x : ℝ → Fin 2 → ℝ, oneWay.IsSolution x ∧ (∀ t, 0 ≤ t → ∀ s, x t s ≤ 2) ∧
    ¬ ∃ m > 0, ∀ t, 0 ≤ t → ∀ s, m ≤ x t s := by
  have hle : ∀ t : ℝ, 0 ≤ t → exp (-t) ≤ 1 := fun t ht => exp_le_one_iff.mpr (by linarith)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := fun t => by
    simpa using (hasDerivAt_neg t).exp
  refine ⟨fun t => ![exp (-t), 2 - exp (-t)], ⟨fun t ht s => ?_, fun t ht s => ?_⟩, fun t ht s => ?_, ?_⟩
  · fin_cases s
    · exact exp_pos _
    · have := hle t ht; simp; linarith
  · fin_cases s
    · simpa [rhs, flux, mono, oneWay, Fin.prod_univ_two] using hd t
    · simpa [rhs, flux, mono, oneWay, Fin.prod_univ_two] using (hd t).const_sub 2
  · fin_cases s
    · have := hle t ht; simp; linarith
    · have := exp_pos (-t); simp; linarith
  · rintro ⟨m, hm, h⟩
    have h1 : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually_lt_const hm).and (eventually_ge_atTop 0)).exists
    have := h t ht0 0
    simp at this; linarith

end

/-! ### Dissociation of H₂⁺ (M6e) -/

section
open PhysChem.Quantum

example : -(1 / 2) ≤ h2plus 0 (EuclideanSpace.single 0 16) := by
  have h : ‖(0 : R3) - EuclideanSpace.single 0 16‖ = 16 := by simp
  have h1 := h2plus_ge_atom (A := 0) (B := EuclideanSpace.single 0 16) (by rw [h]; norm_num)
  rw [h] at h1; norm_num at h1 ⊢; linarith

/-- The hypothesis `A ≠ B` is needed: two protons at the same place bind like helium's nucleus, with energy
`-1`, while the formula would give `-1/4` because Lean reads `4/0` as `0`. -/
example (A : R3) : h2plus A A = -1 ∧ -(1 / 4) - 4 / ‖A - A‖ = -(1 / 4 : ℝ) := by
  have e : ∀ x : Config 1, fullPot 0 (nuclear (fun _ : Fin 2 => 1) ![A, A]) x =
      fullPot 0 (nuclear (fun _ : Fin 1 => 2) fun _ => A) x := fun x => by
    simp only [fullPot_eq, attraction, repulsion, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_one]
    ring
  have h := hydrogen_ground two_pos A
  refine ⟨(le_antisymm (groundEnergy_mono fun x => (e x).le) (groundEnergy_mono fun x => (e x).ge)).trans
    (h.trans (by norm_num)), by simp⟩

end

/-! ### The hydrogen ground state (M6f) -/

section
open PhysChem.Quantum MeasureTheory

/-- The Hohenberg-Kohn theorem applies to a real atom: a potential with the same ground-state density as hydrogen
is the Coulomb potential up to a constant. -/
example {w : R3 → ℝ} (hw : IsPotential 1 w) : ∃ ψ : Wave 1 2, IsGround 0 (nuclear (fun _ : Fin 1 => 1) fun _ => 0) ψ ∧
    ∀ φ : Wave 1 2, IsGround 0 w φ → dens ψ = dens φ →
      ∃ d : ℝ, ∀ᵐ y, nuclear (fun _ : Fin 1 => 1) (fun _ => 0) y - w y = d := by
  obtain ⟨ψ, h, h0⟩ := hydrogen_isGround (q := 2) (fun _ => 0) one_pos 0
  exact ⟨ψ, h, fun φ hφ hd => hohenberg_kohn le_rfl one_pos (nuclear_isPotential _ _) hw h hφ hd h0⟩

/-- The state is not a trivial one: at the nucleus it is `1`, and it decays with the right rate. -/
example : atomF (N := 1) (1 / 2) 0 0 = 1 := by
  have h : pos (0 : Config 1) 0 = 0 := rfl
  simp [atomF, h]

end

/-! ### The Ising model at high temperature (M1c) -/

section
open Peierls Filter Topology

/-- `β` small is needed for the magnetisation to vanish: at `β = log 512 / 2` it does not. -/
example : ¬ Tendsto (fun n => Peierls.magnetisation (2 * n) (Real.log 512 / 2) (Peierls.centre n)) atTop (𝓝 0) := by
  intro h
  have := ge_of_tendsto h (Eventually.of_forall fun n => Peierls.ising_phase_transition.1 _ le_rfl n)
  norm_num at this

/-- The centre of the box `{0,…,10}²` is at distance `5` from the outer sites. -/
example : Peierls.depth (Peierls.centre 5) = 5 := by decide

/-- The spin of a boundary site is fixed, so depth `0` cannot be improved. -/
example : Peierls.depth (n := 10) (0, 3) = 0 := by decide

end

/-! ### The virial theorem (M5e) -/

section
open PhysChem.Quantum

/-- Hydrogen: a ground state exists, and its kinetic energy is `1/4`, its potential energy `-1/2`. -/
example : ∃ ψ : Wave 1 2, IsGround 0 (nuclear (fun _ : Fin 1 => 1) fun _ => 0) ψ ∧
    ∑ s, (kin (ψ s)).toReal = 1 / 4 ∧
    ∑ s, vint (fullPot 0 (nuclear (fun _ : Fin 1 => 1) fun _ => 0)) (ψ s) = -(1 / 2) := by
  obtain ⟨⟨ψ, h, -⟩, e⟩ := hydrogen_isGround_energy (q := 2) (fun _ => 0) one_pos 0
  obtain ⟨h1, h2⟩ := atom_virial_fermi le_rfl h
  rw [e] at h1 h2
  exact ⟨ψ, h, by rw [h1]; norm_num, by rw [h2]; norm_num⟩

/-- Minimality is needed: `T = 1`, `V = 0` is no minimum under scaling, and `2T + V` is not zero. -/
example : ¬ ∀ l : ℝ, 0 < l → (1 : ℝ) + 0 ≤ l ^ 2 * 1 + l * 0 := by
  intro h; have := h (1 / 2) (by norm_num); norm_num at this

end

/-! ### Collisions of hard spheres (L5a) -/

section
open PhysChem.Kinetic

/-- A head-on collision exchanges the velocities. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ω : E} (h : ‖ω‖ = 1) :
    collide ω (ω, -ω) = (-ω, ω) := by
  have e : inner ℝ (ω - -ω) ω = 2 := by
    rw [sub_neg_eq_add, inner_add_left, real_inner_self_eq_norm_sq, h]; norm_num
  simp only [collide, e, two_smul]
  ext1 <;> simp

/-- In the plane `|v|⁴` is not conserved, so the classification is not about all functions. -/
example : ¬ IsInvariant fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 4 := by
  intro h
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hxy : inner ℝ x y = 0 := by simp [x, y, PiLp.inner_apply]
  have h1 := h.orth hxy
  have h2 : ‖x + y‖ ^ 2 = 2 := by rw [norm_add_sq_real, hx, hy, hxy]; norm_num
  have h3 : ‖x + y‖ ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  simp only [h3, hx, hy] at h1
  norm_num at h1

/-- On the line every function is conserved: dimension two is needed. -/
example : IsInvariant fun v : ℝ => v ^ 4 := invariant_dim_one _

end

/-! ### The H-theorem (L5b) -/

section
open PhysChem.Kinetic MeasureTheory

/-- A gas with two temperatures is not in equilibrium: its entropy production is strictly positive. -/
example : ∫ v : EuclideanSpace ℝ (Fin 3), Q (fun v => maxwellian 1 1 0 v + maxwellian 1 2 0 v) v *
    Real.log (maxwellian 1 1 0 v + maxwellian 1 2 0 v) < 0 := by
  have hs : IsState fun v : EuclideanSpace ℝ (Fin 3) => maxwellian 1 1 0 v + maxwellian 1 2 0 v :=
    (maxwellian_isState one_pos one_pos 0).add (maxwellian_isState one_pos two_pos 0)
  refine lt_of_le_of_ne (h_theorem hs) fun h => ?_
  obtain ⟨ρ, β, u, hρ, -, hf⟩ := ((h_equality (by simp) hs).out 1 3).mp h
  have key : ∀ s : ℝ, 0 ≤ s → Real.exp (-s) + Real.exp (-s) ^ 2 = 2 * Real.exp (-β * s) := fun s hs0 => by
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (√s)
    have hx : ‖x‖ ^ 2 = s := by simp [x, Real.sq_sqrt hs0]
    have h0 := congrFun hf 0
    have h1 := congrFun hf x
    have h2 := congrFun hf (-x)
    simp only [maxwellian, sub_zero, norm_neg, norm_zero, zero_sub, hx, one_mul] at h0 h1 h2
    have e2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [e2] at h1 h2
    have e0 : ρ * Real.exp (-β * ‖u‖ ^ 2) = 2 := by rw [← h0]; norm_num
    have e3 : (ρ * Real.exp (-β * ‖x - u‖ ^ 2)) * (ρ * Real.exp (-β * ‖-x - u‖ ^ 2)) =
        (ρ * Real.exp (-β * ‖u‖ ^ 2) * Real.exp (-β * s)) ^ 2 := by
      have : ‖-x - u‖ ^ 2 = 2 * (s + ‖u‖ ^ 2) - ‖x - u‖ ^ 2 := by
        rw [← neg_add', norm_neg, norm_add_sq_real, norm_sub_sq_real, hx]; ring
      rw [this, mul_pow, mul_pow, sq (Real.exp _), sq (Real.exp _), ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add,
        ← Real.exp_add, ← sq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [← h1, ← h2, e0, ← sq, neg_one_mul] at e3
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp e3
  have k1 := key 1 zero_le_one
  have k2 := key 2 zero_le_two
  have a1 : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have a2 : Real.exp (-β * 2) = Real.exp (-β * 1) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [a1, a2] at k2
  have hlt : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hpos := Real.exp_pos (-1)
  have h5 : (Real.exp (-1) * (1 - Real.exp (-1))) ^ 2 = 0 := by
    linear_combination 2 * k2 - (Real.exp (-1) + Real.exp (-1) ^ 2 + 2 * Real.exp (-β * 1)) * k1
  have h6 := mul_pos hpos (sub_pos.mpr hlt)
  exact h6.ne' (pow_eq_zero_iff two_ne_zero |>.mp h5)

/-- On the line collisions do nothing, so every state has `Q(f) = 0`: dimension two is needed. -/
example {f : ℝ → ℝ} (hf : IsState f) (v : ℝ) : Q f v = 0 := by
  have h : ∀ q : Sph ℝ × ℝ × ℝ, J f q = 0 := fun q => by
    have h1 := invariant_dim_one (fun v => Real.log (f v)) q.1 (sph_norm q.1) q.2
    rw [← Real.log_mul (hf.pos _).ne' (hf.pos _).ne', ← Real.log_mul (hf.pos _).ne' (hf.pos _).ne'] at h1
    have h2 : f (collide (q.1 : ℝ) q.2).1 * f (collide (q.1 : ℝ) q.2).2 = f q.2.1 * f q.2.2 :=
      Real.log_injOn_pos (mul_pos (hf.pos _) (hf.pos _)) (mul_pos (hf.pos _) (hf.pos _)) h1
    rw [J, h2, sub_self, mul_zero]
  simp [Q, h]

end

/-! ### Local solutions of the Boltzmann equation (L5c) -/

section
open PhysChem.Kinetic

/-- A Maxwellian is a solution for all times, and the only one with these data. -/
example {T : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsMild T (fun _ => maxwellian 1 1 0) f) : ∀ t ∈ Set.Icc 0 T, ∀ x v, f t x v = maxwellian 1 1 0 v := by
  refine mild_unique hf (g := fun _ _ => maxwellian 1 1 0) ⟨?_, ⟨1, 1, one_pos, fun t _ x v => ?_⟩, fun t _ x v => ?_⟩
  · unfold maxwellian; fun_prop
  · rw [maxwellian, sub_zero, abs_of_pos (by positivity)]
  · simp [Q_maxwellian]

/-- A gas concentrated near the origin has a nonnegative solution for a positive time. -/
example : ∃ T : ℝ, 0 < T ∧ ∃ f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ,
    IsMild T (fun x v => Real.exp (-‖x‖ ^ 2) * Real.exp (-1 * ‖v‖ ^ 2)) f ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x v, 0 ≤ f t x v := by
  obtain ⟨T, hT, h⟩ := exists_mild (E := EuclideanSpace ℝ (Fin 3)) 1 one_pos
  obtain ⟨f, hf, -⟩ := h (fun x v => Real.exp (-‖x‖ ^ 2) * Real.exp (-1 * ‖v‖ ^ 2)) (by fun_prop) fun x v => by
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by simp)) (Real.exp_pos _).le
  exact ⟨T, hT, f, hf, mild_nonneg hf fun x v => by positivity⟩

end

/-! ### One collision in phase space (L5d1) -/

section
open PhysChem.Kinetic MeasureTheory

/-- Spheres 0 and 1 among five in space: their collision preserves the volume of the 30-dimensional phase space. -/
example : MeasurePreserving (scatter (pairL (EuclideanSpace ℝ (Fin 3)) (0 : Fin 5) 1) 1)
    (volume.restrict (Hits (pairL (EuclideanSpace ℝ (Fin 3)) (0 : Fin 5) 1) 1))
    (volume.restrict (Hits (pairL (EuclideanSpace ℝ (Fin 3)) (0 : Fin 5) 1) 1)) :=
  scatter_measurePreserving (pairL_pairL_adjoint (by decide)) one_pos

/-- Rods of length 1 on a line, at 0 and 2; the left one moves right with speed 1. -/
def rods : Conf ℝ 2 × Conf ℝ 2 := (WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![1, 0])

theorem rods_data : pairL ℝ 0 1 rods.1 = -2 ∧ pairL ℝ 0 1 rods.2 = 1 := by
  constructor <;> simp [pairL_apply, rods]

/-- They meet at time 1. -/
example : rods ∈ Hits (pairL ℝ 0 1) 1 ∧ hitTime (pairL ℝ 0 1) 1 rods = 1 := by
  have h : disc 1 (-2 : ℝ) 1 = 1 := by simp [disc]
  constructor
  · have h1 : 0 < disc 1 (pairL ℝ 0 1 rods.1) (pairL ℝ 0 1 rods.2) := by
      rw [rods_data.1, rods_data.2, h]; exact one_pos
    exact h1
  · rw [hitTime, rods_data.1, rods_data.2, h]; simp; norm_num

/-- Without relative velocity there is no collision. -/
example : ((rods.1, 0) : Conf ℝ 2 × Conf ℝ 2) ∉ Hits (pairL ℝ 0 1) 1 := by simp [Hits, disc]

end

/-! ### Nearly simultaneous contacts (L5d2) -/

section
open PhysChem.Kinetic MeasureTheory

/-- Three spheres in space: contacts 0-1 and 1-2 share a sphere and are still independent. -/
example : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
    volume {x : Conf (EuclideanSpace ℝ (Fin 3)) 3 | ‖x‖ ≤ 10 ∧ ‖x 0 - x 1‖ ∈ Set.Icc 1 (1 + δ) ∧
      ‖x 1 - x 2‖ ∈ Set.Icc 1 (1 + δ)} ≤ ENNReal.ofReal (C * δ ^ 2) :=
  close_pairs (by decide) (by decide) (by decide) zero_le_one 10

/-- The pairs must differ: a pair is not independent of itself in reversed order. -/
example : ¬ Function.Surjective ((pairL ℝ (0 : Fin 2) 1).prod (pairL ℝ 1 0)) := fun h => by
  obtain ⟨x, hx⟩ := h (1, 1)
  have h1 : x 0 - x 1 = 1 := congrArg Prod.fst hx
  have h2 : x 1 - x 0 = 1 := congrArg Prod.snd hx
  linarith

end

/-! ### The motion on a short time step (L5d3) -/

section
open PhysChem.Kinetic

/-- The rods of L5d1 collide at time 1, so on `[0, 3/2]` the motion has a collision; it exists and is unique. -/
example : (∃ a, rods ∈ HitsIn (pairs ℝ 2) 1 (3 / 2) a) ∧
    ∃ ζ, IsMotion (pairs ℝ 2) 1 (3 / 2) ζ ∧ ζ 0 = rods ∧
      ∀ ξ, IsMotion (pairs ℝ 2) 1 (3 / 2) ξ → ξ 0 = rods → ∀ t ∈ Set.Icc (0 : ℝ) (3 / 2), ξ t = ζ t := by
  let p : Pair 2 := ⟨(0, 1), by decide⟩
  have hp : ∀ a : Pair 2, a = p := by decide
  have h : disc 1 (-2 : ℝ) 1 = 1 := by simp [disc]
  have h1 : rods ∈ Hits (pairL ℝ 0 1) 1 := by
    have h1 : 0 < disc 1 (pairL ℝ 0 1 rods.1) (pairL ℝ 0 1 rods.2) := by
      rw [rods_data.1, rods_data.2, h]; exact one_pos
    exact h1
  have h2 : hitTime (pairL ℝ 0 1) 1 rods = 1 := by rw [hitTime, rods_data.1, rods_data.2, h]; simp; norm_num
  have h3 : rods ∈ HitsIn (pairs ℝ 2) 1 (3 / 2) p := by
    refine ⟨h1, ?_⟩
    change hitTime (pairL ℝ 0 1) 1 rods ∈ _
    rw [h2]; norm_num
  have h4 : rods ∈ Good (pairs ℝ 2) 1 1 (3 / 2) := by
    refine ⟨?_, fun a => ?_, fun a b hab => absurd ((hp a).trans (hp b).symm) hab⟩
    · rw [EuclideanSpace.norm_eq]; simp [rods]
    · rw [hp a]; change 1 < ‖pairL ℝ 0 1 rods.1‖; rw [rods_data.1]; norm_num
  have h5 := path_motion pairs_adjoint one_pos h4 h3
  have h6 : path (pairs ℝ 2) 1 p rods 0 = rods := by rw [path, ite_eq_left h3.2.1, free_zero]
  exact ⟨⟨p, h3⟩, _, h5, h6, fun ξ hξ h0 => motion_unique hξ h5 (h0.trans h6.symm)⟩

/-- Overlapping spheres have no motion. -/
example {ζ : ℝ → Conf ℝ 2 × Conf ℝ 2} (h0 : ζ 0 = 0) : ¬ IsMotion (pairs ℝ 2) 1 1 ζ := fun h => by
  have := h.outside 0 (by simp) ⟨(0, 1), by decide⟩
  rw [h0] at this; simp at this; linarith

end

/-! ### Hard spheres on a torus (L5d4, L5d), periodic Boltzmann solutions (L5c1) -/

section
open PhysChem.Kinetic PhysChem.Kinetic.Torus MeasureTheory

/-- Three spheres on the three-dimensional torus. -/
example : ∀ᵐ ω ∂(volume.restrict (TOutside 3 3 (1 / 4))), ∃ γ : ℝ → TState 3 3, γ 0 = ω ∧ TorusMotion (1 / 4) γ := by
  filter_upwards [torus_exists (N := 3) (d := 3) (ε := 1 / 4) (by norm_num) (by norm_num)] with ω h
  exact ⟨_, h.1, h.2.1⟩

/-- The theorem is not about a null set: two spheres on the circle avoid each other on a set of positive volume. -/
example : 0 < volume (TOutside 2 1 (1 / 4)) := by
  let U : Set (Conf (R 1) 2 × Conf (R 1) 2) :=
    {z | 0 < z.1 0 0 ∧ z.1 0 0 < 1 / 8 ∧ 1 / 2 < z.1 1 0 ∧ z.1 1 0 < 5 / 8}
  have hU : IsOpen U := by
    have c0 : Continuous fun z : Conf (R 1) 2 × Conf (R 1) 2 => z.1 0 0 := by fun_prop
    have c1 : Continuous fun z : Conf (R 1) 2 × Conf (R 1) 2 => z.1 1 0 := by fun_prop
    have h := (isOpen_lt (continuous_const (y := (0 : ℝ))) c0).inter ((isOpen_lt c0 (continuous_const (y := (1 / 8 : ℝ)))).inter
      ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) c1).inter (isOpen_lt c1 (continuous_const (y := (5 / 8 : ℝ))))))
    exact h
  have hne : U.Nonempty := ⟨(WithLp.toLp 2 ![WithLp.toLp 2 ![1 / 16], WithLp.toLp 2 ![9 / 16]], 0), by
    simp only [U, Set.mem_ofPred_eq]; norm_num⟩
  rw [tOutside_eq, lift_measurePreserving.measure_preimage outside_measurable.nullMeasurableSet,
    Measure.restrict_apply outside_measurable]
  refine (hU.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro z ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, trivial⟩
  · rintro ⟨⟨⟨i, j⟩, hij⟩, k⟩
    have hi : i = 0 ∧ j = 1 := by revert hij; revert i j; decide
    obtain ⟨rfl, rfl⟩ := hi
    rw [gapT_apply]
    refine le_trans ?_ (PiLp.norm_apply_le _ 0)
    change (1 : ℝ) / 4 ≤ |z.1 0 0 - z.1 1 0 - (k 0 : ℝ)|
    rcases le_or_gt (k 0) (-1) with h | h
    · have : (k 0 : ℝ) ≤ -1 := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (0 : ℝ) ≤ k 0 := by exact_mod_cast (by omega : 0 ≤ k 0)
      exact le_trans (by linarith) (neg_le_abs _)
  · intro i _ k _
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    fin_cases i
    · exact ⟨h1, by change z.1 0 0 ≤ 1; linarith⟩
    · exact ⟨by change 0 < z.1 1 0; linarith, by change z.1 1 0 ≤ 1; linarith⟩

/-- Spheres at 1/4 and 17/20 on the circle, the first moving to the left. -/
noncomputable def around : Conf (R 1) 2 × Conf (R 1) 2 :=
  (WithLp.toLp 2 ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![17 / 20]], WithLp.toLp 2 ![WithLp.toLp 2 ![-1], 0])

/-- They collide through the boundary: seen from the period `-1` their distance is 2/5, and for diameter 1/4 contact is
at time 3/20. -/
example : let a : Index 2 1 := (⟨(0, 1), by decide⟩, fun _ => -1)
    around ∈ Torus.Hits (LT 2 1 a) (κT 2 1 a) (1 / 4) ∧ Torus.hitTime (LT 2 1 a) (κT 2 1 a) (1 / 4) around = 3 / 20 := by
  intro a
  have h1 : LT 2 1 a (sh (LT 2 1 a) (κT 2 1 a) around).1 = WithLp.toLp 2 ![2 / 5] := by
    refine (L_sh (LT_adjoint a) _).trans ?_
    rw [gapT_apply]; ext i; fin_cases i; simp [a, around, vec]; norm_num
  have h2 : LT 2 1 a (sh (LT 2 1 a) (κT 2 1 a) around).2 = WithLp.toLp 2 ![-1] := by
    change around.2 0 - around.2 1 = _
    ext i; fin_cases i; simp [around]
  have h3 : disc (1 / 4) (WithLp.toLp 2 ![2 / 5] : R 1) (WithLp.toLp 2 ![-1]) = (1 / 4) ^ 2 := by
    simp [disc, EuclideanSpace.norm_eq, PiLp.inner_apply]; norm_num
  constructor
  · change 0 < disc (1 / 4) (LT 2 1 a (sh (LT 2 1 a) (κT 2 1 a) around).1) (LT 2 1 a (sh (LT 2 1 a) (κT 2 1 a) around).2)
    rw [h1, h2, h3]; norm_num
  · rw [Torus.hitTime, PhysChem.Kinetic.hitTime, h1, h2, h3, Real.sqrt_sq (by norm_num)]
    simp [EuclideanSpace.norm_eq, PiLp.inner_apply]; norm_num

/-- Periodic data for the Boltzmann equation: a density wave times a Gaussian, on the line with period 1. -/
example : ∃ T : ℝ, 0 < T ∧ ∃ f : ℝ → ℝ → ℝ → ℝ,
    IsMild T (fun x v => (2 + Real.cos (2 * Real.pi * x)) * Real.exp (-1 * ‖v‖ ^ 2)) f ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x v, f t (x + 1) v = f t x v := by
  obtain ⟨T, hT, h⟩ := exists_mild_torus (E := ℝ) (AddSubgroup.zmultiples 1) 3 one_pos
  obtain ⟨f, h1, h2, _⟩ := h (fun x v => (2 + Real.cos (2 * Real.pi * x)) * Real.exp (-1 * ‖v‖ ^ 2)) (by fun_prop)
    (fun x v => by
      have a1 := Real.neg_one_le_cos (2 * Real.pi * x)
      have a2 := Real.cos_le_one (2 * Real.pi * x)
      rw [abs_mul, Real.abs_exp, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    (fun s hs x v => by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
      have : 2 * Real.pi * (x + n • 1) = 2 * Real.pi * x + n * (2 * Real.pi) := by simp; ring
      simp only [this, Real.cos_add_int_mul_two_pi])
  exact ⟨T, hT, f, h1, h2 1 (AddSubgroup.mem_zmultiples 1)⟩

end

/-! ### Checks suggested by the review of the statements -/

section
open PhysChem.Kinetic PhysChem.Quantum MeasureTheory

/-- The unit sphere in space has area `4π`: the collision operator integrates over the full sphere. -/
example : (sph (E := R3)) Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sph, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three,
    finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; push_cast; ring

/-- For every admissible density that is not a Maxwellian the entropy integral is strictly negative. -/
example {f : R3 → ℝ} (hf : PhysChem.Kinetic.IsState f)
    (h : ¬ ∃ (ρ β : ℝ) (u : R3), 0 < ρ ∧ 0 < β ∧ f = maxwellian ρ β u) :
    ∫ v, Q f v * Real.log (f v) < 0 :=
  lt_of_le_of_ne (h_theorem hf) fun h0 => h (((h_equality (by simp) hf).out 1 3).1 h0)

end

/-! ### Chaotic initial data -/

section
open PhysChem.Kinetic.Torus Filter Topology MeasureTheory PhysChem.Kinetic
open scoped ENNReal

/-- Uniform position, velocity uniform in the unit ball. -/
noncomputable def ballData (d : ℕ) (z : Part d) : ℝ≥0∞ :=
  (Metric.ball (0 : R d) 1).indicator (fun _ => (volume (Metric.ball (0 : R d) 1))⁻¹) z.2

theorem ballData_isData (d : ℕ) : IsData 1 (ballData d) := by
  have h0 : volume (Metric.ball (0 : R d) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have h1 : ∫⁻ v : R d, (Metric.ball (0 : R d) 1).indicator (fun _ => (volume (Metric.ball (0 : R d) 1))⁻¹) v = 1 := by
    rw [lintegral_indicator_const measurableSet_ball, ENNReal.inv_mul_cancel h0 measure_ball_lt_top.ne]
  have hm : Measurable (ballData d) := (measurable_const.indicator measurableSet_ball).comp measurable_snd
  refine ⟨hm, ?_, fun _ => h1.le⟩
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  change ∫⁻ _, (∫⁻ v : R d, (Metric.ball (0 : R d) 1).indicator _ v) = 1
  simp [h1, volume_pi, Measure.pi_univ]

/-- A hundred spheres of diameter `1/100` in space: every single sphere is at most `1.01` times as likely to be in any
region of phase space as an independent particle. -/
example (A : Set (Fin 1 → Part 3)) :
    marginal 1 99 (chaotic (ballData 3) (1 + 99) (1 / 100)) A ≤
      (1 - 100 * ENNReal.ofReal (2 * (1 / 100)) ^ 3)⁻¹ *
        ((volume : Measure (Fin 1 → Part 3)).withDensity fun x => ∏ i, ballData 3 (x i)) A := by
  have h : ((1 + 99 : ℕ) : ℝ≥0∞) * (1 * ENNReal.ofReal (2 * (1 / 100)) ^ 3) < 1 := by
    rw [one_mul, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_one]
    norm_num
  have := chaotic_marginal_le (ballData_isData 3) h A
  rw [smul_apply, smul_eq_mul, pow_one, one_mul] at this
  norm_num at this ⊢
  exact this

/-- The smallness condition is needed: two spheres of diameter `2` do not fit on a circle of length `1`, and the
"initial law" is the zero measure. -/
example : ¬ IsProbabilityMeasure (chaotic (ballData 1) 2 2) := by
  have h : TOutside 2 1 2 = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h1 := hω (lift ω) (proj_lift ω) 0 1 (by decide)
    have h2 : ∀ i : Fin 2, (lift ω).1 i 0 ∈ Set.Ioc (0 : ℝ) 1 := fun i => by
      have := (AddCircle.equivIoc (1 : ℝ) 0 (ω.1 i 0)).2
      exact ⟨this.1, this.2.trans_eq (zero_add 1)⟩
    have h3 : ‖(lift ω).1 0 - (lift ω).1 1‖ = |(lift ω).1 0 0 - (lift ω).1 1 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have a := h2 0
    have b := h2 1
    rw [h3] at h1
    have : |(lift ω).1 0 0 - (lift ω).1 1 0| < 2 := by rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    linarith
  intro hp
  have := hp.measure_univ
  simp [chaotic, h] at this

end

end PhysChem.Tests
