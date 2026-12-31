import PhysChem.ReactionNetwork
import PhysChem.Gibbs

/-!
# From stochastic dynamics to the second law

A finite Markov master equation is a reaction network whose complexes are single species. The
Horn–Jackson theorem then gives: if the Gibbs state is stationary, the Helmholtz free energy
`⟨E⟩ - TS` never increases. Detailed balance is not needed.
-/

namespace PhysChem

open Finset Real

variable {ι : Type*} [Fintype ι]

/-- `p` solves `dp_i/dt = Σ_j (p_j q_{ji} - p_i q_{ij})` for `t ≥ 0`, with positive entries. -/
structure SolvesMaster (q : ι → ι → ℝ) (p : ℝ → ι → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → ∀ i, 0 < p t i
  deriv : ∀ t, 0 ≤ t → ∀ i,
    HasDerivAt (fun τ => p τ i) (∑ j, (p t j * q j i - p t i * q i j)) t

/-- `ϖ` is stationary for the rates `q`. -/
def Stationary (q : ι → ι → ℝ) (ϖ : ι → ℝ) : Prop :=
  ∀ i, ∑ j, (ϖ j * q j i - ϖ i * q i j) = 0

open Classical in
/-- The master equation as a reaction network. -/
noncomputable def markovNetwork (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) : Network ι (ι × ι) where
  src r := Pi.single r.1 1
  tgt r := Pi.single r.2 1
  k r := q r.1 r.2
  k_nonneg r := hq r.1 r.2

theorem mono_single [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    Network.mono x (Pi.single i 1) = x i := by
  unfold Network.mono
  rw [prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem markov_flux (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) (x : ι → ℝ) (r : ι × ι) :
    (markovNetwork q hq).flux x r = x r.1 * q r.1 r.2 := by
  classical
  have := mono_single x r.1
  simp only [Network.flux, markovNetwork]
  rw [mul_comm]
  congr 1

theorem markov_rhs (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) (x : ι → ℝ) (i : ι) :
    (markovNetwork q hq).rhs x i = ∑ j, (x j * q j i - x i * q i j) := by
  classical
  simp only [Network.rhs, markov_flux, mul_sub, sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single i]
    · simp [markovNetwork]
    · intro b _ hb; simp [markovNetwork, hb.symm]
    · simp
  · rw [Fintype.sum_prod_type, sum_eq_single i]
    · simp [markovNetwork]
    · intro b _ hb; simp [markovNetwork, hb.symm]
    · simp

theorem markov_complexBalanced {q : ι → ι → ℝ} (hq : ∀ i j, 0 ≤ q i j) {ϖ : ι → ℝ}
    (h : Stationary q ϖ) : (markovNetwork q hq).ComplexBalanced ϖ := by
  classical
  intro y
  simp only [markov_flux, sum_filter, Fintype.sum_prod_type]
  by_cases hy : ∃ i, y = Pi.single i 1
  · obtain ⟨i, rfl⟩ := hy
    have hinj : ∀ a : ι, (Pi.single a 1 : ι → ℕ) = Pi.single i 1 ↔ a = i := by
      intro a
      constructor
      · intro e
        by_contra hne
        have := congrFun e a
        simp [hne] at this
      · rintro rfl; rfl
    have hi := h i
    rw [sum_sub_distrib] at hi
    have e1 : ∀ a b : ι, ((markovNetwork q hq).src (a, b) = Pi.single i 1) ↔ a = i := by
      intro a b; rw [← hinj a]; simp only [markovNetwork]
    have e2 : ∀ a b : ι, ((markovNetwork q hq).tgt (a, b) = Pi.single i 1) ↔ b = i := by
      intro a b; rw [← hinj b]; simp only [markovNetwork]
    simp only [e1, e2]
    rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
    simp only [ite_true, sum_ite_eq', mem_univ]
    linarith
  · have e1 : ∀ r, (markovNetwork q hq).src r ≠ y := fun r e =>
      hy ⟨r.1, by rw [← e]; simp only [markovNetwork]⟩
    have e2 : ∀ r, (markovNetwork q hq).tgt r ≠ y := fun r e =>
      hy ⟨r.2, by rw [← e]; simp only [markovNetwork]⟩
    simp [e1, e2]

/-- **H-theorem** for finite Markov dynamics with any positive stationary state. -/
theorem relativeEntropy_antitone {q : ι → ι → ℝ} (hq : ∀ i j, 0 ≤ q i j) {ϖ : ι → ℝ}
    (hpi : ∀ i, 0 < ϖ i) (h : Stationary q ϖ) {p : ℝ → ι → ℝ} (hp : SolvesMaster q p) :
    AntitoneOn (fun t => Network.freeEnergy ϖ (p t)) (Set.Ici 0) :=
  Network.freeEnergy_antitone (markov_complexBalanced hq h) hpi
    ⟨hp.pos, fun t ht i => by rw [markov_rhs]; exact hp.deriv t ht i⟩

theorem total_probability {q : ι → ι → ℝ} (hq : ∀ i j, 0 ≤ q i j) {p : ℝ → ι → ℝ}
    (hp : SolvesMaster q p) {t : ℝ} (ht : 0 ≤ t) : ∑ i, p t i = ∑ i, p 0 i := by
  classical
  have := Network.conserved (N := markovNetwork q hq) (x := p)
    ⟨hp.pos, fun t ht i => by rw [markov_rhs]; exact hp.deriv t ht i⟩ (fun _ => 1)
    (fun r => by simp [Network.dot, markovNetwork, ← Nat.cast_sum]) ht
  simpa using this

/-- **Second law at fixed temperature, derived from the dynamics.** If the Gibbs state is
stationary, `⟨E⟩ - TS` never increases. -/
theorem helmholtz_antitone [Nonempty ι] {q : ι → ι → ℝ} (hq : ∀ i j, 0 ≤ q i j) {β : ℝ}
    (hβ : 0 < β) (E : ι → ℝ) (h : Stationary q (gibbs β E)) {p : ℝ → ι → ℝ}
    (hp : SolvesMaster q p) (h1 : ∑ i, p 0 i = 1) :
    AntitoneOn (fun t => helmholtz β E (p t)) (Set.Ici 0) := by
  have hF : ∀ t, 0 ≤ t → helmholtz β E (p t) =
      -(1 / β) * log (Z β E) + (1 / β) * Network.freeEnergy (gibbs β E) (p t) := by
    intro t ht
    have hs : ∑ i, p t i = 1 := (total_probability hq hp ht).trans h1
    rw [helmholtz_eq hβ E (p t) hs, Network.freeEnergy, sum_add_distrib, sum_sub_distrib, hs,
      gibbs_sum]
    ring
  intro s hs t ht hst
  have := relativeEntropy_antitone hq (gibbs_pos β E) h hp hs ht hst
  simp only [hF s hs, hF t ht]
  have := mul_le_mul_of_nonneg_left this (one_div_pos.mpr hβ).le
  linarith

end PhysChem
