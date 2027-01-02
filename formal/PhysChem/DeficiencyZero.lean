import PhysChem.ReactionNetwork

/-!
# Networks of deficiency zero

The deficiency is `dim ker(stoichiometric matrix) - dim ker(incidence matrix of the reaction
graph)`. Deficiency zero therefore says: every flux vector that balances all species already
balances all complexes. That is the definition used here.
-/

namespace PhysChem.Network

open Finset Real

variable {S R : Type*} [Fintype S] [Fintype R] (N : Network S R)

open Classical in
/-- The flux vector `a` balances every complex. -/
def BalancesComplexes (a : R → ℝ) : Prop :=
  ∀ y : S → ℕ, ∑ r with N.src r = y, a r = ∑ r with N.tgt r = y, a r

/-- The flux vector `a` balances every species. -/
def BalancesSpecies (a : R → ℝ) : Prop :=
  ∀ s, ∑ r, a r * ((N.tgt r s : ℝ) - N.src r s) = 0

/-- Deficiency zero. -/
def DeficiencyZero : Prop := ∀ a : R → ℝ, N.BalancesSpecies a → N.BalancesComplexes a

/-- One reaction step between complexes. -/
def Step (y y' : S → ℕ) : Prop := ∃ r, N.src r = y ∧ N.tgt r = y'

/-- Weakly reversible: every reaction can be undone by a chain of reactions. -/
def WeaklyReversible : Prop := ∀ r, Relation.ReflTransGen N.Step (N.tgt r) (N.src r)

variable {N}

/-- A strictly positive flux that balances all complexes forces weak reversibility. -/
theorem weaklyReversible_of_circulation {a : R → ℝ} (ha : ∀ r, 0 < a r)
    (hb : N.BalancesComplexes a) : N.WeaklyReversible := by
  classical
  intro r₀
  by_contra hne
  let U : (S → ℕ) → Prop := fun y => Relation.ReflTransGen N.Step (N.tgt r₀) y
  let M : Network S R := ⟨N.src, N.tgt, a, fun r => (ha r).le⟩
  have hM : M.ComplexBalanced (fun _ => 1) := by
    intro y
    have := hb y
    simp only [flux, mono, one_pow, prod_const_one, mul_one, M]
    convert this
  have key := hM.sum_eq (fun y => if U y then (1 : ℝ) else 0)
  simp only [flux, mono, one_pow, prod_const_one, mul_one, M] at key
  have hlt : ∑ r, a r * (if U (N.src r) then (1 : ℝ) else 0) <
      ∑ r, a r * (if U (N.tgt r) then (1 : ℝ) else 0) := by
    refine sum_lt_sum (fun r _ => ?_) ⟨r₀, mem_univ _, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (ha r).le
      by_cases h : U (N.src r)
      · have h' : U (N.tgt r) := Relation.ReflTransGen.tail h ⟨r, rfl, rfl⟩
        rw [if_pos h, if_pos h']
      · rw [if_neg h]; split_ifs <;> norm_num
    · have h1 : U (N.tgt r₀) := Relation.ReflTransGen.refl
      have h2 : ¬ U (N.src r₀) := hne
      rw [if_pos h1, if_neg h2]
      simpa using ha r₀
  linarith

/-- With deficiency zero, every positive equilibrium is complex balanced. -/
theorem DeficiencyZero.complexBalanced (hδ : N.DeficiencyZero) {c : S → ℝ}
    (h : N.rhs c = 0) : N.ComplexBalanced c :=
  hδ (N.flux c) fun s => congrFun h s

/-- **Deficiency zero theorem, the "no" half.** A deficiency-zero network that is not weakly
reversible has no positive equilibrium, whatever its (positive) rate constants. -/
theorem DeficiencyZero.no_equilibrium (hδ : N.DeficiencyZero) (hk : ∀ r, 0 < N.k r)
    (hw : ¬ N.WeaklyReversible) (c : S → ℝ) (hc : ∀ s, 0 < c s) : N.rhs c ≠ 0 := fun h =>
  hw (weaklyReversible_of_circulation
    (fun r => mul_pos (hk r) (prod_pos fun s _ => pow_pos (hc s) _)) (hδ.complexBalanced h))

/-- **Deficiency zero theorem, uniqueness and stability.** If a deficiency-zero network has a
positive equilibrium `c`, then it is the only one in its stoichiometric class and the free energy
relative to `c` never increases along positive trajectories. -/
theorem DeficiencyZero.unique_and_lyapunov (hδ : N.DeficiencyZero) (hk : ∀ r, 0 < N.k r)
    {c : S → ℝ} (hc : ∀ s, 0 < c s) (h : N.rhs c = 0) :
    (∀ x : S → ℝ, (∀ s, 0 < x s) → N.rhs x = 0 →
      (∃ a : R → ℝ, ∀ s, x s - c s = ∑ r, a r * ((N.tgt r s : ℝ) - N.src r s)) → x = c) ∧
    ∀ x : ℝ → S → ℝ, N.IsSolution x → AntitoneOn (fun t => freeEnergy c (x t)) (Set.Ici 0) :=
  ⟨fun _ hx hx0 ⟨a, ha⟩ => equilibrium_unique hk (hδ.complexBalanced h) hc hx hx0 a ha,
    fun _ hx => freeEnergy_antitone (hδ.complexBalanced h) hc hx⟩

end PhysChem.Network
