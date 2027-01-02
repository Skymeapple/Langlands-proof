import PhysChem.DeficiencyZero

/-!
# The deficiency as in the textbooks: `δ = n - ℓ - s`

`n` is the number of complexes, `ℓ` the number of linkage classes (connected components of the
reaction graph) and `s` the dimension of the span of the reaction vectors. `DeficiencyZero` was
defined by a condition on fluxes; here it is shown to be the same as `δ = 0`.
-/

namespace PhysChem.Network

open Finset

variable {S R : Type*} [Fintype S] [Fintype R] (N : Network S R)

/-- The complexes: every left or right side of a reaction. -/
def Cpx := {y : S → ℕ // ∃ r, N.src r = y ∨ N.tgt r = y}

instance : Finite N.Cpx :=
  Finite.of_surjective (fun q : R × Bool => (⟨if q.2 then N.src q.1 else N.tgt q.1,
      q.1, by cases q.2 <;> simp⟩ : N.Cpx)) fun ⟨y, r, h⟩ => by
    rcases h with h | h
    · exact ⟨(r, true), Subtype.ext (by simpa using h)⟩
    · exact ⟨(r, false), Subtype.ext (by simpa using h)⟩

/-- The left side of a reaction. -/
def srcC (r : R) : N.Cpx := ⟨N.src r, r, .inl rfl⟩
/-- The right side of a reaction. -/
def tgtC (r : R) : N.Cpx := ⟨N.tgt r, r, .inr rfl⟩

/-- Linkage classes: complexes up to chains of reactions in either direction. -/
def Linkage := Quot fun y y' : N.Cpx => ∃ r, N.srcC r = y ∧ N.tgtC r = y'

/-- The dimension of the span of the reaction vectors `tgt r - src r`. -/
noncomputable def stoichDim : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun r => fun s => ((N.tgt r s : ℝ) - N.src r s)))

/-- The deficiency `n - ℓ - s`. -/
noncomputable def deficiency : ℤ := (Nat.card N.Cpx : ℤ) - Nat.card N.Linkage - N.stoichDim

/-- Stoichiometric matrix, acting on fluxes. -/
noncomputable def stoichL : (R → ℝ) →ₗ[ℝ] (S → ℝ) :=
  Fintype.linearCombination ℝ fun r => fun s => ((N.tgt r s : ℝ) - N.src r s)

open Classical in
/-- Incidence matrix of the reaction graph, acting on fluxes. -/
noncomputable def incL : (R → ℝ) →ₗ[ℝ] (N.Cpx → ℝ) :=
  Fintype.linearCombination ℝ fun r => Pi.single (N.tgtC r) 1 - Pi.single (N.srcC r) 1

omit [Fintype S] in
theorem mem_ker_stoichL (a : R → ℝ) : a ∈ LinearMap.ker N.stoichL ↔ N.BalancesSpecies a := by
  simp [stoichL, BalancesSpecies, Fintype.linearCombination_apply, funext_iff]

theorem mem_ker_incL (a : R → ℝ) : a ∈ LinearMap.ker N.incL ↔ N.BalancesComplexes a := by
  classical
  have key : ∀ y : N.Cpx, N.incL a y =
      ∑ r with N.tgt r = y.1, a r - ∑ r with N.src r = y.1, a r := by
    intro y
    simp only [incL, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, mul_sub, sum_sub_distrib, sum_filter]
    have hsingle : ∀ c : N.Cpx, (Pi.single c (1 : ℝ) : N.Cpx → ℝ) y = if c.1 = y.1 then 1 else 0 :=
      fun c => by
        by_cases h : c = y
        · subst h; simp
        · rw [Pi.single_eq_of_ne (Ne.symm h), ite_eq_right fun e => h (Subtype.ext e)]
    congr 1 <;> refine sum_congr rfl fun r _ => ?_ <;> rw [hsingle, mul_ite, mul_one, mul_zero] <;> rfl
  rw [LinearMap.mem_ker, funext_iff]
  constructor
  · intro h y
    by_cases hy : ∃ r, N.src r = y ∨ N.tgt r = y
    · have := (key ⟨y, hy⟩).symm.trans (h ⟨y, hy⟩)
      convert (sub_eq_zero.1 this).symm
    · push Not at hy
      rw [sum_eq_zero, sum_eq_zero]
      · intro r hr; exact absurd (by simpa using hr) (hy r).2
      · intro r hr; exact absurd (by simpa using hr) (hy r).1
  · intro h y
    rw [key, Pi.zero_apply, sub_eq_zero]
    convert (h y.1).symm

omit [Fintype S] in
/-- A flux that balances the complexes balances the species. -/
theorem ker_incL_le : LinearMap.ker N.incL ≤ LinearMap.ker N.stoichL := by
  classical
  have := Fintype.ofFinite N.Cpx
  let Y : (N.Cpx → ℝ) →ₗ[ℝ] (S → ℝ) := Fintype.linearCombination ℝ fun y => fun s => (y.1 s : ℝ)
  have : N.stoichL = Y ∘ₗ N.incL := by
    refine LinearMap.pi_ext' fun r => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply, stoichL, incL, Y,
      Fintype.linearCombination_apply_single, one_smul, map_sub]
    rfl
  rw [this]
  exact LinearMap.ker_le_ker_comp _ _

theorem rank_toMatrix' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (f : (n → ℝ) →ₗ[ℝ] (m → ℝ)) :
    (LinearMap.toMatrix' f).rank = Module.finrank ℝ (LinearMap.range f) := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.mulVecLin_toMatrix']

omit [Fintype S] in
/-- The rank of the incidence matrix is `n - ℓ`. -/
theorem rank_incL : Module.finrank ℝ (LinearMap.range N.incL) + Nat.card N.Linkage = Nat.card N.Cpx := by
  classical
  have := Fintype.ofFinite N.Cpx
  have : Finite N.Linkage := Finite.of_surjective (Quot.mk _ : N.Cpx → N.Linkage) Quot.mk_surjective
  have := Fintype.ofFinite N.Linkage
  -- the transposed map: differences of a function on complexes
  let D : (N.Cpx → ℝ) →ₗ[ℝ] (R → ℝ) :=
    LinearMap.pi fun r => (LinearMap.proj (N.tgtC r) : (N.Cpx → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (N.srcC r)
  have hD : LinearMap.toMatrix' D = (LinearMap.toMatrix' N.incL).transpose := by
    ext r y
    rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have h : N.incL (fun j' => if j' = r then 1 else 0) =
        Pi.single (N.tgtC r) 1 - Pi.single (N.srcC r) 1 := by
      have : (fun j' => if j' = r then (1 : ℝ) else 0) = Pi.single r 1 := by
        ext j; simp [Pi.single_apply]
      rw [this, incL, Fintype.linearCombination_apply_single, one_smul]
    rw [show (Pi.single r 1 : R → ℝ) = fun j' => if j' = r then 1 else 0 by
      ext j; simp [Pi.single_apply], h]
    simp [D, Pi.single_apply, eq_comm]
  have h1 : Module.finrank ℝ (LinearMap.range D) = Module.finrank ℝ (LinearMap.range N.incL) := by
    have := Matrix.rank_transpose (LinearMap.toMatrix' N.incL)
    rw [← hD] at this
    exact (rank_toMatrix' D).symm.trans (this.trans (rank_toMatrix' N.incL))
  let P : (N.Linkage → ℝ) →ₗ[ℝ] (N.Cpx → ℝ) := LinearMap.funLeft ℝ ℝ (Quot.mk _)
  have hP : Function.Injective P := LinearMap.funLeft_injective_of_surjective _ _ _ Quot.mk_surjective
  have hk : LinearMap.ker D = LinearMap.range P := by
    ext g
    constructor
    · intro hg
      refine ⟨Quot.lift g ?_, rfl⟩
      rintro _ _ ⟨r, rfl, rfl⟩
      have := congrFun (LinearMap.mem_ker.1 hg) r
      exact (sub_eq_zero.1 this).symm
    · rintro ⟨f, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun r => sub_eq_zero.2 ?_)
      exact congrArg f (Quot.sound ⟨r, rfl, rfl⟩).symm
  have h2 := D.finrank_range_add_finrank_ker
  rw [h1, hk, LinearMap.finrank_range_of_inj hP, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h2
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- **The definition used in this repository is the textbook one.** -/
theorem deficiencyZero_iff : N.DeficiencyZero ↔ N.deficiency = 0 := by
  have hs : N.stoichDim = Module.finrank ℝ (LinearMap.range N.stoichL) := by
    rw [stoichDim, stoichL, Fintype.range_linearCombination]
  have h1 := N.incL.finrank_range_add_finrank_ker
  have h2 := N.stoichL.finrank_range_add_finrank_ker
  have h3 := N.rank_incL
  have h4 : N.DeficiencyZero ↔ LinearMap.ker N.stoichL ≤ LinearMap.ker N.incL := by
    simp only [DeficiencyZero, IsMemLE.le_iff_mem_imp_mem, mem_ker_stoichL, mem_ker_incL]
  rw [h4, deficiency, hs]
  constructor
  · intro h
    have := le_antisymm h N.ker_incL_le
    rw [this] at h2
    omega
  · intro h
    exact (Submodule.eq_of_le_of_finrank_eq N.ker_incL_le (by omega)).ge

/-- The deficiency is never negative. -/
theorem deficiency_nonneg : 0 ≤ N.deficiency := by
  have hs : N.stoichDim = Module.finrank ℝ (LinearMap.range N.stoichL) := by
    rw [stoichDim, stoichL, Fintype.range_linearCombination]
  have h1 := N.incL.finrank_range_add_finrank_ker
  have h2 := N.stoichL.finrank_range_add_finrank_ker
  have h3 := N.rank_incL
  have h4 := Submodule.finrank_mono N.ker_incL_le
  rw [deficiency, hs]
  omega

end PhysChem.Network
