import Mathlib

/-!
# Orbits of a flow: fixed points, lines and embedded circles

The topological half of the Arnold–Liouville theorem identifies the orbits of the commuting
Hamiltonian flows with tori `ℝⁿ/Λ`, `Λ` the stabilizer lattice.  Here we prove its
one-parameter case for **every continuous flow** `ϕ : Flow ℝ X` on a Hausdorff space, for
instance the flow of a Hamiltonian with one degree of freedom:

* the periods of a point `x`, `{t | ϕ_t x = x}`, form a **closed additive subgroup of `ℝ`**
  (`periods`, `isClosed_periods`), and `ϕ_s x = ϕ_t x ↔ s − t` is a period (`eq_iff`);
* **orbit trichotomy** (`trichotomy`): `x` is a fixed point, or `t ↦ ϕ_t x` is injective (the
  orbit is a line), or the periods are exactly `Tℤ` for some `T > 0`;
* in the periodic case `T` is the **minimal period** (`minimal_period`), and the orbit map
  descends to the circle `ℝ/Tℤ` as a **closed embedding onto the orbit**
  (`circle_closedEmbedding`, `range_circle`): every periodic orbit is an embedded circle,
  the Liouville torus `T¹`.
-/

open Set Topology

set_option linter.unusedSectionVars false

namespace FormalPhys.FlowOrbits

variable {X : Type*} [TopologicalSpace X] [T2Space X] (ϕ : Flow ℝ X) (x : X)

/-- The periods of `x`, the stabilizer of `x` under the flow. -/
def periods : AddSubgroup ℝ where
  carrier := {t | ϕ t x = x}
  zero_mem' := ϕ.map_zero_apply x
  add_mem' := by
    intro s t hs ht
    simp only [mem_setOf_eq] at *
    rw [ϕ.map_add, ht, hs]
  neg_mem' := by
    intro t ht
    simp only [mem_setOf_eq] at *
    calc ϕ (-t) x = ϕ (-t) (ϕ t x) := by rw [ht]
      _ = x := by rw [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]

theorem mem_periods {t : ℝ} : t ∈ periods ϕ x ↔ ϕ t x = x := Iff.rfl

/-- The orbit map `t ↦ ϕ_t x` is continuous. -/
theorem continuous_orbit : Continuous fun t => ϕ t x :=
  ϕ.continuous continuous_id continuous_const

/-- The periods form a closed subgroup. -/
theorem isClosed_periods : IsClosed (periods ϕ x : Set ℝ) :=
  isClosed_singleton.preimage (continuous_orbit ϕ x)

/-- Two times give the same point iff they differ by a period. -/
theorem eq_iff (s t : ℝ) : ϕ s x = ϕ t x ↔ -t + s ∈ periods ϕ x := by
  rw [mem_periods]
  constructor
  · intro h
    rw [ϕ.map_add, h, ← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply]
  · intro h
    calc ϕ s x = ϕ (t + (-t + s)) x := by rw [add_neg_cancel_left]
      _ = ϕ t x := by rw [ϕ.map_add, h]

/-- **Orbit trichotomy**: a fixed point, a line, or a periodic orbit with period lattice `Tℤ`. -/
theorem trichotomy :
    (∀ t, ϕ t x = x) ∨ Function.Injective (fun t => ϕ t x) ∨
      ∃ T > 0, ∀ t, ϕ t x = x ↔ ∃ n : ℤ, n • T = t := by
  rcases (periods ϕ x).dense_or_cyclic with hd | ⟨a, ha⟩
  · left
    intro t
    have h : (periods ϕ x : Set ℝ) = univ := by
      rw [← (isClosed_periods ϕ x).closure_eq, hd.closure_eq]
    have ht : t ∈ (periods ϕ x : Set ℝ) := by rw [h]; trivial
    exact ht
  · rw [← AddSubgroup.zmultiples_eq_closure] at ha
    by_cases ha0 : a = 0
    · right; left
      intro s t hst
      have h := (eq_iff ϕ x s t).1 hst
      rw [ha, ha0, AddSubgroup.mem_zmultiples_iff] at h
      obtain ⟨k, hk⟩ := h
      simp only [smul_zero] at hk
      linarith
    · right; right
      refine ⟨|a|, abs_pos.2 ha0, fun t => ?_⟩
      rw [← mem_periods, ha, AddSubgroup.mem_zmultiples_iff]
      rcases abs_choice a with h | h
      · rw [h]
      · rw [h]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨-k, by rw [neg_smul, smul_neg, neg_neg]⟩
        · rintro ⟨k, rfl⟩; exact ⟨-k, by rw [neg_smul, smul_neg]⟩

/-- In the periodic case `T` is the least positive period. -/
theorem minimal_period {T : ℝ} (hT : 0 < T) (h : ∀ t, ϕ t x = x ↔ ∃ n : ℤ, n • T = t)
    {t : ℝ} (ht : 0 < t) (hp : ϕ t x = x) : T ≤ t := by
  obtain ⟨n, rfl⟩ := (h t).1 hp
  rw [zsmul_eq_mul] at ht ⊢
  have hn : (0 : ℝ) < n := pos_of_mul_pos_left ht hT.le
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hn'' : (1 : ℤ) ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn''
  nlinarith

section circle

variable {ϕ x} {T : ℝ} (hT : 0 < T) (h : ∀ t, ϕ t x = x ↔ ∃ n : ℤ, n • T = t)
include hT h

theorem periods_eq : periods ϕ x = AddSubgroup.zmultiples T := by
  ext t
  rw [mem_periods, AddSubgroup.mem_zmultiples_iff, h]

theorem periodic : Function.Periodic (fun t => ϕ t x) T := fun t => by
  show ϕ (t + T) x = ϕ t x
  rw [ϕ.map_add, (h T).2 ⟨1, one_zsmul T⟩]

/-- The orbit map on the circle `ℝ/Tℤ`. -/
noncomputable def circle : AddCircle T → X := (periodic hT h).lift

theorem circle_coe (t : ℝ) : circle hT h (t : AddCircle T) = ϕ t x :=
  (periodic hT h).lift_coe t

theorem continuous_circle : Continuous (circle hT h) :=
  continuous_coinduced_dom.2 (continuous_orbit ϕ x)

theorem injective_circle : Function.Injective (circle hT h) := by
  intro p q hpq
  induction p using QuotientAddGroup.induction_on with
  | H s =>
  induction q using QuotientAddGroup.induction_on with
  | H t =>
  rw [circle_coe, circle_coe] at hpq
  rw [QuotientAddGroup.eq, ← periods_eq hT h]
  exact (eq_iff ϕ x t s).1 hpq.symm

/-- **A periodic orbit is an embedded circle**: the orbit map `ℝ/Tℤ → X` is a closed
embedding. -/
theorem circle_closedEmbedding : ClosedEmbedding (circle hT h) := by
  haveI : Fact (0 < T) := ⟨hT⟩
  exact (continuous_circle hT h).closedEmbedding (injective_circle hT h)

/-- Its image is the whole orbit. -/
theorem range_circle : range (circle hT h) = range fun t => ϕ t x := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    induction p using QuotientAddGroup.induction_on with
    | H t => exact ⟨t, (circle_coe hT h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, circle_coe hT h t⟩

end circle

end FormalPhys.FlowOrbits
