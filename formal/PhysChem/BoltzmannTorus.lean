import PhysChem.BoltzmannLocal

/-!
# The Boltzmann equation on a torus

Functions on a torus are periodic functions in space. The solutions of `BoltzmannLocal.lean` need no decay in space, so
they include periodic ones: `mild_periodic` shows that periodic initial data give periodic solutions, and
`exists_mild_torus` states existence and uniqueness on a short time in that class.
-/

namespace PhysChem.Kinetic

open MeasureTheory Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- A translate of a solution is a solution. -/
theorem IsMild.translate {T : ℝ} {f₀ : E → E → ℝ} {f : ℝ → E → E → ℝ} (h : IsMild T f₀ f) (s : E) :
    IsMild T (fun x => f₀ (x + s)) fun t x => f t (x + s) where
  cont := h.cont.comp (f := fun q : ℝ × E × E => (q.1, q.2.1 + s, q.2.2)) (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩
  bound := by
    obtain ⟨M, b, hb, h1⟩ := h.bound
    exact ⟨M, b, hb, fun t ht x v => h1 t ht _ v⟩
  eq t ht x v := by
    rw [h.eq t ht, sub_add_eq_add_sub]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [sub_add_eq_add_sub]

/-- **Periodic data give periodic solutions.** -/
theorem mild_periodic {T : ℝ} {f₀ : E → E → ℝ} {f : ℝ → E → E → ℝ} (h : IsMild T f₀ f) {s : E}
    (hs : ∀ x v, f₀ (x + s) v = f₀ x v) : ∀ t ∈ Icc 0 T, ∀ x v, f t (x + s) v = f t x v := by
  have h1 := h.translate s
  have e : (fun x => f₀ (x + s)) = f₀ := funext fun x => funext fun v => hs x v
  rw [e] at h1
  exact mild_unique h1 h

/-- **Short-time solutions on a torus**: for data periodic under a lattice `Λ`, with the time depending only on the
Gaussian bound of the data; the solution is periodic, and it is the only one. -/
theorem exists_mild_torus [Nontrivial E] (Λ : AddSubgroup E) (M : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ T : ℝ, 0 < T ∧ ∀ f₀ : E → E → ℝ, Continuous (fun q : E × E => f₀ q.1 q.2) →
      (∀ x v, |f₀ x v| ≤ M * Real.exp (-β * ‖v‖ ^ 2)) → (∀ s ∈ Λ, ∀ x v, f₀ (x + s) v = f₀ x v) →
      ∃ f, IsMild T f₀ f ∧ (∀ s ∈ Λ, ∀ t ∈ Icc 0 T, ∀ x v, f t (x + s) v = f t x v) ∧
        ∀ g, IsMild T f₀ g → ∀ t ∈ Icc 0 T, ∀ x v, g t x v = f t x v := by
  obtain ⟨T, hT, h⟩ := exists_mild (E := E) M hβ
  refine ⟨T, hT, fun f₀ c b hΛ => ?_⟩
  obtain ⟨f, hf, _⟩ := h f₀ c b
  exact ⟨f, hf, fun s hs => mild_periodic hf (hΛ s hs), fun g hg => mild_unique hg hf⟩

end PhysChem.Kinetic
