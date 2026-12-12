import Mathlib

/-!
# Weak solutions of the Dirichlet problem `−u'' = f` on `[0, 1]`

The weak formulation of `−u'' = f`, `u(0) = u(1) = 0` asks for

  `∫₀¹ u' v' = ∫₀¹ f v`  for every test function `v ∈ C¹` with `v(0) = v(1) = 0`.

For continuous `f`:

* **Existence** (`weak_solution`): `u(x) = Cx − ∫₀ˣ (x − y) f(y) dy` with
  `C = ∫₀¹ (1 − y) f(y) dy` satisfies the boundary conditions, has `u' = C − ∫₀ˣ f` and
  `u'' = −f` (`u_strong`), and solves the weak formulation (integration by parts);
* **Uniqueness** (`energy_unique`, `weak_unique`): if `w ∈ C¹` vanishes at `0` and
  `∫₀¹ w'² = 0`, then `w = 0` on `[0, 1]`. Testing the difference of two weak solutions
  against itself gives exactly this, so weak solutions in `C¹` are unique.

This is the energy method behind Lax–Milgram, in the class of `C¹` functions; the completion
to the Sobolev space `H¹₀` is not formalized here.
-/

open intervalIntegral Set Filter Topology

namespace FormalPhys.WeakDirichlet

variable (f : ℝ → ℝ)

noncomputable def F1 (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f y
noncomputable def F2 (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, y * f y
noncomputable def C : ℝ := ∫ y in (0 : ℝ)..1, (1 - y) * f y
/-- The solution `u(x) = Cx − (x F1(x) − F2(x)) = Cx − ∫₀ˣ (x − y) f(y) dy`. -/
noncomputable def u (x : ℝ) : ℝ := C f * x - (x * F1 f x - F2 f x)

variable {f}

theorem u_strong (hf : Continuous f) (x : ℝ) :
    HasDerivAt (u f) (C f - F1 f x) x ∧ HasDerivAt (fun x => C f - F1 f x) (-f x) x := by
  have h1 : HasDerivAt (F1 f) (f x) x := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2 : HasDerivAt (F2 f) (x * f x) x :=
    ((continuous_id.mul hf).integral_hasStrictDerivAt 0 x).hasDerivAt
  constructor
  · have := (((hasDerivAt_id x).const_mul (C f)).sub (((hasDerivAt_id x).mul h1).sub h2))
    convert this using 1
    simp
  · simpa using h1.const_sub (C f)

theorem u_zero : u f 0 = 0 := by simp [u, F1, F2]

theorem u_one (hf : Continuous f) : u f 1 = 0 := by
  have hi1 : IntervalIntegrable f MeasureTheory.volume 0 1 := hf.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun y => y * f y) MeasureTheory.volume 0 1 :=
    (continuous_id.mul hf).intervalIntegrable 0 1
  have : C f = F1 f 1 - F2 f 1 := by
    simp only [C, F1, F2]
    rw [← integral_sub hi1 hi2]
    congr 1; ext y; ring
  simp only [u, this]; ring

/-- **Existence of a weak solution.** -/
theorem weak_solution (hf : Continuous f) (v v' : ℝ → ℝ) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : Continuous v') (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ∫ x in (0 : ℝ)..1, (C f - F1 f x) * v' x = ∫ x in (0 : ℝ)..1, f x * v x := by
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => (u_strong hf x).2) (fun x _ => hv x)
    ((hf.neg).intervalIntegrable 0 1) (hv'.intervalIntegrable 0 1)]
  rw [hv0, hv1]
  simp [integral_neg]

/-- **The energy argument:** a `C¹` function vanishing at `0` with `∫₀¹ w'² = 0` is zero. -/
theorem energy_unique (w w' : ℝ → ℝ) (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : Continuous w')
    (h0 : w 0 = 0) (hE : ∫ x in (0 : ℝ)..1, w' x * w' x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, w x = 0 := by
  set g := fun x => w' x * w' x
  have hg : Continuous g := hw'.mul hw'
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_self_nonneg _
  set G := fun x => ∫ y in (0 : ℝ)..x, g y
  have hGd : ∀ x, HasDerivAt G (g x) x := fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hGzero : ∀ x ∈ Icc (0 : ℝ) 1, G x = 0 := by
    intro x hx
    have hlo : 0 ≤ G x := integral_nonneg hx.1 (fun y _ => hg0 y)
    have hhi : G 1 - G x = ∫ y in x..1, g y := by
      simp only [G]
      exact integral_interval_sub_left (hg.intervalIntegrable 0 1) (hg.intervalIntegrable 0 x)
    have : 0 ≤ ∫ y in x..1, g y := integral_nonneg hx.2 (fun y _ => hg0 y)
    linarith
  have hw'0 : ∀ x ∈ Ioo (0 : ℝ) 1, w' x = 0 := by
    intro x hx
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] G := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      exact (hGzero y hy).symm
    have h := (hGd x).congr_of_eventuallyEq hev
    have hgx : g x = 0 := h.unique (hasDerivAt_const x 0)
    exact mul_self_eq_zero.mp hgx
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, h0]
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope w w' hx0
      (fun y _ => (hw y).continuousAt.continuousWithinAt) (fun y _ => hw y)
    rw [hw'0 c ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩, h0, sub_zero, sub_zero] at hcd
    exact (div_eq_zero_iff.mp hcd.symm).resolve_right hx0.ne'

/-- **Uniqueness of weak solutions** in `C¹`: two weak solutions with the same boundary values
coincide on `[0, 1]`. -/
theorem weak_unique (u₁ u₁' u₂ u₂' : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt u₁ (u₁' x) x) (h₂ : ∀ x, HasDerivAt u₂ (u₂' x) x)
    (c₁ : Continuous u₁') (c₂ : Continuous u₂')
    (b₁ : u₁ 0 = 0 ∧ u₁ 1 = 0) (b₂ : u₂ 0 = 0 ∧ u₂ 1 = 0)
    (weak₁ : ∀ v v' : ℝ → ℝ, (∀ x, HasDerivAt v (v' x) x) → Continuous v' → v 0 = 0 → v 1 = 0 →
      ∫ x in (0 : ℝ)..1, u₁' x * v' x = ∫ x in (0 : ℝ)..1, f x * v x)
    (weak₂ : ∀ v v' : ℝ → ℝ, (∀ x, HasDerivAt v (v' x) x) → Continuous v' → v 0 = 0 → v 1 = 0 →
      ∫ x in (0 : ℝ)..1, u₂' x * v' x = ∫ x in (0 : ℝ)..1, f x * v x) :
    ∀ x ∈ Icc (0 : ℝ) 1, u₁ x = u₂ x := by
  set w := fun x => u₁ x - u₂ x
  set w' := fun x => u₁' x - u₂' x
  have hw : ∀ x, HasDerivAt w (w' x) x := fun x => (h₁ x).sub (h₂ x)
  have hw' : Continuous w' := c₁.sub c₂
  have hw0 : w 0 = 0 := by simp [w, b₁.1, b₂.1]
  have hw1 : w 1 = 0 := by simp [w, b₁.2, b₂.2]
  have e1 := weak₁ w w' hw hw' hw0 hw1
  have e2 := weak₂ w w' hw hw' hw0 hw1
  have hE : ∫ x in (0 : ℝ)..1, w' x * w' x = 0 := by
    have : ∫ x in (0 : ℝ)..1, w' x * w' x =
        (∫ x in (0 : ℝ)..1, u₁' x * w' x) - ∫ x in (0 : ℝ)..1, u₂' x * w' x := by
      rw [← integral_sub ((c₁.mul hw').intervalIntegrable 0 1) ((c₂.mul hw').intervalIntegrable 0 1)]
      congr 1; ext x; simp only [w']; ring
    rw [this, e1, e2, sub_self]
  intro x hx
  have := energy_unique w w' hw hw' hw0 hE x hx
  simp only [w] at this
  linarith

end FormalPhys.WeakDirichlet
