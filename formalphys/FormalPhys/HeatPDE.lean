import Mathlib

/-!
# Energy dissipation for the continuous heat equation, energy conservation for the wave equation

For a solution of the heat equation `u_t = u_xx` on `[0, L]` with Dirichlet boundary conditions
`u(t,0) = u(t,L) = 0`, the energy `E(t) = ∫₀ᴸ u(t,x)² dx` obeys

  `E'(t) = -2 ∫₀ᴸ u_x(t,x)² dx ≤ 0`,

so `E` is non-increasing. This is the continuum counterpart of `HeatEnergy.lean`, which proves the
same for the finite-difference scheme. The proof differentiates under the integral sign
(dominated convergence, using a bound on a compact set), then integrates by parts, and the
boundary terms vanish by the Dirichlet condition.

For the wave equation `u_tt = u_xx` with fixed ends, the same two steps show that the energy
`½ ∫ (u_t² + u_x²)` is exactly conserved (`WavePDE.energy_const`).
-/

set_option linter.unusedSectionVars false

namespace FormalPhys.HeatPDE

open MeasureTheory intervalIntegral Set

variable (L : ℝ) (u ut ux uxx : ℝ → ℝ → ℝ)

/-- Energy `E(t) = ∫₀ᴸ u(t,x)² dx`. -/
noncomputable def E (t : ℝ) : ℝ := ∫ x in (0:ℝ)..L, (u t x) ^ 2

/-- Standing hypotheses: `u` is a classical solution of the heat equation with Dirichlet
boundary conditions. -/
structure Solution : Prop where
  ht : ∀ t x, HasDerivAt (fun s => u s x) (ut t x) t
  hx : ∀ t x, HasDerivAt (u t) (ux t x) x
  hxx : ∀ t x, HasDerivAt (ux t) (uxx t x) x
  heat : ∀ t x, ut t x = uxx t x
  cu : Continuous (Function.uncurry u)
  cut : Continuous (Function.uncurry ut)
  cux : Continuous (Function.uncurry ux)
  left : ∀ t, u t 0 = 0
  right : ∀ t, u t L = 0

variable {L u ut ux uxx}

/-- Differentiation under the integral sign: `E'(t) = ∫₀ᴸ 2 u u_t dx`. -/
theorem hasDerivAt_E (h : Solution L u ut ux uxx) (t : ℝ) :
    HasDerivAt (E L u) (∫ x in (0:ℝ)..L, 2 * u t x * ut t x) t := by
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ uIcc (0:ℝ) L) :=
    (isCompact_closedBall t 1).prod isCompact_uIcc
  have hc : Continuous fun p : ℝ × ℝ => 2 * u p.1 p.2 * ut p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × ℝ => u p.1 p.2 := h.cu
    have h2 : Continuous fun p : ℝ × ℝ => ut p.1 p.2 := h.cut
    exact (continuous_const.mul h1).mul h2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have cx : ∀ s, Continuous (u s) := fun s =>
    h.cu.comp (Continuous.Prod.mk s)
  have cxt : ∀ s, Continuous (ut s) := fun s =>
    h.cut.comp (Continuous.Prod.mk s)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := L)
    (F := fun s x => (u s x) ^ 2) (F' := fun s x => 2 * u s x * ut s x) (x₀ := t)
    (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun s => ((cx s).pow 2).aestronglyMeasurable)
    (((cx t).pow 2).intervalIntegrable 0 L)
    ((continuous_const.mul (cx t)).mul (cxt t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs => by
      apply hC (s, x)
      exact ⟨Metric.ball_subset_closedBall hs, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s _ => by
      have := (h.ht s x).pow 2
      convert this using 1; push_cast; ring)
  exact this.2

/-- **Energy identity:** `E'(t) = -2 ∫₀ᴸ u_x² dx`. -/
theorem energy_identity (h : Solution L u ut ux uxx) (t : ℝ) :
    HasDerivAt (E L u) (-2 * ∫ x in (0:ℝ)..L, (ux t x) ^ 2) t := by
  convert hasDerivAt_E h t using 1
  have cux : Continuous (ux t) := h.cux.comp (Continuous.Prod.mk t)
  have cuxx : Continuous (uxx t) := by
    have : uxx t = ut t := funext fun x => (h.heat t x).symm
    rw [this]; exact h.cut.comp (Continuous.Prod.mk t)
  have ibp := integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => h.hx t x) (fun x _ => h.hxx t x)
    (cux.intervalIntegrable 0 L) (cuxx.intervalIntegrable 0 L)
  rw [h.left, h.right, zero_mul, zero_mul, sub_zero, zero_sub] at ibp
  have e1 : (∫ x in (0:ℝ)..L, 2 * u t x * ut t x) = 2 * ∫ x in (0:ℝ)..L, u t x * uxx t x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; rw [h.heat]; ring
  rw [e1, ibp]
  have e2 : (∫ x in (0:ℝ)..L, ux t x * ux t x) = ∫ x in (0:ℝ)..L, (ux t x) ^ 2 := by
    congr 1; ext x; ring
  rw [e2]; ring

/-- **Energy dissipation:** for `L ≥ 0`, `E` is non-increasing in time. -/
theorem energy_antitone (h : Solution L u ut ux uxx) (hL : 0 ≤ L) : Antitone (E L u) := by
  apply antitone_of_deriv_nonpos (fun t => (energy_identity h t).differentiableAt)
  intro t
  rw [(energy_identity h t).deriv]
  have : 0 ≤ ∫ x in (0:ℝ)..L, (ux t x) ^ 2 :=
    intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _
  linarith

end FormalPhys.HeatPDE

namespace FormalPhys.WavePDE

open MeasureTheory intervalIntegral Set

variable {L : ℝ} {ut ux utt uxt uxx : ℝ → ℝ → ℝ}

/-- Wave energy `E(t) = ½ ∫₀ᴸ (u_t² + u_x²) dx`. -/
noncomputable def E (L : ℝ) (ut ux : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..L, ((ut t x) ^ 2 + (ux t x) ^ 2) / 2

/-- A classical solution of `u_tt = u_xx` on `[0, L]` with Dirichlet ends. The ends being fixed
gives `u_t = 0` there. The mixed partial `u_xt = u_tx` is the common derivative `uxt`. -/
structure Solution (L : ℝ) (ut ux utt uxt uxx : ℝ → ℝ → ℝ) : Prop where
  htt : ∀ t x, HasDerivAt (fun s => ut s x) (utt t x) t
  hxt : ∀ t x, HasDerivAt (fun s => ux s x) (uxt t x) t
  htx : ∀ t x, HasDerivAt (ut t) (uxt t x) x
  hxx : ∀ t x, HasDerivAt (ux t) (uxx t x) x
  wave : ∀ t x, utt t x = uxx t x
  cut : Continuous (Function.uncurry ut)
  cux : Continuous (Function.uncurry ux)
  cutt : Continuous (Function.uncurry utt)
  cuxt : Continuous (Function.uncurry uxt)
  left : ∀ t, ut t 0 = 0
  right : ∀ t, ut t L = 0

theorem hasDerivAt_E (h : Solution L ut ux utt uxt uxx) (t : ℝ) :
    HasDerivAt (E L ut ux) (∫ x in (0:ℝ)..L, ut t x * utt t x + ux t x * uxt t x) t := by
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ uIcc (0:ℝ) L) :=
    (isCompact_closedBall t 1).prod isCompact_uIcc
  have c1 : Continuous fun p : ℝ × ℝ => ut p.1 p.2 := h.cut
  have c2 : Continuous fun p : ℝ × ℝ => ux p.1 p.2 := h.cux
  have c3 : Continuous fun p : ℝ × ℝ => utt p.1 p.2 := h.cutt
  have c4 : Continuous fun p : ℝ × ℝ => uxt p.1 p.2 := h.cuxt
  have hc : Continuous fun p : ℝ × ℝ => ut p.1 p.2 * utt p.1 p.2 + ux p.1 p.2 * uxt p.1 p.2 :=
    (c1.mul c3).add (c2.mul c4)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have s1 : ∀ s, Continuous (ut s) := fun s => h.cut.comp (Continuous.Prod.mk s)
  have s2 : ∀ s, Continuous (ux s) := fun s => h.cux.comp (Continuous.Prod.mk s)
  have s3 : ∀ s, Continuous (utt s) := fun s => h.cutt.comp (Continuous.Prod.mk s)
  have s4 : ∀ s, Continuous (uxt s) := fun s => h.cuxt.comp (Continuous.Prod.mk s)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := L)
    (F := fun s x => ((ut s x) ^ 2 + (ux s x) ^ 2) / 2)
    (F' := fun s x => ut s x * utt s x + ux s x * uxt s x) (x₀ := t)
    (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun s =>
      ((((s1 s).pow 2).add ((s2 s).pow 2)).div_const 2).aestronglyMeasurable)
    (((((s1 t).pow 2).add ((s2 t).pow 2)).div_const 2).intervalIntegrable 0 L)
    (((s1 t).mul (s3 t)).add ((s2 t).mul (s4 t))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx s hs => by
      apply hC (s, x)
      exact ⟨Metric.ball_subset_closedBall hs, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ s _ => by
      have := (((h.htt s x).pow 2).add ((h.hxt s x).pow 2)).div_const 2
      convert this using 1; push_cast; ring)
  exact this.2

/-- **Conservation of wave energy** with fixed ends: `E'(t) = 0`. -/
theorem energy_conserved (h : Solution L ut ux utt uxt uxx) (t : ℝ) :
    HasDerivAt (E L ut ux) 0 t := by
  convert hasDerivAt_E h t using 1
  have s1 : Continuous (ut t) := h.cut.comp (Continuous.Prod.mk t)
  have s2 : Continuous (ux t) := h.cux.comp (Continuous.Prod.mk t)
  have s4 : Continuous (uxt t) := h.cuxt.comp (Continuous.Prod.mk t)
  have s5 : Continuous (uxx t) := by
    have : uxx t = utt t := funext fun x => (h.wave t x).symm
    rw [this]; exact h.cutt.comp (Continuous.Prod.mk t)
  have ibp := integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => h.htx t x) (fun x _ => h.hxx t x)
    (s4.intervalIntegrable 0 L) (s5.intervalIntegrable 0 L)
  rw [h.left, h.right, zero_mul, zero_mul, sub_zero, zero_sub] at ibp
  have e : (∫ x in (0:ℝ)..L, ut t x * utt t x + ux t x * uxt t x) =
      (∫ x in (0:ℝ)..L, ut t x * uxx t x) + ∫ x in (0:ℝ)..L, uxt t x * ux t x := by
    rw [← intervalIntegral.integral_add ((s1.mul s5).intervalIntegrable 0 L)
      ((s4.mul s2).intervalIntegrable 0 L)]
    congr 1; ext x; rw [h.wave]; ring
  rw [e, ibp]; ring

/-- The wave energy is constant in time. -/
theorem energy_const (h : Solution L ut ux utt uxt uxx) (t : ℝ) : E L ut ux t = E L ut ux 0 :=
  is_const_of_deriv_eq_zero (fun s => (energy_conserved h s).differentiableAt)
    (fun s => (energy_conserved h s).deriv) t 0

end FormalPhys.WavePDE
