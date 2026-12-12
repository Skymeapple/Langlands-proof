/-
Waves, beams, circuits and thermodynamics.
-/
import Mathlib

open Real intervalIntegral

noncomputable section

namespace FormalPhys

/-! ## Waves: d'Alembert -/

section Wave
variable (c : ℝ) (f f' f'' g g' g'' : ℝ → ℝ)
  (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, HasDerivAt f' (f'' s) s)
  (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : ∀ s, HasDerivAt g' (g'' s) s)
include hf hf' hg hg'

/-- u(x,t) = f(x − ct) + g(x + ct) solves u_tt = c² u_xx: the time and space
derivatives below are its first and second derivatives, and the last equation is the
wave equation. -/
theorem dalembert (x t : ℝ) :
    HasDerivAt (fun t => f (x - c * t) + g (x + c * t)) (-c * f' (x - c * t) + c * g' (x + c * t)) t ∧
    HasDerivAt (fun t => -c * f' (x - c * t) + c * g' (x + c * t))
      (c ^ 2 * (f'' (x - c * t) + g'' (x + c * t))) t ∧
    HasDerivAt (fun x => f (x - c * t) + g (x + c * t)) (f' (x - c * t) + g' (x + c * t)) x ∧
    HasDerivAt (fun x => f' (x - c * t) + g' (x + c * t)) (f'' (x - c * t) + g'' (x + c * t)) x := by
  have dm : HasDerivAt (fun t => x - c * t) (-c) t := by
    have := ((hasDerivAt_id t).const_mul c).const_sub x; convert this using 1; simp
  have dp : HasDerivAt (fun t => x + c * t) c t := by
    have := ((hasDerivAt_id t).const_mul c).const_add x; convert this using 1; simp
  have xm : HasDerivAt (fun x => x - c * t) 1 x := (hasDerivAt_id x).sub_const _
  have xp : HasDerivAt (fun x => x + c * t) 1 x := (hasDerivAt_id x).add_const _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ((hf _).comp t dm).add ((hg _).comp t dp)
    convert this using 1; ring
  · have := (((hf' _).comp t dm).const_mul (-c)).add (((hg' _).comp t dp).const_mul c)
    convert this using 1; ring
  · have := ((hf _).comp x xm).add ((hg _).comp x xp)
    convert this using 1; ring
  · have := ((hf' _).comp x xm).add ((hg' _).comp x xp)
    convert this using 1; ring

end Wave

/-! ## Euler–Bernoulli cantilever -/

/-- Deflection of a cantilever of length L and stiffness EI under a tip load P. -/
def cantilever (P L EI x : ℝ) : ℝ := P * x ^ 2 * (3 * L - x) / (6 * EI)

/-- It is clamped (w = w' = 0 at the root), its bending moment EI w'' equals the
load moment P(L − x), and the tip deflects by PL³/(3EI), so the tip stiffness is
3EI/L³ (the `c₂ = 3` of FormalGen's sunflower–bamboo test). -/
theorem cantilever_solution (P L EI : ℝ) (hEI : EI ≠ 0) (x : ℝ) :
    cantilever P L EI 0 = 0 ∧
    HasDerivAt (cantilever P L EI) (P * x * (2 * L - x) / (2 * EI)) x ∧
    HasDerivAt (fun x => P * x * (2 * L - x) / (2 * EI)) (P * (L - x) / EI) x ∧
    cantilever P L EI L = P * L ^ 3 / (3 * EI) := by
  refine ⟨by simp [cantilever], ?_, ?_, ?_⟩
  · have := ((((hasDerivAt_pow 2 x).const_mul P).mul ((hasDerivAt_id x).const_sub (3 * L))).div_const (6 * EI))
    convert this using 1
    simp; field_simp; ring
  · have := ((((hasDerivAt_id x).const_mul P).mul ((hasDerivAt_id x).const_sub (2 * L))).div_const (2 * EI))
    convert this using 1
    simp; field_simp; ring
  · simp [cantilever]; field_simp; ring

/-! ## Circuits -/

/-- An RC circuit discharges as q(t) = q₀ e^{−t/(RC)}, which satisfies R q' + q/C = 0. -/
theorem rc_discharge (R C q0 t : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) :
    ∃ i, HasDerivAt (fun t => q0 * exp (-t / (R * C))) i t ∧
      R * i + q0 * exp (-t / (R * C)) / C = 0 := by
  refine ⟨_, ((((hasDerivAt_id t).neg).div_const (R * C)).exp).const_mul q0, ?_⟩
  field_simp
  ring

/-- In a series RLC circuit (L i' = −R i − q/C, q' = i) the stored energy
L i²/2 + q²/(2C) decreases at the rate R i² (Joule heating). -/
theorem rlc_energy (Lc R C : ℝ) (q i : ℝ → ℝ) (t : ℝ) (hL : Lc ≠ 0) (hC : C ≠ 0)
    (hq : HasDerivAt q (i t) t) (hi : HasDerivAt i ((-R * i t - q t / C) / Lc) t) :
    HasDerivAt (fun t => Lc * i t ^ 2 / 2 + q t ^ 2 / (2 * C)) (-R * i t ^ 2) t := by
  have := (((hi.pow 2).const_mul Lc).div_const 2).add ((hq.pow 2).div_const (2 * C))
  convert this using 1
  field_simp
  ring

/-! ## Thermodynamics -/

/-- Work done by n mol of ideal gas expanding isothermally from V₁ to V₂:
∫ p dV = ∫ nRT/V dV = nRT ln(V₂/V₁). -/
theorem isothermal_work (n Rg T V1 V2 : ℝ) (h1 : 0 < V1) (h2 : 0 < V2) :
    ∫ V in V1..V2, n * Rg * T / V = n * Rg * T * Real.log (V2 / V1) := by
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1 h2, div_eq_mul_inv]

/-- Carnot efficiency 1 − T_c/T_h lies in [0, 1) for 0 < T_c ≤ T_h, and is 0 only
without a temperature difference. -/
theorem carnot_bounds (Tc Th : ℝ) (hc : 0 < Tc) (hch : Tc ≤ Th) :
    0 ≤ 1 - Tc / Th ∧ 1 - Tc / Th < 1 ∧ (1 - Tc / Th = 0 ↔ Tc = Th) := by
  have hh : 0 < Th := lt_of_lt_of_le hc hch
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one hh]; exact hch
  · have : 0 < Tc / Th := div_pos hc hh
    linarith
  · rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hh.ne']

/-- Entropy produced by an isothermal expansion is positive: ΔS = nR ln(V₂/V₁) > 0
for V₂ > V₁. -/
theorem isothermal_entropy (n Rg V1 V2 : ℝ) (hn : 0 < n * Rg) (h1 : 0 < V1) (h : V1 < V2) :
    0 < n * Rg * Real.log (V2 / V1) :=
  mul_pos hn (Real.log_pos ((one_lt_div h1).mpr h))

end FormalPhys

end
