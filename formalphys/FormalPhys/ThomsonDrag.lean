import Mathlib

/-!
# Photon–baryon momentum exchange with a time-dependent opacity

The Thomson-drag part of the coupled photon–baryon Boltzmann system: with opacity
`τ̇(η) ≥ 0` (any time dependence, e.g. through recombination) and baryon loading `R`,
`v_γ' = τ̇ (v_b − v_γ)`, `R v_b' = τ̇ (v_γ − v_b)`.
Let `T` be an antiderivative of `τ̇` (the optical depth).

* `momentum_conserved`: the total momentum `v_γ + R v_b` is constant;
* `slip_solution`: the slip `Δ = v_γ − v_b` is `Δ(η) = Δ(0) e^{−(1+1/R)(T(η) − T(0))}`;
* `tight_coupling`: as the optical depth grows, `Δ → 0` and both velocities tend to the
  common bulk velocity `(v_γ + R v_b)/(1 + R)`;
* `velocities`: the explicit solution `v_γ = (P + RΔ)/(1+R)`, `v_b = (P − Δ)/(1+R)`.
-/

open Filter Topology Real

namespace FormalPhys.ThomsonDrag

variable {R : ℝ} {τd T vγ vb : ℝ → ℝ}

/-- The hypotheses: the drag equations and an optical depth `T' = τ̇`. -/
structure Drag (R : ℝ) (τd T vγ vb : ℝ → ℝ) : Prop where
  hR : 0 < R
  hT : ∀ η, HasDerivAt T (τd η) η
  hγ : ∀ η, HasDerivAt vγ (τd η * (vb η - vγ η)) η
  hb : ∀ η, HasDerivAt vb (τd η * (vγ η - vb η) / R) η

/-- **Total momentum is conserved**. -/
theorem momentum_conserved (h : Drag R τd T vγ vb) (η : ℝ) :
    vγ η + R * vb η = vγ 0 + R * vb 0 := by
  have hd : ∀ x, HasDerivAt (fun x => vγ x + R * vb x) 0 x := fun x => by
    have := (h.hγ x).add ((h.hb x).const_mul R)
    convert this using 1; field_simp [h.hR.ne']; ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) η 0

/-- **The slip decays with the optical depth**. -/
theorem slip_solution (h : Drag R τd T vγ vb) (η : ℝ) :
    vγ η - vb η = (vγ 0 - vb 0) * exp (-(1 + 1 / R) * (T η - T 0)) := by
  set c := 1 + 1 / R
  have hd : ∀ x, HasDerivAt (fun x => (vγ x - vb x) * exp (c * (T x - T 0))) 0 x := fun x => by
    have hE : HasDerivAt (fun x => exp (c * (T x - T 0))) (exp (c * (T x - T 0)) * (c * τd x)) x :=
      (((h.hT x).sub_const (T 0)).const_mul c).exp
    have := ((h.hγ x).sub (h.hb x)).mul hE
    convert this using 1
    simp only [c]; field_simp [h.hR.ne']; ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) η 0
  simp only [sub_self, mul_zero, exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← exp_add]
  simp

/-- The explicit velocities in terms of momentum and slip. -/
theorem velocities (h : Drag R τd T vγ vb) (η : ℝ) :
    vγ η = ((vγ 0 + R * vb 0) + R * (vγ η - vb η)) / (1 + R) ∧
      vb η = ((vγ 0 + R * vb 0) - (vγ η - vb η)) / (1 + R) := by
  have hP := momentum_conserved h η
  have h1 : (1 + R) ≠ 0 := by linarith [h.hR]
  constructor <;> field_simp <;> linarith

/-- **Tight coupling**: when the optical depth diverges, both fluids move with the
common velocity `P/(1+R)`. -/
theorem tight_coupling (h : Drag R τd T vγ vb) (hT : Tendsto T atTop atTop) :
    Tendsto (fun η => vγ η - vb η) atTop (𝓝 0) ∧
      Tendsto vγ atTop (𝓝 ((vγ 0 + R * vb 0) / (1 + R))) ∧
      Tendsto vb atTop (𝓝 ((vγ 0 + R * vb 0) / (1 + R))) := by
  have hc : 0 < 1 + 1 / R := by have := h.hR; positivity
  have hexp : Tendsto (fun η => exp (-(1 + 1 / R) * (T η - T 0))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have : Tendsto (fun η => T η - T 0) atTop atTop := tendsto_atTop_add_const_right _ _ hT
    have h2 : Tendsto (fun η => (1 + 1 / R) * (T η - T 0)) atTop atTop :=
      this.const_mul_atTop hc
    exact (tendsto_neg_atTop_atBot.comp h2).congr (fun η => by simp only [Function.comp]; ring)
  have hΔ : Tendsto (fun η => vγ η - vb η) atTop (𝓝 0) := by
    have := hexp.const_mul (vγ 0 - vb 0)
    rw [mul_zero] at this
    exact this.congr (fun η => (slip_solution h η).symm)
  refine ⟨hΔ, ?_, ?_⟩
  · have := (tendsto_const_nhds (x := vγ 0 + R * vb 0)).add (hΔ.const_mul R)
    have := this.div_const (1 + R)
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun η => ((velocities h η).1).symm)
  · have := (tendsto_const_nhds (x := vγ 0 + R * vb 0)).sub hΔ
    have := this.div_const (1 + R)
    simp only [sub_zero] at this
    exact this.congr (fun η => ((velocities h η).2).symm)

end FormalPhys.ThomsonDrag
