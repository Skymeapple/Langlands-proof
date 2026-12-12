import Mathlib

/-!
# Action–angle variables (the Arnold–Liouville picture for oscillators)

For the oscillator `H = p²/2 + ω²q²/2` the action–angle map

  `q = √(2I/ω) sin θ`,  `p = √(2Iω) cos θ`  (`I > 0`)

* is canonical: its Jacobian determinant `∂(q,p)/∂(θ,I)` is `1` (`canonical`), so it
  preserves `dq ∧ dp = dθ ∧ dI`;
* turns the Hamiltonian into `H = ωI` (`hamiltonian`);
* linearises the flow: `θ = θ₀ + ωt`, `I = const` solves Hamilton's equations
  `q' = p`, `p' = −ω²q` (`linear_flow`);
* for `n` uncoupled oscillators the actions `I_k = H_k/ω_k` are `n` conserved quantities in
  involution (`actions_involution`), whose common level sets are the invariant tori
  `θ ∈ 𝕋ⁿ` swept by the linear flow; the period of each angle is `2π/ω_k` (`period`).
-/

open Real

namespace FormalPhys.ActionAngle

variable (ω : ℝ)

noncomputable def q (θ I : ℝ) : ℝ := Real.sqrt (2 * I / ω) * sin θ
noncomputable def p (θ I : ℝ) : ℝ := Real.sqrt (2 * I * ω) * cos θ

variable {ω}

lemma sqrt_prod (hω : 0 < ω) (I : ℝ) (hI : 0 < I) :
    Real.sqrt (2 * I / ω) * Real.sqrt (2 * I * ω) = 2 * I := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [show 2 * I / ω * (2 * I * ω) = (2 * I) ^ 2 by field_simp; ring]
  exact Real.sqrt_sq (by positivity)

/-- **The action–angle map is canonical:** `∂(q,p)/∂(θ,I)` has determinant `1`. -/
theorem canonical (hω : 0 < ω) (θ I : ℝ) (hI : 0 < I) :
    HasDerivAt (fun θ => q ω θ I) (Real.sqrt (2 * I / ω) * cos θ) θ ∧
    HasDerivAt (fun θ => p ω θ I) (-(Real.sqrt (2 * I * ω) * sin θ)) θ ∧
    HasDerivAt (fun I => q ω θ I) (Real.sqrt (2 * I / ω) / (2 * I) * sin θ) I ∧
    HasDerivAt (fun I => p ω θ I) (Real.sqrt (2 * I * ω) / (2 * I) * cos θ) I ∧
    Real.sqrt (2 * I / ω) * cos θ * (Real.sqrt (2 * I * ω) / (2 * I) * cos θ)
      - Real.sqrt (2 * I / ω) / (2 * I) * sin θ * (-(Real.sqrt (2 * I * ω) * sin θ)) = 1 := by
  have hs : ∀ c : ℝ, 0 < c → HasDerivAt (fun I => Real.sqrt (2 * I * c))
      (Real.sqrt (2 * I * c) / (2 * I)) I := by
    intro c hc
    have h0 : 2 * I * c ≠ 0 := by positivity
    have h1 : HasDerivAt (fun I => 2 * I * c) (2 * c) I := by
      simpa using ((hasDerivAt_id I).const_mul 2).mul_const c
    have := h1.sqrt h0
    convert this using 1
    have hpos : 0 < Real.sqrt (2 * I * c) := Real.sqrt_pos.mpr (by positivity)
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * I * c by positivity)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [show Real.sqrt (2 * I * c) * (2 * Real.sqrt (2 * I * c)) = 2 * Real.sqrt (2 * I * c) ^ 2 by ring,
      hsq]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_sin θ).const_mul _
  · convert (hasDerivAt_cos θ).const_mul (Real.sqrt (2 * I * ω)) using 1; ring
  · have := (hs ω⁻¹ (inv_pos.mpr hω)).mul_const (sin θ)
    simp only [← div_eq_mul_inv] at this
    exact this
  · exact (hs ω hω).mul_const (cos θ)
  · have h := sqrt_prod hω I hI
    have : Real.sqrt (2 * I / ω) * cos θ * (Real.sqrt (2 * I * ω) / (2 * I) * cos θ)
        - Real.sqrt (2 * I / ω) / (2 * I) * sin θ * (-(Real.sqrt (2 * I * ω) * sin θ))
        = (Real.sqrt (2 * I / ω) * Real.sqrt (2 * I * ω)) / (2 * I) * (sin θ ^ 2 + cos θ ^ 2) := by
      ring
    rw [this, h, sin_sq_add_cos_sq]; field_simp

/-- **`H = ωI`** in action–angle variables. -/
theorem hamiltonian (hω : 0 < ω) (θ I : ℝ) (hI : 0 ≤ I) :
    p ω θ I ^ 2 / 2 + ω ^ 2 * q ω θ I ^ 2 / 2 = ω * I := by
  simp only [q, p, mul_pow, Real.sq_sqrt (show 0 ≤ 2 * I * ω by positivity),
    Real.sq_sqrt (show 0 ≤ 2 * I / ω by positivity)]
  field_simp
  linear_combination (4 * I * ω ^ 2) * sin_sq_add_cos_sq θ

/-- **The flow is linear in the angle:** `θ = θ₀ + ωt` at fixed `I` solves `q' = p`,
`p' = −ω²q`. -/
theorem linear_flow (hω : 0 < ω) (θ₀ I t : ℝ) (hI : 0 ≤ I) :
    HasDerivAt (fun t => q ω (θ₀ + ω * t) I) (p ω (θ₀ + ω * t) I) t ∧
    HasDerivAt (fun t => p ω (θ₀ + ω * t) I) (-ω ^ 2 * q ω (θ₀ + ω * t) I) t := by
  have hθ : HasDerivAt (fun t => θ₀ + ω * t) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).const_add θ₀
  have hq : Real.sqrt (2 * I / ω) * ω = Real.sqrt (2 * I * ω) := by
    rw [show 2 * I * ω = 2 * I / ω * ω ^ 2 by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hω.le]
  constructor
  · convert ((hasDerivAt_sin _).comp t hθ).const_mul (Real.sqrt (2 * I / ω)) using 1
    simp only [p]; rw [← hq]; ring
  · convert ((hasDerivAt_cos _).comp t hθ).const_mul (Real.sqrt (2 * I * ω)) using 1
    simp only [q]; rw [← hq]; ring

/-- The action of oscillator `k` as a function of its own phase-space point. -/
noncomputable def action (ωk qk pk : ℝ) : ℝ := (pk ^ 2 / 2 + ωk ^ 2 * qk ^ 2 / 2) / ωk

/-- **Actions in involution:** for `n` uncoupled oscillators the canonical Poisson bracket
`{I_j, I_k} = Σ_l (∂_{q_l} I_j ∂_{p_l} I_k − ∂_{p_l} I_j ∂_{q_l} I_k)` vanishes, since `I_j`
depends only on `(q_j, p_j)`. Here `dq k l`, `dp k l` are the partial derivatives
`∂I_k/∂q_l = δ_kl ω_k q_k`, `∂I_k/∂p_l = δ_kl p_k/ω_k`. -/
theorem actions_involution {n : ℕ} (ωs qs ps : Fin n → ℝ) (j k : Fin n) :
    let dq := fun (a l : Fin n) => if a = l then ωs a * qs a else 0
    let dp := fun (a l : Fin n) => if a = l then ps a / ωs a else 0
    ∑ l, (dq j l * dp k l - dp j l * dq k l) = 0 := by
  intro dq dp
  by_cases h : j = k
  · subst h
    apply Finset.sum_eq_zero; intro l _
    simp only [dq, dp]; split_ifs <;> ring
  · apply Finset.sum_eq_zero; intro l _
    simp only [dq, dp]
    split_ifs with h1 h2 <;> first | (exfalso; exact h (h1.trans h2.symm)) | ring

/-- The partial derivatives used above are those of `action`. -/
theorem action_partials (ωk qk pk : ℝ) (hω : ωk ≠ 0) :
    HasDerivAt (fun q => action ωk q pk) (ωk * qk) qk ∧
    HasDerivAt (fun p => action ωk qk p) (pk / ωk) pk := by
  constructor
  · have := (((hasDerivAt_pow 2 qk).const_mul (ωk ^ 2 / 2)).const_add (pk ^ 2 / 2)).div_const ωk
    convert this using 1
    · funext x; simp only [action]; ring
    · push_cast; field_simp; ring
  · have := (((hasDerivAt_pow 2 pk).div_const 2).add_const (ωk ^ 2 * qk ^ 2 / 2)).div_const ωk
    convert this using 1
    push_cast; field_simp

/-- The angle advances by `2π` in the period `T = 2π/ω`. -/
theorem period (hω : 0 < ω) (θ₀ I : ℝ) :
    q ω (θ₀ + ω * (2 * π / ω)) I = q ω θ₀ I ∧ p ω (θ₀ + ω * (2 * π / ω)) I = p ω θ₀ I := by
  have : θ₀ + ω * (2 * π / ω) = θ₀ + 2 * π := by field_simp
  simp [q, p, this, sin_add_two_pi, cos_add_two_pi]

end FormalPhys.ActionAngle
