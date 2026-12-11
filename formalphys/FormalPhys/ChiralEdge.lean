import Mathlib

/-!
# Chiral edge modes at a mass domain wall (Jackiw–Rebbi)

Near a gap closing, a 2-D Chern insulator such as QWZ is described by the massive Dirac
Hamiltonian

  `H = −i σ_x ∂_x + k_y σ_y + m(x) σ_z`

(with `x` normal to the edge and `k_y` the momentum along it). Across an interface the
mass `m(x)` changes sign, and the Chern number jumps by one (`QWZChern.lean`).

* `edge_state`: for any mass profile with antiderivative `M` (`M' = m`), the spinor
  `ψ(x) = e^{−M(x)} (1, i)` satisfies `Hψ = k_y ψ` for every `k_y`. The edge band
  `E(k_y) = k_y` has group velocity `+1`: the mode is **chiral**, it moves in one direction only;
* `edge_state_opposite`: the spinor `e^{+M(x)} (1, −i)` has `E = −k_y`, the opposite
  chirality. Only one of the two is normalizable at a given wall;
* `kink_profile`, `kink_decay`: for the smooth kink `m(x) = m₀ tanh x` (`m₀ > 0`),
  `e^{−M} = (cosh x)^{−m₀}` and `0 < (cosh x)^{−m₀} ≤ 2^{m₀} e^{−m₀|x|}`, so the
  `E = k_y` mode is exponentially localized at the wall.
-/

open Complex

namespace FormalPhys.ChiralEdge

/-- The action of `H` on a spinor `(ψ₁, ψ₂)` with derivatives `(ψ₁', ψ₂')`:
`σ_x = [[0,1],[1,0]]`, `σ_y = [[0,−i],[i,0]]`, `σ_z = diag(1,−1)`. -/
def Hψ (k m : ℝ) (ψ₁ ψ₂ ψ₁' ψ₂' : ℂ) : ℂ × ℂ :=
  (-I * ψ₂' + k * (-I * ψ₂) + m * ψ₁, -I * ψ₁' + k * (I * ψ₁) - m * ψ₂)

/-- **The chiral edge state** `e^{−M}(1, i)` with energy `E = k_y`. -/
theorem edge_state (m M : ℝ → ℝ) (hM : ∀ x, HasDerivAt M (m x) x) (k x : ℝ) :
    let f := fun x : ℝ => (Real.exp (-M x) : ℂ)
    HasDerivAt f (-(m x) * f x) x ∧
    Hψ k (m x) (f x) (I * f x) (-(m x) * f x) (I * (-(m x) * f x)) = (k * f x, k * (I * f x)) := by
  intro f
  constructor
  · have h := ((hM x).neg.exp).ofReal_comp
    convert h using 1
    simp only [f]; push_cast; ring
  · simp only [Hψ, Prod.mk.injEq]
    constructor <;> ring_nf <;> rw [I_sq] <;> ring

/-- The opposite chirality `e^{+M}(1, −i)` has `E = −k_y`. -/
theorem edge_state_opposite (m M : ℝ → ℝ) (hM : ∀ x, HasDerivAt M (m x) x) (k x : ℝ) :
    let f := fun x : ℝ => (Real.exp (M x) : ℂ)
    HasDerivAt f (m x * f x) x ∧
    Hψ k (m x) (f x) (-I * f x) (m x * f x) (-I * (m x * f x)) =
      (-k * f x, -k * (-I * f x)) := by
  intro f
  constructor
  · have h := ((hM x).exp).ofReal_comp
    convert h using 1
    simp only [f]; push_cast; ring
  · simp only [Hψ, Prod.mk.injEq]
    constructor <;> ring_nf <;> rw [I_sq] <;> ring

/-- For the kink `m = m₀ tanh x`, the antiderivative is `M = m₀ log cosh x`, and
`e^{−M} = (cosh x)^{−m₀}`. -/
theorem kink_profile (m₀ x : ℝ) :
    HasDerivAt (fun x => m₀ * Real.log (Real.cosh x)) (m₀ * Real.tanh x) x ∧
    Real.exp (-(m₀ * Real.log (Real.cosh x))) = Real.cosh x ^ (-m₀) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  constructor
  · have := ((Real.hasDerivAt_cosh x).log hc.ne').const_mul m₀
    convert this using 1
    rw [Real.tanh_eq_sinh_div_cosh]
  · rw [Real.rpow_def_of_pos hc]; ring_nf

/-- **Localization:** `0 < (cosh x)^{−m₀} ≤ 2^{m₀} e^{−m₀|x|}` for `m₀ > 0`. -/
theorem kink_decay (m₀ x : ℝ) (hm : 0 < m₀) :
    0 < Real.cosh x ^ (-m₀) ∧ Real.cosh x ^ (-m₀) ≤ 2 ^ m₀ * Real.exp (-(m₀ * |x|)) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  refine ⟨Real.rpow_pos_of_pos hc _, ?_⟩
  -- `cosh x ≥ e^{|x|}/2`
  have hlow : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|x|)
    linarith
  have hpos : 0 < Real.exp |x| / 2 := by positivity
  calc Real.cosh x ^ (-m₀) ≤ (Real.exp |x| / 2) ^ (-m₀) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
    _ = 2 ^ m₀ * Real.exp (-(m₀ * |x|)) := by
        rw [Real.div_rpow (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (Real.exp_pos _).le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.exp_mul, Real.exp_neg, mul_comm |x| m₀]
        field_simp

end FormalPhys.ChiralEdge
