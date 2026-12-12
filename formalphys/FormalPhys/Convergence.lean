import Mathlib
import FormalPhys.Integrators

/-!
# Numerical analysis: convergence of a consistent, stable scheme

Forward Euler for `y' = −k y` on `[0, T]` with `n` steps (`h = T/n`) gives
`yₙ = (1 − kT/n)ⁿ y₀`. It is *consistent* (one-step error `O(h²)`) and *stable*
(`decay_stable`, for `0 ≤ hk ≤ 2`). In line with the Lax equivalence principle
(consistency + stability ⇒ convergence), we prove that the numerical solution converges
to the exact solution `e^{−kT} y₀` as `n → ∞`, using the same `decayStep` the simulators run.
-/

open Filter Topology

namespace FormalPhys

/-- **Convergence**: `n` Euler steps of size `T/n` converge to the exact solution. -/
theorem euler_converges (k T y₀ : ℝ) :
    Tendsto (fun n : ℕ => (decayStep (T / n) k)^[n] y₀) atTop
      (𝓝 (Real.exp (-k * T) * y₀)) := by
  have h := (tendsto_one_plus_div_pow_exp (-k * T)).mul_const y₀
  refine h.congr (fun n => ?_)
  rw [decay_iter]
  congr 2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · field_simp; ring

/-- **Consistency**: the one-step error against the exact flow is second order,
`|e^{−kh} − (1 − kh)| ≤ (kh)²` for `|kh| ≤ 1`. -/
theorem euler_consistent (k h : ℝ) (hkh : |k * h| ≤ 1) :
    |Real.exp (-(k * h)) - (1 - k * h)| ≤ (k * h) ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := -(k * h)) (by rwa [abs_neg])
  rw [neg_sq] at this
  calc |Real.exp (-(k * h)) - (1 - k * h)| = |Real.exp (-(k * h)) - 1 - -(k * h)| := by
        ring_nf
    _ ≤ (k * h) ^ 2 := this

end FormalPhys
