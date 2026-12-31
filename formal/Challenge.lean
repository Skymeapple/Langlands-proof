import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Modularity of the elliptic curve 11a3, stated elementarily

`E : y² + y = x³ − x²` is the elliptic curve of smallest conductor (11).
`f = q ∏_{k ≥ 1} (1 − q^k)² (1 − q^{11k})² = Σ a(n) qⁿ` is the unique normalised cusp form of
weight 2 and level 11.  Eichler (1954) proved that for every prime `p`

    p + 1 − #E(𝔽_p) = a(p).

This is the first instance of the Langlands correspondence beyond class field theory:
a count of solutions modulo `p` equals a Fourier coefficient.
-/

namespace Modularity11a

open PowerSeries

/-- Number of solutions of `y² + y = x³ − x²` in `ZMod p`, plus one for the point at infinity.
For `p = 11` the curve is singular and the singular point is counted once. -/
noncomputable def pointCount (p : ℕ) : ℕ :=
  Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 + P.2 = P.1 ^ 3 - P.1 ^ 2} + 1

/-- `q ∏_{k=1}^{m} (1 − q^k)² (1 − q^{11k})²` as a power series over `ℤ`. -/
noncomputable def etaProduct (m : ℕ) : ℤ⟦X⟧ :=
  X * ∏ k ∈ Finset.Icc 1 m, ((1 - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2)

/-- `a n` is the coefficient of `qⁿ` in the infinite product.  The factors with `k > n` do not
change that coefficient, so the product is cut off at `m = n`
(`Tests.a_eq_coeff_of_le` proves that any larger cut-off gives the same value). -/
noncomputable def a (n : ℕ) : ℤ := coeff n (etaProduct n)

/-- Eichler's theorem for the curve 11a3. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) + 1 - (pointCount p : ℤ) = a p

/-- The same statement for primes up to `N`. -/
def StatementUpTo (N : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ N → p.Prime → (p : ℤ) + 1 - (pointCount p : ℤ) = a p

theorem main : Statement := by
  sorry

end Modularity11a
