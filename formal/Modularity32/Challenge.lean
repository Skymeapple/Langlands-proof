import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Modularity of the elliptic curve `y² = x³ − x`, stated elementarily

`E : y² = x³ − x` has conductor 32 and complex multiplication by `ℤ[i]`.
`f = q ∏_{k ≥ 1} (1 − q^{4k})² (1 − q^{8k})² = Σ a(n) qⁿ` is the unique normalised cusp form of
weight 2 and level 32.  For every prime `p`,

    p + 1 − #E(𝔽_p) = a(p).
-/

namespace Modularity32

open PowerSeries

/-- Number of solutions of `y² = x³ − x` in `ZMod p`, plus one for the point at infinity.
For `p = 2` the curve is singular and the singular point is counted once. -/
noncomputable def pointCount (p : ℕ) : ℕ :=
  Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 - P.1} + 1

/-- `q ∏_{k=1}^{m} (1 − q^{4k})² (1 − q^{8k})²` as a power series over `ℤ`. -/
noncomputable def etaProduct (m : ℕ) : ℤ⟦X⟧ :=
  X * ∏ k ∈ Finset.Icc 1 m, ((1 - X ^ (4 * k)) ^ 2 * (1 - X ^ (8 * k)) ^ 2)

/-- `a n` is the coefficient of `qⁿ` in the infinite product.  The factors with `k > n` do not
change that coefficient, so the product is cut off at `m = n`. -/
noncomputable def a (n : ℕ) : ℤ := coeff n (etaProduct n)

/-- Modularity of `y² = x³ − x`: the point counts are the Fourier coefficients. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) + 1 - (pointCount p : ℤ) = a p

end Modularity32
