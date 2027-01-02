import Mathlib
import Modularity32.Challenge

/-!
# The function `η(4z)² η(8z)²`

`η` is Mathlib's Dedekind eta function `ModularForm.eta`.
-/

namespace Modularity32

open UpperHalfPlane ModularForm

/-- `f(z) = η(4z)² η(8z)²` on the upper half-plane. -/
noncomputable def fFun (z : ℍ) : ℂ := η (4 * (z : ℂ)) ^ 2 * η (8 * (z : ℂ)) ^ 2

end Modularity32
