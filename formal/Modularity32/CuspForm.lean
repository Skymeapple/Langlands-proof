import Modularity32.EtaChar
import Modularity32.Cusps
import Modularity32.QExp
import Modularity32.Main

/-!
# `η(4z)² η(8z)²` is a cusp form of weight 2 and level 32, and its q-expansion is `Σ a(n) qⁿ`

`CuspForm`, `Gamma0`, `qExpansion` and `η` are Mathlib's.
-/

namespace Modularity32

open UpperHalfPlane ModularForm MatrixGroups

/-- `η(4z)² η(8z)²` as a cusp form of weight 2 for `Γ₀(32)`. -/
noncomputable def cuspForm :
    CuspForm (CongruenceSubgroup.Gamma0 32 : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := fFun
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    exact fFun_slash_of_mem_Gamma0 γ hγ
  holo' := fFun_mdifferentiable
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    exact fFun_slash_isZeroAtImInfty γ

/-- The underlying function. -/
theorem cuspForm_apply (z : ℍ) : cuspForm z = η (4 * (z : ℂ)) ^ 2 * η (8 * (z : ℂ)) ^ 2 := rfl

/-- Its q-expansion coefficients are the `a n` of `Challenge.lean`. -/
theorem qExpansion_cuspForm_coeff (n : ℕ) : (qExpansion 1 cuspForm).coeff n = (a n : ℂ) :=
  qExpansion_fFun_coeff n

/-- Modularity of `y² = x³ − x`: for every prime `p`, `p + 1 − #E(𝔽_p)` is the `p`-th
q-expansion coefficient of a weight 2 cusp form of level 32. -/
theorem modularity (p : ℕ) (hp : p.Prime) :
    (qExpansion 1 cuspForm).coeff p = ((p : ℤ) + 1 - (pointCount p : ℤ) : ℤ) := by
  rw [qExpansion_cuspForm_coeff, main p hp]

end Modularity32
