import Mathlib

/-!
# Spin–orbit coupling: the `L·S` spectrum behind fine structure

Operators on **any** complex vector space (any representation): orbital angular momentum
`L₁, L₂, L₃` and spin `S₁, S₂, S₃`, with orbital and spin components commuting. With total
angular momentum `Jᵢ = Lᵢ + Sᵢ`:

* `J² = L² + S² + 2 L·S` (`J_sq`);
* on a joint eigenvector with `J² = j(j+1)`, `L² = l(l+1)`, `S² = s(s+1)`:
  `L·S = ½[j(j+1) − l(l+1) − s(s+1)]` (`LS_eigen`);
* for an electron (`s = ½`) the two levels `j = l ± ½` have `L·S = l/2` and `−(l+1)/2`
  (`LS_j_plus`, `LS_j_minus`), split by `(2l+1)/2` — the fine-structure doublets
  (e.g. the sodium D lines, `l = 1`).
-/

open BigOperators

namespace FormalPhys.SpinOrbit

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "End" => Module.End ℂ V

def sq3 (A : Fin 3 → End) : End := ∑ i, A i * A i
def dot (A B : Fin 3 → End) : End := ∑ i, A i * B i

/-- `J² = L² + S² + 2 L·S` when orbital and spin components commute. -/
theorem J_sq (L S : Fin 3 → End) (hc : ∀ i j, Commute (L i) (S j)) :
    sq3 (fun i => L i + S i) = sq3 L + sq3 S + (2 : ℂ) • dot L S := by
  simp only [sq3, dot, add_mul, mul_add, Finset.sum_add_distrib, Finset.smul_sum, two_smul]
  have : ∀ i, S i * L i = L i * S i := fun i => ((hc i i).eq).symm
  simp only [this]
  abel

/-- **`L·S` eigenvalue** on a joint eigenvector. -/
theorem LS_eigen (L S : Fin 3 → End) (hc : ∀ i j, Commute (L i) (S j)) (v : V) (j l s : ℂ)
    (hJ : sq3 (fun i => L i + S i) v = (j * (j + 1)) • v) (hL : sq3 L v = (l * (l + 1)) • v)
    (hS : sq3 S v = (s * (s + 1)) • v) :
    dot L S v = ((j * (j + 1) - l * (l + 1) - s * (s + 1)) / 2) • v := by
  rw [J_sq L S hc] at hJ
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hL, hS] at hJ
  have h2 : (2 : ℂ) • dot L S v = (j * (j + 1) - l * (l + 1) - s * (s + 1)) • v := by
    rw [sub_smul, sub_smul, ← hJ]; abel
  have := congrArg (fun w => (1 / 2 : ℂ) • w) h2
  simp only [smul_smul] at this
  rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
  rw [this]; congr 1; ring

/-- `j = l + ½`: `L·S = l/2`. -/
theorem LS_j_plus (l : ℂ) :
    ((l + 1/2) * (l + 1/2 + 1) - l * (l + 1) - 1/2 * (1/2 + 1)) / 2 = l / 2 := by ring

/-- `j = l − ½`: `L·S = −(l+1)/2`. -/
theorem LS_j_minus (l : ℂ) :
    ((l - 1/2) * (l - 1/2 + 1) - l * (l + 1) - 1/2 * (1/2 + 1)) / 2 = -(l + 1) / 2 := by ring

/-- The fine-structure doublet splitting is `(2l+1)/2` in units of the coupling constant. -/
theorem doublet_splitting (l : ℂ) : l / 2 - (-(l + 1) / 2) = (2 * l + 1) / 2 := by ring

end FormalPhys.SpinOrbit
