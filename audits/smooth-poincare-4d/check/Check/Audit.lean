import Mathlib.Geometry.Manifold.PoincareConjecture
import OAI.Geometry.SmoothPoincare

/-! Independent restatement of the Comparator challenge (copied verbatim from
`ComparatorChallenges/SmoothPoincare.lean`, only the namespace changed). -/
universe u
namespace AuditChallenge
open scoped Manifold ContDiff ContinuousMap
local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)
local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

theorem smooth_dimension_four_false : ¬ SmoothConjectureFor.{u} 4 :=
  OAI.Geometry.SmoothPoincare.smooth_dimension_four_false.{u}

/-- The challenge definition is definitionally the OAI one. -/
example : SmoothConjectureFor.{u} 4 = OAI.Geometry.SmoothPoincare.SmoothConjectureFor.{u} 4 := rfl
end AuditChallenge

#print axioms AuditChallenge.smooth_dimension_four_false
#print axioms OAI.Yamabe.exotic_four_sphere_exists
#check @OAI.Yamabe.exotic_four_sphere_exists
#print OAI.Yamabe.ExoticFourSphereExists
