import FormalPhys.MaxwellForms

/-!
# Maxwell's equations on a curved spacetime (in coordinates)

On a spacetime with metric `g_{μν}(x)`, inverse `g^{μν}(x)` and volume density
`s = √(−det g)`, the inhomogeneous Maxwell equations read

  `∂_μ 𝔉^{μν} = s J^ν`,  `𝔉^{μν} = s g^{μα} g^{νβ} F_{αβ}`,

where `𝔉` is the field-strength density. The homogeneous equations `dF = 0` do not involve
the metric at all and are `Gauge.bianchi`.

* `density_antisymm`: `𝔉` is antisymmetric for every metric, because `F` is;
* `density_smooth`: `𝔉` is `C²` when `s`, `g^{μν}` and `F` are;
* `curved_charge_conservation`: the density current `s J^ν = ∂_μ 𝔉^{μν}` satisfies
  `∂_ν (s J^ν) = 0`, i.e. the covariant divergence `∇_ν J^ν = s⁻¹ ∂_ν(s J^ν)` vanishes
  (`covariant_divergence`), for any `C²` metric, by symmetry of second derivatives;
* `flat_limit`: with `s = 1` and `g^{μν} = diag(η)` the density is the flat-space `F^{μν}` of
  `MaxwellForms.lean`.
-/

open FormalPhys.MaxwellForms

namespace FormalPhys.MaxwellCurved

/-- The field-strength density `𝔉^{μν} = s g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def density (s : (Fin 4 → ℝ) → ℝ) (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  s x * ∑ α, ∑ β, ginv x μ α * ginv x ν β * F x α β

theorem density_antisymm (s : (Fin 4 → ℝ) → ℝ) (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hanti : ∀ x μ ν, F x μ ν = -F x ν μ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    density s ginv F x μ ν = -density s ginv F x ν μ := by
  simp only [density]
  rw [Finset.sum_comm]
  simp only [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro α _
  apply Finset.sum_congr rfl; intro β _
  rw [hanti x β α]; ring

theorem density_smooth (s : (Fin 4 → ℝ) → ℝ) (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hs : ContDiff ℝ 2 s)
    (hg : ∀ μ ν, ContDiff ℝ 2 fun x => ginv x μ ν) (hF : ∀ μ ν, ContDiff ℝ 2 fun x => F x μ ν)
    (μ ν : Fin 4) : ContDiff ℝ 2 fun x => density s ginv F x μ ν := by
  unfold density
  apply hs.mul
  apply ContDiff.sum; intro α _
  apply ContDiff.sum; intro β _
  exact ((hg μ α).mul (hg ν β)).mul (hF α β)

/-- **Charge conservation on a curved spacetime:** `∂_ν ∂_μ 𝔉^{μν} = 0`. -/
theorem curved_charge_conservation (s : (Fin 4 → ℝ) → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hs : ContDiff ℝ 2 s) (hg : ∀ μ ν, ContDiff ℝ 2 fun x => ginv x μ ν)
    (hF : ∀ μ ν, ContDiff ℝ 2 fun x => F x μ ν) (hanti : ∀ x μ ν, F x μ ν = -F x ν μ)
    (x : Fin 4 → ℝ) :
    ∑ ν, pd ν (fun y => ∑ μ, pd μ (fun z => density s ginv F z μ ν) y) x = 0 :=
  charge_conservation (density s ginv F) (density_smooth s ginv F hs hg hF)
    (density_antisymm s ginv F hanti) x

/-- **The covariant divergence vanishes:** with `s J^ν := ∂_μ 𝔉^{μν}` and `s > 0`,
`∇_ν J^ν = s⁻¹ ∂_ν (s J^ν) = 0`. -/
theorem covariant_divergence (s : (Fin 4 → ℝ) → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hs : ContDiff ℝ 2 s) (hg : ∀ μ ν, ContDiff ℝ 2 fun x => ginv x μ ν)
    (hF : ∀ μ ν, ContDiff ℝ 2 fun x => F x μ ν) (hanti : ∀ x μ ν, F x μ ν = -F x ν μ)
    (x : Fin 4 → ℝ) :
    (s x)⁻¹ * ∑ ν, pd ν (fun y => ∑ μ, pd μ (fun z => density s ginv F z μ ν) y) x = 0 := by
  rw [curved_charge_conservation s ginv F hs hg hF hanti x, mul_zero]

/-- **Flat limit:** with `s = 1` and `g^{μν} = diag(η)` the density is `F^{μν} = η^μ η^ν F_{μν}`. -/
theorem flat_limit (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    density (fun _ => 1) (fun _ α β => if α = β then η α else 0) F x μ ν = η μ * η ν * F x μ ν := by
  simp [density, ite_mul, mul_ite, Finset.sum_ite_eq]

end FormalPhys.MaxwellCurved
