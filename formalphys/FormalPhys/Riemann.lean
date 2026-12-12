import Mathlib
import FormalPhys.Fluids

/-!
# Riemann curvature from the metric (rotationally symmetric surfaces)

Coordinates `(x⁰, x¹) = (r, θ)`, metric `ds² = dr² + g(r)² dθ²`.

From the general index formulas
* `Γᵃ_bc = ½ Σ_d gᵃᵈ (∂_b g_dc + ∂_c g_db − ∂_d g_bc)`,
* `Rᵃ_bcd = ∂_c Γᵃ_db − ∂_d Γᵃ_cb + Σ_e (Γᵃ_ce Γᵉ_db − Γᵃ_de Γᵉ_cb)`,

we compute every Christoffel symbol, prove the `r`-derivatives of the nonzero ones by
`HasDerivAt`, derive `R⁰_101 = −g g''`, and hence Gaussian curvature
`K = R_0101 / det g = −g''/g`. This justifies the `gaussK` formula used in `Fluids.lean`.
-/

open BigOperators

noncomputable section

namespace FormalPhys.Riemann

/-- Metric components `g_ij` at a point where `g(r) = g`. -/
def metric (g : ℝ) (i j : Fin 2) : ℝ :=
  if i = j then (if i = 0 then 1 else g ^ 2) else 0

/-- Inverse metric `gⁱʲ`. -/
def invMetric (g : ℝ) (i j : Fin 2) : ℝ :=
  if i = j then (if i = 0 then 1 else 1 / g ^ 2) else 0

/-- `∂_k g_ij`: only `∂_r g_θθ = 2 g g'` is nonzero (nothing depends on `θ`). -/
def dMetric (g g' : ℝ) (k i j : Fin 2) : ℝ :=
  if k = 0 ∧ i = 1 ∧ j = 1 then 2 * g * g' else 0

theorem metric_inverse (g : ℝ) (hg : g ≠ 0) (i j : Fin 2) :
    ∑ k, metric g i k * invMetric g k j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [metric, invMetric, Fin.sum_univ_two] <;> field_simp

/-- Christoffel symbols of the second kind, from the general formula. -/
def christoffel (g g' : ℝ) (a b c : Fin 2) : ℝ :=
  1 / 2 * ∑ d, invMetric g a d * (dMetric g g' b d c + dMetric g g' c d b - dMetric g g' d b c)

theorem christoffel_011 (g g' : ℝ) : christoffel g g' 0 1 1 = -(g * g') := by
  simp [christoffel, invMetric, dMetric, Fin.sum_univ_two]; ring

theorem christoffel_101 (g g' : ℝ) : christoffel g g' 1 0 1 = g' / g := by
  simp [christoffel, invMetric, dMetric, Fin.sum_univ_two]
  rcases eq_or_ne g 0 with h | h
  · simp [h]
  · field_simp; ring

theorem christoffel_110 (g g' : ℝ) : christoffel g g' 1 1 0 = g' / g := by
  simp [christoffel, invMetric, dMetric, Fin.sum_univ_two]
  rcases eq_or_ne g 0 with h | h
  · simp [h]
  · field_simp; ring

/-- All remaining Christoffel symbols vanish. -/
theorem christoffel_zero (g g' : ℝ) :
    christoffel g g' 0 0 0 = 0 ∧ christoffel g g' 0 0 1 = 0 ∧ christoffel g g' 0 1 0 = 0 ∧
    christoffel g g' 1 0 0 = 0 ∧ christoffel g g' 1 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [christoffel, invMetric, dMetric, Fin.sum_univ_two]

/-- Radial derivative of `Γ⁰_11 = −g g'` along a profile with `g' , g''`. -/
theorem d_christoffel_011 (g g' : ℝ → ℝ) (g'' r : ℝ)
    (hg : HasDerivAt g (g' r) r) (hg' : HasDerivAt g' g'' r) :
    HasDerivAt (fun r => christoffel (g r) (g' r) 0 1 1) (-(g' r ^ 2 + g r * g'')) r := by
  simp only [christoffel_011]
  have := (hg.mul hg').neg
  convert this using 1; ring

/-- Riemann tensor `Rᵃ_bcd` from Christoffel symbols `Γ` and their coordinate
derivatives `dΓ k a b c = ∂_k Γᵃ_bc`. -/
def riemann (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ) (dΓ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (a b c d : Fin 2) : ℝ :=
  dΓ c a d b - dΓ d a c b + ∑ e, (Γ a c e * Γ e d b - Γ a d e * Γ e c b)

/-- `R⁰_101 = −g g''`. The inputs are the Christoffel symbols at the point and the two
derivatives the formula uses: `∂_r Γ⁰_11` (given by `d_christoffel_011`) and
`∂_θ Γ⁰_01 = 0` (nothing depends on `θ`). -/
theorem riemann_0101 (g g' g'' : ℝ) (dΓ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (h0 : dΓ 0 0 1 1 = -(g' ^ 2 + g * g'')) (h1 : dΓ 1 0 0 1 = 0) (hg : g ≠ 0) :
    riemann (christoffel g g') dΓ 0 1 0 1 = -(g * g'') := by
  simp only [riemann, Fin.sum_univ_two, h0, h1]
  rw [christoffel_011, christoffel_101, (christoffel_zero g g').1,
    (christoffel_zero g g').2.1, (christoffel_zero g g').2.2.1]
  field_simp; ring

/-- Gaussian curvature `K = R_0101 / det g = g₀₀ R⁰_101 / (g₀₀ g₁₁)` equals `−g''/g`,
the formula `gaussK` of `Fluids.lean`. -/
theorem gaussian_curvature (g g' g'' : ℝ) (dΓ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (h0 : dΓ 0 0 1 1 = -(g' ^ 2 + g * g'')) (h1 : dΓ 1 0 0 1 = 0) (hg : g ≠ 0) :
    metric g 0 0 * riemann (christoffel g g') dΓ 0 1 0 1 / (metric g 0 0 * metric g 1 1)
      = gaussK g g'' := by
  rw [riemann_0101 g g' g'' dΓ h0 h1 hg]
  simp [metric, gaussK]
  field_simp; ring

/-- End to end for the unit sphere `g = sin r`: the curvature computed from the metric
through Christoffel symbols and the Riemann tensor is `1`. -/
theorem unit_sphere_from_metric (r : ℝ) (hs : Real.sin r ≠ 0)
    (dΓ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (h0 : dΓ 0 0 1 1 = -(Real.cos r ^ 2 + Real.sin r * -Real.sin r)) (h1 : dΓ 1 0 0 1 = 0) :
    HasDerivAt (fun r => christoffel (Real.sin r) (Real.cos r) 0 1 1) (dΓ 0 0 1 1) r ∧
    metric (Real.sin r) 0 0 * riemann (christoffel (Real.sin r) (Real.cos r)) dΓ 0 1 0 1 /
      (metric (Real.sin r) 0 0 * metric (Real.sin r) 1 1) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [h0]; exact d_christoffel_011 Real.sin Real.cos _ r (Real.hasDerivAt_sin r)
      (Real.hasDerivAt_cos r)
  · rw [gaussian_curvature _ _ _ dΓ h0 h1 hs]
    unfold gaussK; field_simp

end FormalPhys.Riemann
