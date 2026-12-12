import Mathlib

/-!
# Schwarzschild solves the 4-D vacuum Einstein equations

Everything is computed from the general index formulas, at an arbitrary point
`(t, r, θ, φ)`, from the 2-jet of the metric (its values, first and second partial
derivatives; each nonzero one is checked by `HasDerivAt` below):

* `∂_k gᵃᵈ = −gᵃᵖ (∂_k g_pq) gᵠᵈ`,
* `Γᵃ_bc = ½ gᵃᵈ (∂_b g_dc + ∂_c g_db − ∂_d g_bc)` and its derivative `∂_k Γᵃ_bc`,
* `Rᵃ_bcd = ∂_c Γᵃ_db − ∂_d Γᵃ_cb + Γᵃ_ce Γᵉ_db − Γᵃ_de Γᵉ_cb`,
* `R_bd = Rᵃ_bad`.

For `f = 1 − 2M/r` every Ricci component vanishes, i.e. `G_μν = 0`.
-/

open BigOperators

noncomputable section

namespace FormalPhys.Einstein

/-- 2-jet of a metric at a point, with its inverse. -/
structure Jet where
  g : Fin 4 → Fin 4 → ℝ
  gi : Fin 4 → Fin 4 → ℝ
  dg : Fin 4 → Fin 4 → Fin 4 → ℝ          -- dg k i j = ∂_k g_ij
  ddg : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ -- ddg l k i j = ∂_l ∂_k g_ij

namespace Jet
variable (J : Jet)

def dgi (l a d : Fin 4) : ℝ := -∑ p, ∑ q, J.gi a p * J.dg l p q * J.gi q d

def Γ (a b c : Fin 4) : ℝ :=
  1 / 2 * ∑ d, J.gi a d * (J.dg b d c + J.dg c d b - J.dg d b c)

def dΓ (k a b c : Fin 4) : ℝ :=
  1 / 2 * ∑ d, (J.dgi k a d * (J.dg b d c + J.dg c d b - J.dg d b c) +
    J.gi a d * (J.ddg k b d c + J.ddg k c d b - J.ddg k d b c))

def riem (a b c d : Fin 4) : ℝ :=
  J.dΓ c a d b - J.dΓ d a c b + ∑ e, (J.Γ a c e * J.Γ e d b - J.Γ a d e * J.Γ e c b)

def ricci (b d : Fin 4) : ℝ := ∑ a, J.riem a b a d

end Jet

/-- Schwarzschild 2-jet at radius `r`, polar angle with `sin θ = s`, `cos θ = c`,
lapse `f` with derivatives `f'`, `f''`. Coordinates `0 = t, 1 = r, 2 = θ, 3 = φ`. -/
def schwJet (f f' f'' r s c : ℝ) : Jet where
  g := fun i j => if i ≠ j then 0 else
    match i with | 0 => -f | 1 => 1 / f | 2 => r ^ 2 | 3 => r ^ 2 * s ^ 2
  gi := fun i j => if i ≠ j then 0 else
    match i with | 0 => -1 / f | 1 => f | 2 => 1 / r ^ 2 | 3 => 1 / (r ^ 2 * s ^ 2)
  dg := fun k i j => if i ≠ j then 0 else
    match k, i with
    | 1, 0 => -f' | 1, 1 => -f' / f ^ 2 | 1, 2 => 2 * r | 1, 3 => 2 * r * s ^ 2
    | 2, 3 => 2 * r ^ 2 * s * c
    | _, _ => 0
  ddg := fun l k i j => if i ≠ j then 0 else
    match l, k, i with
    | 1, 1, 0 => -f'' | 1, 1, 1 => -f'' / f ^ 2 + 2 * f' ^ 2 / f ^ 3
    | 1, 1, 2 => 2 | 1, 1, 3 => 2 * s ^ 2
    | 1, 2, 3 => 4 * r * s * c | 2, 1, 3 => 4 * r * s * c
    | 2, 2, 3 => 2 * r ^ 2 * (c ^ 2 - s ^ 2)
    | _, _, _ => 0

def dgiS (f f' f'' r s c : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i0 i1 i2 => match i0, i1, i2 with
    | 1, 0, 0 => f'/f^2
    | 1, 1, 1 => f'
    | 1, 2, 2 => -2/r^3
    | 1, 3, 3 => -2/(r^3*s^2)
    | 2, 3, 3 => -2*c/(r^2*s^3)
    | _, _, _ => 0

def ΓS (f f' f'' r s c : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i0 i1 i2 => match i0, i1, i2 with
    | 0, 0, 1 => f'/(2*f)
    | 0, 1, 0 => f'/(2*f)
    | 1, 0, 0 => f*f'/2
    | 1, 1, 1 => -f'/(2*f)
    | 1, 2, 2 => -f*r
    | 1, 3, 3 => -f*r*s^2
    | 2, 1, 2 => 1/r
    | 2, 2, 1 => 1/r
    | 2, 3, 3 => -c*s
    | 3, 1, 3 => 1/r
    | 3, 2, 3 => c/s
    | 3, 3, 1 => 1/r
    | 3, 3, 2 => c/s
    | _, _, _ => 0

def dΓS (f f' f'' r s c : ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i0 i1 i2 i3 => match i0, i1, i2, i3 with
    | 1, 0, 0, 1 => (f*f'' - f'^2)/(2*f^2)
    | 1, 0, 1, 0 => (f*f'' - f'^2)/(2*f^2)
    | 1, 1, 0, 0 => f*f''/2 + f'^2/2
    | 1, 1, 1, 1 => (-f*f'' + f'^2)/(2*f^2)
    | 1, 1, 2, 2 => -f - f'*r
    | 1, 1, 3, 3 => s^2*(-f - f'*r)
    | 1, 2, 1, 2 => -1/r^2
    | 1, 2, 2, 1 => -1/r^2
    | 1, 3, 1, 3 => -1/r^2
    | 1, 3, 3, 1 => -1/r^2
    | 2, 1, 3, 3 => -2*c*f*r*s
    | 2, 2, 3, 3 => -c^2 + s^2
    | 2, 3, 2, 3 => -c^2/s^2 - 1
    | 2, 3, 3, 2 => -c^2/s^2 - 1
    | _, _, _, _ => 0


section Tables
variable {f f' f'' r s c : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
include hf hr hs

set_option maxHeartbeats 1000000 in
theorem dgi_eq (l a d : Fin 4) :
    (schwJet f f' f'' r s c).dgi l a d = dgiS f f' f'' r s c l a d := by
  fin_cases l <;> fin_cases a <;> fin_cases d <;>
    simp [Jet.dgi, schwJet, dgiS, Fin.sum_univ_four] <;> field_simp <;> first | ring1 | (left; ring1)

set_option maxHeartbeats 1000000 in
theorem Γ_eq (a b k : Fin 4) :
    (schwJet f f' f'' r s c).Γ a b k = ΓS f f' f'' r s c a b k := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [Jet.Γ, schwJet, ΓS, Fin.sum_univ_four] <;> field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem dΓ_eq (k a b e : Fin 4) :
    (schwJet f f' f'' r s c).dΓ k a b e = dΓS f f' f'' r s c k a b e := by
  simp only [Jet.dΓ, dgi_eq hf hr hs]
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases e <;>
    simp [schwJet, dgiS, dΓS, Fin.sum_univ_four] <;> field_simp <;> ring

end Tables

/-- Ricci tensor of the general static spherically symmetric metric, in closed form
via the tables. -/
theorem ricci_eq {f f' f'' r s c : ℝ} (hf : f ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (b d : Fin 4) :
    (schwJet f f' f'' r s c).ricci b d =
      ∑ a, (dΓS f f' f'' r s c a a d b - dΓS f f' f'' r s c d a a b +
        ∑ e, (ΓS f f' f'' r s c a a e * ΓS f f' f'' r s c e d b -
          ΓS f f' f'' r s c a d e * ΓS f f' f'' r s c e a b)) := by
  simp only [Jet.ricci, Jet.riem, dΓ_eq hf hr hs, Γ_eq hf hr hs]

set_option maxHeartbeats 4000000 in
/-- **Schwarzschild is a vacuum solution**: with `f = 1 − 2M/r` (so `f' = 2M/r²`,
`f'' = −4M/r³`), all sixteen Ricci components vanish at every point off the axis,
hence the Einstein tensor `G_μν = R_μν − ½ R g_μν` vanishes. -/
theorem schwarzschild_ricci_flat (M r s c : ℝ) (hr : r ≠ 0) (hf : 1 - 2 * M / r ≠ 0)
    (hs : s ≠ 0) (b d : Fin 4) :
    (schwJet (1 - 2 * M / r) (2 * M / r ^ 2) (-(4 * M / r ^ 3)) r s c).ricci b d = 0 := by
  rw [ricci_eq hf hr hs]
  have hrM : r - 2 * M ≠ 0 := by
    intro h; apply hf; field_simp; linarith
  fin_cases b <;> fin_cases d <;>
    simp [ΓS, dΓS, Fin.sum_univ_four] <;> field_simp <;> ring

/-! The 2-jet entries are the true partial derivatives of the Schwarzschild metric. -/

theorem lapse_derivs (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r => 1 - 2 * M / r) (2 * M / r ^ 2) r ∧
    HasDerivAt (fun r => 2 * M / r ^ 2) (-(4 * M / r ^ 3)) r := by
  constructor
  · have := ((hasDerivAt_inv hr).const_mul (2 * M)).const_sub 1
    convert this using 1; field_simp
  · have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * M)
    convert this using 1; field_simp; ring

theorem g_rr_derivs (f : ℝ → ℝ) (f' : ℝ → ℝ) (f'' r : ℝ) (hf : f r ≠ 0)
    (h1 : HasDerivAt f (f' r) r) (h2 : HasDerivAt f' f'' r) :
    HasDerivAt (fun r => 1 / f r) (-f' r / f r ^ 2) r ∧
    HasDerivAt (fun r => -f' r / f r ^ 2) (-f'' / f r ^ 2 + 2 * f' r ^ 2 / f r ^ 3) r := by
  constructor
  · have := h1.inv hf
    convert this using 1; funext x; simp
  · have := h2.neg.div (h1.pow 2) (pow_ne_zero 2 hf)
    convert this using 1
    field_simp; ring

theorem g_φφ_derivs (r θ : ℝ) :
    HasDerivAt (fun θ => r ^ 2 * Real.sin θ ^ 2) (2 * r ^ 2 * Real.sin θ * Real.cos θ) θ ∧
    HasDerivAt (fun θ => 2 * r ^ 2 * Real.sin θ * Real.cos θ)
      (2 * r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ ∧
    HasDerivAt (fun r => r ^ 2 * Real.sin θ ^ 2) (2 * r * Real.sin θ ^ 2) r ∧
    HasDerivAt (fun r => 2 * r * Real.sin θ ^ 2) (2 * Real.sin θ ^ 2) r ∧
    HasDerivAt (fun r => 2 * r ^ 2 * Real.sin θ * Real.cos θ)
      (4 * r * Real.sin θ * Real.cos θ) r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := ((Real.hasDerivAt_sin θ).pow 2).const_mul (r ^ 2)
    convert this using 1; simp; ring
  · have := ((Real.hasDerivAt_sin θ).const_mul (2 * r ^ 2)).mul (Real.hasDerivAt_cos θ)
    convert this using 1; ring
  · have := (hasDerivAt_pow 2 r).mul_const (Real.sin θ ^ 2)
    convert this using 1; simp
  · have := ((hasDerivAt_id r).const_mul 2).mul_const (Real.sin θ ^ 2)
    convert this using 1; simp
  · have := (((hasDerivAt_pow 2 r).const_mul 2).mul_const (Real.sin θ)).mul_const
      (Real.cos θ)
    convert this using 1; push_cast; ring

end FormalPhys.Einstein
