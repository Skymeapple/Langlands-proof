/-
A composite mechanism in FormalGen's style: a thermal bilayer actuator.

  temperature rise ΔT ──thermal expansion──▶ free strains (α₁ΔT, α₂ΔT)
                     ──force/moment balance──▶ curvature κ
                     ──clamped strip of length ℓ──▶ tip deflection δ

Each arrow is a `Law` (a map with its domain-preservation proof), and each map is
justified by a theorem about the physics: the balance law is the unique solution of
the section's force and moment equilibrium, written as integrals over the two layers;
the deflection law integrates w'' = κ from a clamped root. The composite is certified
end to end: δ = 3(α₂ − α₁) ΔT ℓ² / (8t) for two layers of thickness t, which is
Timoshenko's bimetal result for equal layers.
-/
import Mathlib
import FormalPhys.Mechanism

open Real intervalIntegral

noncomputable section

namespace FormalPhys

theorem integral_quadratic (a b c0 c1 c2 : ℝ) :
    ∫ y in a..b, (c0 + c1 * y + c2 * y ^ 2) =
      (c0 * b + c1 * b ^ 2 / 2 + c2 * b ^ 3 / 3) - (c0 * a + c1 * a ^ 2 / 2 + c2 * a ^ 3 / 3) := by
  apply integral_eq_sub_of_hasDerivAt
  · intro y _
    have := (((hasDerivAt_id y).const_mul c0).add (((hasDerivAt_pow 2 y).const_mul (c1 / 2)))).add
      ((hasDerivAt_pow 3 y).const_mul (c2 / 3))
    convert this using 1
    · ext z; simp; ring
    · simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

/-- Axial force per unit width and modulus on a section of two layers [−t, 0] and
[0, t] with strain e₀ + κy and free strains ε₁, ε₂. -/
def sectionForce (t ε1 ε2 e0 κ : ℝ) : ℝ :=
  (∫ y in (-t)..0, (e0 + κ * y - ε1)) + ∫ y in (0)..t, (e0 + κ * y - ε2)

/-- Bending moment of the same stress distribution. -/
def sectionMoment (t ε1 ε2 e0 κ : ℝ) : ℝ :=
  (∫ y in (-t)..0, (e0 + κ * y - ε1) * y) + ∫ y in (0)..t, (e0 + κ * y - ε2) * y

theorem sectionForce_eq (t ε1 ε2 e0 κ : ℝ) :
    sectionForce t ε1 ε2 e0 κ = 2 * t * e0 - t * (ε1 + ε2) := by
  have h1 : (fun y => e0 + κ * y - ε1) = fun y => (e0 - ε1) + κ * y + 0 * y ^ 2 := by
    funext y; ring
  have h2 : (fun y => e0 + κ * y - ε2) = fun y => (e0 - ε2) + κ * y + 0 * y ^ 2 := by
    funext y; ring
  simp only [sectionForce, h1, h2, integral_quadratic]
  ring

theorem sectionMoment_eq (t ε1 ε2 e0 κ : ℝ) :
    sectionMoment t ε1 ε2 e0 κ = 2 * κ * t ^ 3 / 3 + (ε1 - ε2) * t ^ 2 / 2 := by
  have h1 : (fun y => (e0 + κ * y - ε1) * y) = fun y => 0 + (e0 - ε1) * y + κ * y ^ 2 := by
    funext y; ring
  have h2 : (fun y => (e0 + κ * y - ε2) * y) = fun y => 0 + (e0 - ε2) * y + κ * y ^ 2 := by
    funext y; ring
  simp only [sectionMoment, h1, h2, integral_quadratic]
  ring

/-- Equilibrium of the free bilayer (no net force, no net moment) holds exactly when
the mid-plane strain is the mean free strain and κ = 3(ε₂ − ε₁)/(4t). -/
theorem bilayer_equilibrium (t ε1 ε2 e0 κ : ℝ) (ht : 0 < t) :
    sectionForce t ε1 ε2 e0 κ = 0 ∧ sectionMoment t ε1 ε2 e0 κ = 0 ↔
      e0 = (ε1 + ε2) / 2 ∧ κ = 3 * (ε2 - ε1) / (4 * t) := by
  rw [sectionForce_eq, sectionMoment_eq]
  have ht' : t ≠ 0 := ht.ne'
  constructor
  · rintro ⟨hF, hM⟩
    constructor
    · field_simp
      have : t * (2 * e0 - (ε1 + ε2)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ht'
      · linarith
    · field_simp
      have : t ^ 2 * (4 * κ * t - 3 * (ε2 - ε1)) = 0 := by linear_combination 6 * hM
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) ht'
      · linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- A strip clamped at x = 0 with uniform curvature κ: w = κx²/2 has w(0) = w'(0) = 0,
w'' = κ, and the tip at x = ℓ is at κℓ²/2. -/
theorem uniform_curvature_strip (κ ℓ x : ℝ) :
    (fun x => κ * x ^ 2 / 2) 0 = 0 ∧
    HasDerivAt (fun x => κ * x ^ 2 / 2) (κ * x) x ∧ HasDerivAt (fun x => κ * x) κ x ∧
    (fun x => κ * x ^ 2 / 2) ℓ = κ * ℓ ^ 2 / 2 := by
  refine ⟨by simp, ?_, ?_, rfl⟩
  · have := ((hasDerivAt_pow 2 x).const_mul κ).div_const 2
    convert this using 1; simp; ring
  · have := (hasDerivAt_id x).const_mul κ
    convert this using 1; simp

/-! ## The mechanism as composed laws -/

/-- Physical parameters: expansion coefficients, layer thickness and strip length. -/
structure BilayerParams where
  α1 : ℝ
  α2 : ℝ
  t : ℝ
  ℓ : ℝ
  ht : 0 < t
  hα : α1 ≤ α2


/-- Admissible states: heating only (ΔT ≥ 0); strains ordered as the layers; curvature
and deflection toward the less expansive layer (≥ 0). -/
abbrev Temperature : Obj := ⟨ℝ, fun ΔT => 0 ≤ ΔT⟩
abbrev FreeStrains : Obj := ⟨ℝ × ℝ, fun e => e.1 ≤ e.2⟩
abbrev Curvature : Obj := ⟨ℝ, fun κ => 0 ≤ κ⟩
abbrev TipDeflection : Obj := ⟨ℝ, fun δ => 0 ≤ δ⟩

def thermalExpansion (P : BilayerParams) : Law Temperature FreeStrains :=
  ⟨fun ΔT => (P.α1 * ΔT, P.α2 * ΔT), fun ΔT (h : (0 : ℝ) ≤ ΔT) =>
    show P.α1 * ΔT ≤ P.α2 * ΔT from mul_le_mul_of_nonneg_right P.hα h⟩

def balance (P : BilayerParams) : Law FreeStrains Curvature :=
  ⟨fun e => 3 * (e.2 - e.1) / (4 * P.t), fun e h => by
    have h1 : (0 : ℝ) ≤ e.2 - e.1 := sub_nonneg.mpr h
    have h2 := P.ht
    show (0 : ℝ) ≤ 3 * (e.2 - e.1) / (4 * P.t)
    positivity⟩

def deflection (P : BilayerParams) : Law Curvature TipDeflection :=
  ⟨fun κ => κ * P.ℓ ^ 2 / 2, fun κ (h : (0 : ℝ) ≤ κ) => by
    show (0 : ℝ) ≤ κ * P.ℓ ^ 2 / 2
    positivity⟩

/-- The actuator: heat in, tip deflection out. -/
def actuator (P : BilayerParams) : Law Temperature TipDeflection :=
  ((thermalExpansion P).comp (balance P)).comp (deflection P)

/-- Each law is the physics: the balance law returns the equilibrium curvature. -/
theorem balance_is_equilibrium (P : BilayerParams) (e : ℝ × ℝ) :
    sectionForce P.t e.1 e.2 ((e.1 + e.2) / 2) ((balance P).map e) = 0 ∧
      sectionMoment P.t e.1 e.2 ((e.1 + e.2) / 2) ((balance P).map e) = 0 :=
  (bilayer_equilibrium P.t e.1 e.2 _ _ P.ht).mpr ⟨rfl, rfl⟩

/-- End-to-end certificate: δ = 3(α₂ − α₁) ΔT ℓ² / (8t), and it is admissible (≥ 0)
for every admissible input. -/
theorem actuator_formula (P : BilayerParams) (ΔT : ℝ) :
    (actuator P).map ΔT = 3 * (P.α2 - P.α1) * ΔT * P.ℓ ^ 2 / (8 * P.t) := by
  simp only [actuator, Law.comp, thermalExpansion, balance, deflection]
  have := P.ht.ne'
  field_simp
  ring

theorem actuator_admissible (P : BilayerParams) (ΔT : ℝ) (h : 0 ≤ ΔT) : 0 ≤ (actuator P).map ΔT :=
  (actuator P).preserves ΔT h

/-- In the total thickness h = 2t this is Timoshenko's κ = 3 Δα ΔT / (2h). -/
theorem timoshenko_equal_layers (P : BilayerParams) (ΔT : ℝ) :
    (((thermalExpansion P).comp (balance P)).map ΔT) = 3 * (P.α2 - P.α1) * ΔT / (2 * (2 * P.t)) := by
  simp only [Law.comp, thermalExpansion, balance]
  have := P.ht.ne'
  field_simp
  ring

end FormalPhys

end
