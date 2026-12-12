import Mathlib

/-!
# The photon Boltzmann hierarchy beyond tight coupling

After decoupling, the multipoles `Θ_ℓ(η)` of the photon temperature perturbation with wave
number `k` obey the infinite **free-streaming hierarchy**

  `Θ₀' = −k Θ₁`,  `Θ_ℓ' = k/(2ℓ+1) (ℓ Θ_{ℓ−1} − (ℓ+1) Θ_{ℓ+1})`  (`ℓ ≥ 1`),

and with a constant scattering rate `κ` each multipole is also damped by `−κ Θ_ℓ`.
Here the hierarchy is solved exactly for every `ℓ` at once by spherical Bessel functions.

* `sb`: spherical Bessel functions `j_ℓ`, from `j₀ = sin x/x`, `j₁ = sin x/x² − cos x/x` and
  the three-term recurrence `j_{ℓ+2} = (2ℓ+3)/x · j_{ℓ+1} − j_ℓ` (`sb_rec`).
* `sb_deriv`: `j_ℓ' = (ℓ/x) j_ℓ − j_{ℓ+1}` for every `ℓ`, by two-step induction;
  `sb_deriv'`: equivalently `j_ℓ' = (ℓ j_{ℓ−1} − (ℓ+1) j_{ℓ+1})/(2ℓ+1)`.
* `free_streaming`: `Θ_ℓ(η) = j_ℓ(kη)` solves the whole hierarchy for `η > 0`;
  `free_streaming_zero`: the monopole equation `Θ₀' = −k Θ₁`.
* `damped_hierarchy`: `Θ_ℓ(η) = e^{−κη} j_ℓ(kη)` solves the hierarchy with scattering
  damping `−κ Θ_ℓ` at every multipole (the visibility suppression `e^{−τ}`).
-/

noncomputable section

open Real

namespace FormalPhys.BoltzmannHierarchy

/-- Spherical Bessel functions. -/
def sb : ℕ → ℝ → ℝ
  | 0, x => sin x / x
  | 1, x => sin x / x ^ 2 - cos x / x
  | l + 2, x => (2 * l + 3) / x * sb (l + 1) x - sb l x

theorem sb_rec (l : ℕ) (x : ℝ) : sb (l + 2) x = (2 * l + 3) / x * sb (l + 1) x - sb l x := rfl

lemma hasDerivAt_inv' {x : ℝ} (hx : x ≠ 0) (c : ℝ) :
    HasDerivAt (fun y => c / y) (-c / x ^ 2) x := by
  have := (hasDerivAt_inv hx).const_mul c
  rw [show (fun y : ℝ => c / y) = fun y => c * y⁻¹ by funext y; rw [div_eq_mul_inv]]
  convert this using 1
  rw [div_eq_mul_inv]; ring

/-- **The derivative recurrence** `j_ℓ' = (ℓ/x) j_ℓ − j_{ℓ+1}`. -/
theorem sb_deriv {x : ℝ} (hx : x ≠ 0) :
    ∀ l : ℕ, HasDerivAt (sb l) (l / x * sb l x - sb (l + 1) x) x
  | 0 => by
    have h := (hasDerivAt_sin x).div (hasDerivAt_id x) hx
    have e : (fun y => sb 0 y) = fun y => sin y / id y := rfl
    show HasDerivAt (fun y => sb 0 y) _ x
    rw [e]
    convert h using 1
    simp only [sb, id, Nat.cast_zero, zero_div, zero_mul, zero_sub]
    field_simp; ring
  | 1 => by
    have h1 := (hasDerivAt_sin x).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)
    have h2 := (hasDerivAt_cos x).div (hasDerivAt_id x) hx
    have e : (fun y => sb 1 y) = fun y => sin y / (id y) ^ 2 - cos y / id y := rfl
    show HasDerivAt (fun y => sb 1 y) _ x
    rw [e]
    convert h1.sub h2 using 1
    simp only [sb, id, Nat.cast_one, Nat.cast_zero]
    field_simp; ring
  | l + 2 => by
    have hl := sb_deriv hx l
    have hl1 := sb_deriv hx (l + 1)
    have hc := hasDerivAt_inv' hx (2 * l + 3)
    have e : (fun y => sb (l + 2) y) = fun y => (2 * l + 3) / y * sb (l + 1) y - sb l y := by
      funext y; rfl
    show HasDerivAt (fun y => sb (l + 2) y) _ x
    rw [e]
    convert (hc.mul hl1).sub hl using 1
    rw [sb_rec (l + 1), sb_rec l]
    push_cast
    field_simp
    ring

/-- The symmetric form `(2ℓ+1) j_ℓ' = ℓ j_{ℓ−1} − (ℓ+1) j_{ℓ+1}` (here with `ℓ = l + 1`). -/
theorem sb_deriv' {x : ℝ} (hx : x ≠ 0) (l : ℕ) :
    HasDerivAt (sb (l + 1))
      (((l + 1 : ℕ) * sb l x - (l + 2 : ℕ) * sb (l + 2) x) / (2 * (l + 1 : ℕ) + 1)) x := by
  convert sb_deriv hx (l + 1) using 1
  rw [sb_rec l]
  push_cast
  field_simp
  ring

/-- **Free streaming:** `Θ_ℓ(η) = j_ℓ(kη)` solves the hierarchy for every `ℓ ≥ 1`. -/
theorem free_streaming {k η : ℝ} (hk : k ≠ 0) (hη : η ≠ 0) (l : ℕ) :
    HasDerivAt (fun η => sb (l + 1) (k * η))
      (k / (2 * (l + 1 : ℕ) + 1) *
        ((l + 1 : ℕ) * sb l (k * η) - (l + 2 : ℕ) * sb (l + 2) (k * η))) η := by
  have h := (sb_deriv' (mul_ne_zero hk hη) l).comp η ((hasDerivAt_id η).const_mul k)
  convert h using 1
  simp only [id, mul_one]
  ring

/-- The monopole equation `Θ₀' = −k Θ₁`. -/
theorem free_streaming_zero {k η : ℝ} (hk : k ≠ 0) (hη : η ≠ 0) :
    HasDerivAt (fun η => sb 0 (k * η)) (-k * sb 1 (k * η)) η := by
  have h := (sb_deriv (mul_ne_zero hk hη) 0).comp η ((hasDerivAt_id η).const_mul k)
  convert h using 1
  simp only [id, mul_one, Nat.cast_zero, zero_div, zero_mul, zero_sub, zero_add]
  ring

/-- **Damped hierarchy:** `Θ_ℓ = e^{−κη} j_ℓ(kη)` solves
`Θ_ℓ' = k/(2ℓ+1)(ℓΘ_{ℓ−1} − (ℓ+1)Θ_{ℓ+1}) − κΘ_ℓ` for every `ℓ ≥ 1`. -/
theorem damped_hierarchy {k κ η : ℝ} (hk : k ≠ 0) (hη : η ≠ 0) (l : ℕ) :
    let Θ := fun (n : ℕ) (η : ℝ) => exp (-κ * η) * sb n (k * η)
    HasDerivAt (Θ (l + 1))
      (k / (2 * (l + 1 : ℕ) + 1) * ((l + 1 : ℕ) * Θ l η - (l + 2 : ℕ) * Θ (l + 2) η)
        - κ * Θ (l + 1) η) η := by
  intro Θ
  have he : HasDerivAt (fun η => exp (-κ * η)) (exp (-κ * η) * (-κ)) η := by
    simpa using ((hasDerivAt_id η).const_mul (-κ)).exp
  have h := he.mul (free_streaming hk hη l)
  convert h using 1
  simp only [Θ]
  ring

end FormalPhys.BoltzmannHierarchy
