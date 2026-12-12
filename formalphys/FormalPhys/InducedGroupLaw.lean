import FormalPhys.InducedUnitary

/-!
# Group law for induced (Wigner) representations

`InducedUnitary.lean` proves each induced operator `(Uψ)(p) = e(p) · D(p) ψ(T p)` is unitary.
This module proves the **representation property**: composition of induced operators is again
induced, with phases and Wigner rotations combining by the cocycle rule, so that cocycle data
`g ↦ (e_g, D_g, T_g)` for a group `G` gives a genuine homomorphism `U(gh) = U(g) U(h)`.

* `comp`: `U₁ (U₂ ψ) = U (e₁ · e₂∘T₁) (D₁ · D₂∘T₁) (T₂ ∘ T₁) ψ`;
* `one`: trivial data gives the identity;
* `hom`: under the cocycle identities `e_{gh}(p) = e_g(p) e_h(T_g p)`,
  `D_{gh}(p) = D_g(p) D_h(T_g p)`, `T_{gh} = T_h ∘ T_g`, `U(gh) = U(g) ∘ U(h)` and `U(1) = id`;
* `inv`: hence `U(g⁻¹)` is a two-sided inverse of `U(g)`.
-/

namespace FormalPhys.InducedGroupLaw

open FormalPhys.InducedUnitary

variable {X : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Composition of induced operators.** -/
theorem comp (e₁ e₂ : X → ℂ) (D₁ D₂ : X → V ≃ₗᵢ[ℂ] V) (T₁ T₂ : X → X) (ψ : X → V) :
    U e₁ D₁ T₁ (U e₂ D₂ T₂ ψ) =
      U (fun p => e₁ p * e₂ (T₁ p)) (fun p => (D₂ (T₁ p)).trans (D₁ p)) (T₂ ∘ T₁) ψ := by
  funext p
  simp [U, mul_smul, LinearIsometryEquiv.map_smul]

/-- Trivial data acts as the identity. -/
theorem one (ψ : X → V) : U (fun _ => 1) (fun _ => LinearIsometryEquiv.refl ℂ V) id ψ = ψ := by
  funext p; simp [U]

variable {G : Type*} [Group G] (e : G → X → ℂ) (D : G → X → V ≃ₗᵢ[ℂ] V) (T : G → X → X)

/-- Cocycle data for a group. -/
structure Cocycle : Prop where
  e_mul : ∀ g h p, e (g * h) p = e g p * e h (T g p)
  D_mul : ∀ g h p, D (g * h) p = (D h (T g p)).trans (D g p)
  T_mul : ∀ g h, T (g * h) = T h ∘ T g
  e_one : ∀ p, e 1 p = 1
  D_one : ∀ p, D 1 p = LinearIsometryEquiv.refl ℂ V
  T_one : T 1 = id

variable {e D T}

/-- **Homomorphism**: `U(gh) = U(g) ∘ U(h)`. -/
theorem hom (hc : Cocycle e D T) (g h : G) (ψ : X → V) :
    U (e (g * h)) (D (g * h)) (T (g * h)) ψ = U (e g) (D g) (T g) (U (e h) (D h) (T h) ψ) := by
  rw [comp]
  have he : e (g * h) = fun p => e g p * e h (T g p) := funext (hc.e_mul g h)
  have hD : D (g * h) = fun p => (D h (T g p)).trans (D g p) := funext (hc.D_mul g h)
  rw [he, hD, hc.T_mul]

theorem unit (hc : Cocycle e D T) (ψ : X → V) : U (e 1) (D 1) (T 1) ψ = ψ := by
  have he : e 1 = fun _ => 1 := funext hc.e_one
  have hD : D 1 = fun _ => LinearIsometryEquiv.refl ℂ V := funext hc.D_one
  rw [he, hD, hc.T_one, one]

/-- **Invertibility**: `U(g⁻¹)` inverts `U(g)` on both sides. -/
theorem inv (hc : Cocycle e D T) (g : G) (ψ : X → V) :
    U (e g) (D g) (T g) (U (e g⁻¹) (D g⁻¹) (T g⁻¹) ψ) = ψ ∧
      U (e g⁻¹) (D g⁻¹) (T g⁻¹) (U (e g) (D g) (T g) ψ) = ψ := by
  refine ⟨?_, ?_⟩
  · rw [← hom hc, mul_inv_cancel, unit hc]
  · rw [← hom hc, inv_mul_cancel, unit hc]

/-- The trivial-spin, trivial-phase pullback action `T_g = (g⁻¹ • ·)` is a cocycle. -/
theorem pullback_cocycle [MulAction G X] :
    Cocycle (G := G) (V := V) (fun _ _ => 1) (fun _ _ => LinearIsometryEquiv.refl ℂ V)
      (fun g (p : X) => g⁻¹ • p) where
  e_mul _ _ _ := by simp
  D_mul _ _ _ := by ext; simp
  T_mul g h := by funext p; simp [mul_inv_rev, mul_smul]
  e_one _ := rfl
  D_one _ := rfl
  T_one := by funext p; simp

end FormalPhys.InducedGroupLaw
