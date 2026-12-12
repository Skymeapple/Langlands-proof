import FormalPhys.DifferentialForms

/-!
# Poisson brackets, the Jacobi identity and commuting Hamiltonian vector fields

The algebraic core of the Arnold–Liouville theorem, for any constant Poisson structure on any
real normed space `E`: a continuous linear `P : E* → E` that is antisymmetric,
`ℓ(P m) = −m(P ℓ)` (`Poisson`; on `ℝ²ⁿ` the canonical `P dF = J ∇F`).

* `X P F = P dF` is the Hamiltonian vector field and `{F, G} = dF(X_G)` the Poisson bracket;
* `pb_antisymm`, `pb_self`: `{F, G} = −{G, F}`, `{H, H} = 0`;
* `conservation`: along any integral curve of `X_G`, `d/dt F = {F, G}`; in particular energy is
  conserved (`energy`) and every integral in involution with `G` is constant on its orbits;
* `jacobi`: **`{F, {G, K}} + {G, {K, F}} + {K, {F, G}} = 0`** for `C²` functions;
* `lie_hamiltonian`: **`[X_F, X_G] = −X_{{F, G}}`**: `F ↦ X_F` is a Lie algebra
  anti-homomorphism, so integrals in involution have commuting Hamiltonian vector fields
  (`involution_commute`), the infinitesimal form of the commuting flows of Arnold–Liouville.
-/

noncomputable section

open ContinuousLinearMap FormalPhys.DifferentialForms

namespace FormalPhys.PoissonBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An antisymmetric Poisson tensor. -/
def Poisson (P : (E →L[ℝ] ℝ) →L[ℝ] E) : Prop := ∀ ℓ m : E →L[ℝ] ℝ, ℓ (P m) = -m (P ℓ)

variable (P : (E →L[ℝ] ℝ) →L[ℝ] E)

/-- The Hamiltonian vector field `X_F = P dF`. -/
def X (F : E → ℝ) (x : E) : E := P (fderiv ℝ F x)

/-- The Poisson bracket `{F, G} = dF(X_G)`. -/
def pb (F G : E → ℝ) (x : E) : ℝ := fderiv ℝ F x (X P G x)

/-- The Lie bracket of vector fields `[V, W] = DW·V − DV·W`. -/
def lie (V W : E → E) (x : E) : E := fderiv ℝ W x (V x) - fderiv ℝ V x (W x)

variable {P}

theorem pb_antisymm (hP : Poisson P) (F G : E → ℝ) (x : E) : pb P F G x = -pb P G F x :=
  hP _ _

theorem pb_self (hP : Poisson P) (F : E → ℝ) (x : E) : pb P F F x = 0 := by
  have := pb_antisymm hP F F x; linarith

/-- `d/dt F(γ t) = {F, G}(γ t)` along integral curves of `X_G`. -/
theorem conservation {F G : E → ℝ} (hF : Differentiable ℝ F) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (X P G (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s => F (γ s)) (pb P F G (γ t)) t :=
  (hF (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- **Energy conservation** along Hamiltonian trajectories. -/
theorem energy (hP : Poisson P) {G : E → ℝ} (hG : Differentiable ℝ G) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (X P G (γ t)) t) (t : ℝ) : G (γ t) = G (γ 0) :=
  is_const_of_deriv_eq_zero (fun s => (conservation hG hγ s).differentiableAt)
    (fun s => by rw [(conservation hG hγ s).deriv, pb_self hP]) t 0

/-! ### Derivatives -/

theorem hasFDerivAt_X {G : E → ℝ} (hG : ContDiff ℝ 2 G) (x : E) :
    HasFDerivAt (X P G) (P.comp (H G x)) x :=
  P.hasFDerivAt.comp x ((diff_fderiv hG) x).hasFDerivAt

/-- `d{F, G} = H_F X_G − H_G X_F`. -/
theorem hasFDerivAt_pb (hP : Poisson P) {F G : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (x : E) :
    HasFDerivAt (pb P F G) (H F x (X P G x) - H G x (X P F x)) x := by
  have h := ((diff_fderiv hF) x).hasFDerivAt.clm_apply (hasFDerivAt_X (P := P) hG x)
  convert h using 1
  ext v
  simp only [sub_apply, add_apply, coe_comp', Function.comp_apply, flip_apply]
  rw [hP]
  change _ = -((H G x) v) (P (fderiv ℝ F x)) + ((H F x) v) (X P G x)
  rw [dd_symm hF x v, dd_symm hG x v]
  simp only [X]
  ring

/-- **`[X_F, X_G] = −X_{{F,G}}`.** -/
theorem lie_hamiltonian (hP : Poisson P) {F G : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (x : E) :
    lie (X P F) (X P G) x = -X P (pb P F G) x := by
  unfold lie
  rw [(hasFDerivAt_X hG x).fderiv, (hasFDerivAt_X hF x).fderiv]
  unfold X
  rw [(hasFDerivAt_pb hP hF hG x).fderiv]
  simp only [coe_comp', Function.comp_apply, map_sub, X]
  abel

/-- Integrals in involution have commuting Hamiltonian vector fields. -/
theorem involution_commute (hP : Poisson P) {F G : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (hinv : ∀ x, pb P F G x = 0) (x : E) :
    lie (X P F) (X P G) x = 0 := by
  rw [lie_hamiltonian hP hF hG]
  have : pb P F G = fun _ => 0 := funext hinv
  simp [X, this]

/-- **Jacobi identity.** -/
theorem jacobi (hP : Poisson P) {F G K : E → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hK : ContDiff ℝ 2 K) (x : E) :
    pb P F (pb P G K) x + pb P G (pb P K F) x + pb P K (pb P F G) x = 0 := by
  have e : ∀ {A B C : E → ℝ}, ContDiff ℝ 2 B → ContDiff ℝ 2 C →
      pb P A (pb P B C) x = -(H B x (X P C x) (X P A x) - H C x (X P B x) (X P A x)) := by
    intro A B C hB hC
    show (fderiv ℝ A x) (P (fderiv ℝ (pb P B C) x)) = _
    rw [hP, (hasFDerivAt_pb hP hB hC x).fderiv]
    simp [X]
  rw [e hG hK, e hK hF, e hF hG, dd_symm hG x (X P K x), dd_symm hK x (X P F x),
    dd_symm hF x (X P G x)]
  ring

end FormalPhys.PoissonBracket
