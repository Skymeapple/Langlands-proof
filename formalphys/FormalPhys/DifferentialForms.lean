import Mathlib

/-!
# Coordinate-free exterior calculus and Maxwell's equations

Differential forms of degree `≤ 3` on any real normed space `E` (spacetime in any dimension and
signature, or a chart of a manifold) with values in any normed space `F`, written without
coordinates: a `k`-form is a map `x ↦ ω(x)(v₁, …, v_k)`, and the exterior derivative is the
invariant formula `dω(v₀, …, v_k) = Σᵢ (−1)ⁱ D_{vᵢ} ω(v₀, …, v̂ᵢ, …, v_k)` (`d0`–`d3`).

* `dd_symm`: second derivatives of `C²` maps are symmetric (Schwarz), the only analytic input;
* **`d ∘ d = 0`** in every degree used: `d1_d0`, `d2_d1`, `d3_d2`;
* `d1_antisymm`: `dA` is antisymmetric;
* Maxwell: if `F = dA` then the homogeneous equation `dF = 0` holds (`bianchi`); `F` is gauge
  invariant, `d(A + dχ) = dA` (`gauge_invariance`); for any 2-form `G` (e.g. `⋆F`) the current
  of the inhomogeneous equation `dG = J` is conserved, `dJ = 0` (`charge_conservation`);
* **naturality** (chart independence): `d` commutes with pull-back by any `C²` map `φ`, on
  functions (`d0_pullback`) and on 1-forms (`d1_pullback`, where the second derivative of `φ`
  cancels by symmetry), which is what makes `d` well defined on manifolds.
-/

noncomputable section

open ContinuousLinearMap

namespace FormalPhys.DifferentialForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Second derivatives -/

/-- `H g x c a = D_c D_a g(x)`. -/
def H (g : E → F) (x : E) : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ g) x

theorem diff_fderiv {g : E → F} (hg : ContDiff ℝ 2 g) : Differentiable ℝ (fderiv ℝ g) :=
  (hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl

theorem dd_symm {g : E → F} (hg : ContDiff ℝ 2 g) (x c a : E) : H g x c a = H g x a c :=
  second_derivative_symmetric (fun y => (hg.differentiable (by norm_num) y).hasFDerivAt)
    ((diff_fderiv hg) x).hasFDerivAt c a

theorem hasD {g : E → F} (hg : ContDiff ℝ 2 g) (a x : E) :
    HasFDerivAt (fun y => fderiv ℝ g y a) ((H g x).flip a) x := by
  have h := ((diff_fderiv hg) x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  convert h using 1
  ext c
  simp [H]

theorem D_apply {g : E → F} (hg : ContDiff ℝ 2 g) (a x c : E) :
    fderiv ℝ (fun y => fderiv ℝ g y a) x c = H g x c a := by
  rw [(hasD hg a x).fderiv]; rfl

/-! ### Forms and the exterior derivative -/

/-- `df(u) = D_u f`. -/
def d0 (f : E → F) (x u : E) : F := fderiv ℝ f x u

/-- `dA(u, v) = D_u A(v) − D_v A(u)`. -/
def d1 (A : E → E → F) (x u v : E) : F :=
  fderiv ℝ (fun y => A y v) x u - fderiv ℝ (fun y => A y u) x v

/-- `dF(u, v, w) = D_u F(v, w) − D_v F(u, w) + D_w F(u, v)`. -/
def d2 (Φ : E → E → E → F) (x u v w : E) : F :=
  fderiv ℝ (fun y => Φ y v w) x u - fderiv ℝ (fun y => Φ y u w) x v +
    fderiv ℝ (fun y => Φ y u v) x w

/-- `dG(u, v, w, z) = D_u G(v,w,z) − D_v G(u,w,z) + D_w G(u,v,z) − D_z G(u,v,w)`. -/
def d3 (Γ : E → E → E → E → F) (x u v w z : E) : F :=
  fderiv ℝ (fun y => Γ y v w z) x u - fderiv ℝ (fun y => Γ y u w z) x v +
    fderiv ℝ (fun y => Γ y u v z) x w - fderiv ℝ (fun y => Γ y u v w) x z

/-- **`d² = 0` on functions.** -/
theorem d1_d0 {f : E → F} (hf : ContDiff ℝ 2 f) (x u v : E) : d1 (d0 f) x u v = 0 := by
  unfold d1 d0
  rw [D_apply hf, D_apply hf, dd_symm hf x u v, sub_self]

theorem d1_antisymm (A : E → E → F) (x u v : E) : d1 A x u v = -d1 A x v u := by
  unfold d1; abel

/-- **`d² = 0` on 1-forms.** -/
theorem d2_d1 {A : E → E → F} (hA : ∀ w, ContDiff ℝ 2 fun y => A y w) (x u v w : E) :
    d2 (d1 A) x u v w = 0 := by
  have e : ∀ a b c : E, fderiv ℝ (fun y => d1 A y a b) x c =
      H (fun y => A y b) x c a - H (fun y => A y a) x c b := by
    intro a b c
    unfold d1
    rw [((hasD (hA b) a x).sub (hasD (hA a) b x)).fderiv]
    rfl
  unfold d2
  rw [e, e, e, dd_symm (hA w) x u v, dd_symm (hA v) x u w, dd_symm (hA u) x v w]
  abel

/-- **`d² = 0` on 2-forms.** -/
theorem d3_d2 {Φ : E → E → E → F} (hΦ : ∀ v w, ContDiff ℝ 2 fun y => Φ y v w)
    (x u v w z : E) : d3 (d2 Φ) x u v w z = 0 := by
  have e : ∀ a b c t : E, fderiv ℝ (fun y => d2 Φ y a b c) x t =
      H (fun y => Φ y b c) x t a - H (fun y => Φ y a c) x t b + H (fun y => Φ y a b) x t c := by
    intro a b c t
    unfold d2
    rw [(((hasD (hΦ b c) a x).sub (hasD (hΦ a c) b x)).add (hasD (hΦ a b) c x)).fderiv]
    rfl
  unfold d3
  rw [e, e, e, e, dd_symm (hΦ w z) x u v, dd_symm (hΦ v z) x u w, dd_symm (hΦ v w) x u z,
    dd_symm (hΦ u z) x v w, dd_symm (hΦ u w) x v z, dd_symm (hΦ u v) x w z]
  abel

/-! ### Maxwell's equations -/

/-- **Homogeneous Maxwell equation** `dF = 0` for `F = dA`. -/
theorem bianchi {A : E → E → F} (hA : ∀ w, ContDiff ℝ 2 fun y => A y w) (x u v w : E) :
    d2 (d1 A) x u v w = 0 := d2_d1 hA x u v w

/-- **Gauge invariance** `d(A + dχ) = dA`. -/
theorem gauge_invariance {A : E → E → F} (hA : ∀ w, ContDiff ℝ 2 fun y => A y w)
    {χ : E → F} (hχ : ContDiff ℝ 2 χ) (x u v : E) :
    d1 (fun y w => A y w + d0 χ y w) x u v = d1 A x u v := by
  have e : ∀ a b : E, fderiv ℝ (fun y => A y b + d0 χ y b) x a =
      fderiv ℝ (fun y => A y b) x a + H χ x a b := by
    intro a b
    have h := ((hA b).differentiable (by norm_num) x).hasFDerivAt.add (hasD hχ b x)
    unfold d0
    rw [h.fderiv]; rfl
  unfold d1
  rw [e, e, dd_symm hχ x u v]
  abel

/-- **Charge conservation**: the current `J = dG` of any 2-form satisfies `dJ = 0`. -/
theorem charge_conservation {G : E → E → E → F} (hG : ∀ v w, ContDiff ℝ 2 fun y => G y v w)
    (x u v w z : E) : d3 (d2 G) x u v w z = 0 := d3_d2 hG x u v w z

/-! ### Naturality under pull-back -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- `d` commutes with pull-back on functions (the chain rule). -/
theorem d0_pullback {f : E → F} {φ : E' → E} (hf : Differentiable ℝ f)
    (hφ : Differentiable ℝ φ) (y u : E') :
    d0 (f ∘ φ) y u = d0 f (φ y) (fderiv ℝ φ y u) := by
  unfold d0
  rw [fderiv.comp y (hf (φ y)) (hφ y)]
  rfl

/-- Pull-back of a 1-form `B : E → (E →L F)`. -/
def pull (B : E → E →L[ℝ] F) (φ : E' → E) (y : E') : E' →L[ℝ] F :=
  (B (φ y)).comp (fderiv ℝ φ y)

/-- The exterior derivative of a linear 1-form. -/
def dlin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X → X →L[ℝ] F)
    (x u v : X) : F :=
  fderiv ℝ B x u v - fderiv ℝ B x v u

theorem dlin_eq_d1 {B : E → E →L[ℝ] F} (hB : Differentiable ℝ B) (x u v : E) :
    dlin B x u v = d1 (fun y w => B y w) x u v := by
  unfold dlin d1
  have h1 : ∀ a b : E, fderiv ℝ (fun y => B y b) x a = fderiv ℝ B x a b := by
    intro a b
    rw [((hB x).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv]
    simp
  rw [h1, h1]

/-- **Naturality of `d` on 1-forms**: `d(φ*B) = φ*(dB)` for `C²` maps `φ`. -/
theorem d1_pullback {B : E → E →L[ℝ] F} {φ : E' → E} (hB : Differentiable ℝ B)
    (hφ : ContDiff ℝ 2 φ) (y u v : E') :
    dlin (pull B φ) y u v = dlin B (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hc : HasFDerivAt (fun z => B (φ z)) ((fderiv ℝ B (φ y)).comp (fderiv ℝ φ y)) y :=
    (hB (φ y)).hasFDerivAt.comp y (hφd y).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ φ) (H φ y) y := ((diff_fderiv hφ) y).hasFDerivAt
  have h := hc.clm_comp hd
  unfold dlin pull
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    compL_apply, flip_apply]
  rw [dd_symm hφ y u v]
  abel

end FormalPhys.DifferentialForms
