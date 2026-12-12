import FormalPhys.WeylUn
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Weyl denominator and dimension formulas for `U(n)`

`WeylUn.lean` proves the orthonormality of the Weyl characters `χ_λ = a_{λ+ρ}/a_ρ` of `U(n)`.
Here we evaluate them.

* The alternant `a_α(z) = Σ_σ sgn σ ∏ᵢ zᵢ^{α_{σ i}}` over any field is the determinant
  `det (zᵢ^{αⱼ})` (`alt_eq_det`), and on the torus it is `WeylUn.alt` (`torus_alt`).
* **Weyl denominator formula**: `a_ρ(z) = ε ∏_{i<j} (zⱼ − zᵢ)` with `ε = sgn(rev)`
  (`denominator`), the Vandermonde determinant; on the torus `|a_ρ|² = ∏_{i<j} |e^{ixᵢ} − e^{ixⱼ}|²`
  is the Weyl integration density (`weyl_density`).
* **Principal specialization**: `a_α(q^ρ) = a_ρ(q^α)` (`principal_swap`), so
  `χ_λ(q^ρ) = ∏_{i<j} (q^{αⱼ} − q^{αᵢ})/(q^{ρⱼ} − q^{ρᵢ})` (`principal`).
* **Weyl dimension formula**: as `q → 1`,
  `χ_λ(q^ρ) → dim λ = ∏_{i<j} (λᵢ − λⱼ + j − i)/(j − i)` (`weyl_dimension`): the value of the
  character at the identity.  For dominant `λ` it is positive (`dim_pos`); for `n = 2` it is
  `λ₁ − λ₂ + 1` (`dim_two`, the spin-`j` multiplets) and for `n = 3` it is
  `(p + 1)(q + 1)(p + q + 2)/2` with `p = λ₁ − λ₂, q = λ₂ − λ₃` (`dim_three`).
-/

noncomputable section

open Finset Matrix Equiv Filter Topology

namespace FormalPhys.WeylDimension

variable {n : ℕ}

/-! ### Alternants over a field -/

/-- `a_α(z) = Σ_σ sgn σ ∏ᵢ zᵢ^{α_{σ i}}`. -/
def alt {K : Type*} [Field K] (α : Fin n → ℤ) (z : Fin n → K) : K :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : K) * ∏ i, z i ^ α (σ i)

theorem alt_eq_det {K : Type*} [Field K] (α : Fin n → ℤ) (z : Fin n → K) :
    alt α z = det (Matrix.of fun i j => z i ^ α j) := by
  rw [← det_transpose, det_apply, alt]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem rho_eq_rev (j : Fin n) : WeylUn.ρ n j = ((Fin.rev j : ℕ) : ℤ) := by
  rw [Fin.val_rev, WeylUn.ρ]
  have := j.isLt
  omega

/-- **Weyl denominator formula**: `a_ρ` is the Vandermonde determinant. -/
theorem denominator {K : Type*} [Field K] (z : Fin n → K) :
    alt (WeylUn.ρ n) z =
      ((Perm.sign (Fin.revPerm : Perm (Fin n)) : ℤ) : K) * ∏ i, ∏ j ∈ Ioi i, (z j - z i) := by
  rw [alt_eq_det, ← det_vandermonde]
  have e : (Matrix.of fun i j => z i ^ WeylUn.ρ n j) =
      (((vandermonde z)ᵀ).submatrix (Fin.revPerm : Perm (Fin n)) id)ᵀ := by
    ext i j
    simp [vandermonde, rho_eq_rev]
  rw [e, det_transpose, det_permute, det_transpose]

/-- `a_α(q^ρ) = a_ρ(q^α)`. -/
theorem principal_swap {K : Type*} [Field K] (α : Fin n → ℤ) (q : K) :
    alt α (fun i => q ^ WeylUn.ρ n i) = alt (WeylUn.ρ n) (fun j => q ^ α j) := by
  rw [alt_eq_det, alt_eq_det, ← det_transpose]
  congr 1
  ext i j
  simp only [transpose_apply, of_apply, ← _root_.zpow_mul, mul_comm]

theorem principal_eval {K : Type*} [Field K] (α : Fin n → ℤ) (q : K) :
    alt α (fun i => q ^ WeylUn.ρ n i) =
      ((Perm.sign (Fin.revPerm : Perm (Fin n)) : ℤ) : K) *
        ∏ i, ∏ j ∈ Ioi i, (q ^ α j - q ^ α i) := by
  rw [principal_swap α q, denominator]

/-- The character at the principal point `q^ρ`. -/
theorem principal (α : Fin n → ℤ) (q : ℝ) :
    alt α (fun i => q ^ WeylUn.ρ n i) / alt (WeylUn.ρ n) (fun i => q ^ WeylUn.ρ n i) =
      ∏ i, ∏ j ∈ Ioi i, (q ^ α j - q ^ α i) / (q ^ WeylUn.ρ n j - q ^ WeylUn.ρ n i) := by
  rw [principal_eval α q, principal_eval _ q]
  have hs : ((Perm.sign (Fin.revPerm : Perm (Fin n)) : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm : Perm (Fin n))) with h | h <;>
      simp [h]
  rw [mul_div_mul_left _ _ hs, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_div_distrib]

/-! ### The limit `q → 1` -/

theorem slope_lim (a : ℤ) :
    Tendsto (fun q : ℝ => (q ^ a - 1) / (q - 1)) (𝓝[≠] 1) (𝓝 (a : ℝ)) := by
  have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_zpow a (1 : ℝ) (Or.inl one_ne_zero))
  simp only [_root_.one_zpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards with q
  rw [slope_def_field, _root_.one_zpow]

theorem factor_lim (a b c d : ℤ) (hcd : c ≠ d) :
    Tendsto (fun q : ℝ => (q ^ a - q ^ b) / (q ^ c - q ^ d)) (𝓝[≠] 1)
      (𝓝 (((a - b : ℤ) : ℝ) / ((c - d : ℤ) : ℝ))) := by
  have hcd' : ((c : ℝ) - d) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hcd
  have h := ((slope_lim a).sub (slope_lim b)).div ((slope_lim c).sub (slope_lim d)) hcd'
  push_cast
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  simp only [Pi.div_apply, Pi.sub_apply]
  rw [div_sub_div_same, div_sub_div_same, div_div_div_cancel_right₀ h1]
  congr 1 <;> ring

/-- `dim λ = ∏_{i<j} (λᵢ − λⱼ + j − i)/(j − i)`. -/
def dim (lam : Fin n → ℤ) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, (((lam i - lam j + j - i : ℤ)) : ℝ) / (((j : ℤ) - i : ℤ) : ℝ)

/-- **Weyl dimension formula**: `χ_λ(q^ρ) → dim λ` as `q → 1`. -/
theorem weyl_dimension (lam : Fin n → ℤ) :
    Tendsto (fun q : ℝ => alt (fun i => lam i + WeylUn.ρ n i) (fun i => q ^ WeylUn.ρ n i) /
        alt (WeylUn.ρ n) (fun i => q ^ WeylUn.ρ n i)) (𝓝[≠] 1) (𝓝 (dim lam)) := by
  have hlim : Tendsto (fun q : ℝ => ∏ i, ∏ j ∈ Ioi i,
      (q ^ (lam j + WeylUn.ρ n j) - q ^ (lam i + WeylUn.ρ n i)) /
        (q ^ WeylUn.ρ n j - q ^ WeylUn.ρ n i)) (𝓝[≠] 1) (𝓝 (dim lam)) := by
    unfold dim
    refine tendsto_finset_prod _ fun i _ => tendsto_finset_prod _ fun j hj => ?_
    have hij : i < j := mem_Ioi.1 hj
    have hne : WeylUn.ρ n j ≠ WeylUn.ρ n i := by
      simp only [WeylUn.ρ]; omega
    have h := factor_lim (lam j + WeylUn.ρ n j) (lam i + WeylUn.ρ n i) _ _ hne
    convert h using 2
    simp only [WeylUn.ρ]
    push_cast
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  refine hlim.congr' ?_
  filter_upwards with q
  exact (principal _ q).symm

/-- For dominant `λ` the dimension is positive. -/
theorem dim_pos {lam : Fin n → ℤ} (hl : Antitone lam) : 0 < dim lam := by
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have hij : i < j := mem_Ioi.1 hj
  have h1 := hl hij.le
  apply div_pos
  · have : 0 < lam i - lam j + j - i := by omega
    exact_mod_cast this
  · have : (0 : ℤ) < (j : ℤ) - i := by omega
    exact_mod_cast this

theorem Ioi_fin2 : Ioi (0 : Fin 2) = {1} := by decide
theorem Ioi_fin2' : Ioi (1 : Fin 2) = ∅ := by decide

/-- `U(2)`: `dim λ = λ₁ − λ₂ + 1`, the spin-`(λ₁ − λ₂)/2` multiplet. -/
theorem dim_two (lam : Fin 2 → ℤ) : dim lam = ((lam 0 - lam 1 + 1 : ℤ) : ℝ) := by
  rw [dim, Fin.prod_univ_two, Ioi_fin2, Ioi_fin2', prod_singleton, prod_empty, mul_one]
  push_cast
  simp

theorem Ioi_fin3 : Ioi (0 : Fin 3) = {1, 2} := by decide
theorem Ioi_fin3' : Ioi (1 : Fin 3) = {2} := by decide
theorem Ioi_fin3'' : Ioi (2 : Fin 3) = ∅ := by decide

/-- `U(3)`: `dim = (p + 1)(q + 1)(p + q + 2)/2`, `p = λ₁ − λ₂`, `q = λ₂ − λ₃`. -/
theorem dim_three (lam : Fin 3 → ℤ) :
    dim lam = ((lam 0 - lam 1 + 1 : ℤ) : ℝ) * ((lam 1 - lam 2 + 1 : ℤ) : ℝ) *
      ((lam 0 - lam 2 + 2 : ℤ) : ℝ) / 2 := by
  rw [dim, Fin.prod_univ_three, Ioi_fin3, Ioi_fin3', Ioi_fin3'', prod_singleton, prod_empty,
    mul_one, prod_pair (by decide)]
  push_cast
  simp
  ring

/-! ### On the torus -/

theorem fourier_int (k : ℤ) (x : WeylUn.𝕋) : fourier k x = (fourier 1 x) ^ k := by
  have hne : fourier 1 x ≠ 0 := by
    intro h
    have := congrArg Complex.abs h
    rw [map_zero] at this
    have h1 : Complex.abs (fourier 1 x) = 1 := by
      rw [fourier_apply]; exact Circle.abs_coe _
    linarith
  induction k using Int.induction_on with
  | hz => rw [zpow_zero]; exact fourier_zero
  | hp k ih =>
    rw [fourier_add, ih, zpow_add_one₀ hne]
  | hn k ih =>
    have h0 : fourier (-(k : ℤ) - 1) x * fourier 1 x = fourier (-(k : ℤ)) x := by
      rw [← fourier_add]; ring_nf
    rw [ih] at h0
    rw [zpow_sub_one₀ hne, ← h0, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- The torus alternant of `WeylUn` is the field alternant at `zᵢ = e^{ixᵢ}`. -/
theorem torus_alt (α : Fin n → ℤ) (x : Fin n → WeylUn.𝕋) :
    WeylUn.alt α x = alt α (fun i => fourier 1 (x i)) := by
  unfold WeylUn.alt alt
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  exact prod_congr rfl fun i _ => fourier_int _ _

/-- **Weyl integration density**: `|a_ρ(e^{ix})|² = ∏_{i<j} |e^{ixⱼ} − e^{ixᵢ}|²`. -/
theorem weyl_density (x : Fin n → WeylUn.𝕋) :
    Complex.abs (WeylUn.alt (WeylUn.ρ n) x) ^ 2 =
      ∏ i, ∏ j ∈ Ioi i, Complex.abs (fourier 1 (x j) - fourier 1 (x i)) ^ 2 := by
  rw [torus_alt, denominator, _root_.map_mul]
  have hs : Complex.abs ((Perm.sign (Fin.revPerm : Perm (Fin n)) : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm : Perm (Fin n))) with h | h <;>
      simp [h]
  rw [hs, one_mul, _root_.map_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [_root_.map_prod, ← prod_pow]

end FormalPhys.WeylDimension
