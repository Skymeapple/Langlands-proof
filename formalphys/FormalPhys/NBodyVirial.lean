import Mathlib

/-!
# The gravitational `N`-body problem: energy, Lagrange–Jacobi and the virial theorem

`N` point masses `mᵢ` in any real inner-product space move under Newtonian gravity,
`mᵢ ẍᵢ = Σ_{j≠i} G mᵢ mⱼ (xⱼ − xᵢ)/‖xⱼ − xᵢ‖³`, without collisions (`Traj`).  With no
symmetry assumed:

* `virial_identity`: `Σᵢ ⟨xᵢ, Fᵢ⟩ = U`, gravity being homogeneous of degree `−1`;
* `energy_conservation`: `K + U` is constant, `K = ½Σ mᵢ‖ẋᵢ‖²`,
  `U = −½ Σ_{i≠j} G mᵢ mⱼ/‖xⱼ − xᵢ‖`;
* `lagrange_jacobi`: the moment of inertia `I = Σ mᵢ‖xᵢ‖²` has `İ = 2D` with
  `D = Σ mᵢ⟨xᵢ, ẋᵢ⟩` and `Ḋ = 2K + U`, so `Ï = 4K + 2U`;
* `virial_average`: if `|D| ≤ C` (a bound system), the time average of `2K + U` over `[0, T]`
  is at most `2C/T` in size: **`2⟨K⟩ + ⟨U⟩ → 0`**, the virial theorem behind halo
  virialization (`SphericalCollapse.virial_radius`);
* `bound_energy_nonpos`: a bound system has total energy `E ≤ 0`;
* `dispersal`: `Ï ≥ 2E` at all times, so for `E > 0` the moment of inertia is strictly
  convex and the system disperses.
-/

noncomputable section

open Finset Real intervalIntegral

namespace FormalPhys.NBodyVirial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : ℕ}

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

set_option linter.unusedSectionVars false

/-- `c_{ij} = G mᵢ mⱼ / ‖yⱼ − yᵢ‖³` (zero on the diagonal). -/
def c (G : ℝ) (m : Fin N → ℝ) (y : Fin N → E) (i j : Fin N) : ℝ :=
  if i = j then 0 else G * m i * m j / ‖y j - y i‖ ^ 3

/-- The gravitational force on body `i`. -/
def force (G : ℝ) (m : Fin N → ℝ) (y : Fin N → E) (i : Fin N) : E :=
  ∑ j, c G m y i j • (y j - y i)

/-- The potential energy. -/
def pot (G : ℝ) (m : Fin N → ℝ) (y : Fin N → E) : ℝ :=
  -(1 / 2) * ∑ i, ∑ j, if i = j then 0 else G * m i * m j * ‖y j - y i‖⁻¹

/-- The kinetic energy. -/
def kin (m : Fin N → ℝ) (w : Fin N → E) : ℝ := (1 / 2) * ∑ i, m i * ⟪w i, w i⟫

/-- The moment of inertia. -/
def inertia (m : Fin N → ℝ) (y : Fin N → E) : ℝ := ∑ i, m i * ⟪y i, y i⟫

/-- The virial `D = Σ mᵢ⟨xᵢ, ẋᵢ⟩`. -/
def vir (m : Fin N → ℝ) (y w : Fin N → E) : ℝ := ∑ i, m i * ⟪y i, w i⟫

theorem c_symm (G : ℝ) (m : Fin N → ℝ) (y : Fin N → E) (i j : Fin N) :
    c G m y i j = c G m y j i := by
  unfold c
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev]; ring

/-- **Virial identity**: `Σᵢ ⟨yᵢ, Fᵢ⟩ = U` for collision-free configurations. -/
theorem virial_identity (G : ℝ) (m : Fin N → ℝ) (y : Fin N → E)
    (hd : ∀ i j, i ≠ j → y i ≠ y j) : ∑ i, ⟪y i, force G m y i⟫ = pot G m y := by
  have h1 : ∑ i, ⟪y i, force G m y i⟫ = ∑ i, ∑ j, c G m y i j * ⟪y i, y j - y i⟫ := by
    unfold force
    simp only [inner_sum, real_inner_smul_right]
  have h2 : ∑ i, ∑ j, c G m y i j * ⟪y i, y j - y i⟫ =
      ∑ i, ∑ j, c G m y i j * ⟪y j, y i - y j⟫ := by
    rw [sum_comm]
    simp only [c_symm G m y _ _]
  have h3 : ∀ i j, c G m y i j * ⟪y i, y j - y i⟫ + c G m y i j * ⟪y j, y i - y j⟫ =
      -2 * (if i = j then 0 else G * m i * m j * ‖y j - y i‖⁻¹) / 2 * 2 / 2 * 1 := by
    intro i j
    unfold c
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg h]
      have hn : ‖y j - y i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hd j i (Ne.symm h)))
      have e : ⟪y i, y j - y i⟫ + ⟪y j, y i - y j⟫ = -‖y j - y i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_right, inner_sub_left, real_inner_comm (y i) (y j)]
        ring
      rw [← mul_add, e]
      field_simp
      ring
  rw [h1]
  have h4 : 2 * ∑ i, ∑ j, c G m y i j * ⟪y i, y j - y i⟫ =
      ∑ i, ∑ j, (c G m y i j * ⟪y i, y j - y i⟫ + c G m y i j * ⟪y j, y i - y j⟫) := by
    simp only [sum_add_distrib]
    rw [← h2]; ring
  simp only [h3] at h4
  unfold pot
  simp only [mul_one, div_mul_cancel₀ _ (two_ne_zero' ℝ)] at h4
  have h5 : ∑ i, ∑ j, -2 * (if i = j then 0 else G * m i * m j * ‖y j - y i‖⁻¹) / 2 =
      -∑ i, ∑ j, (if i = j then 0 else G * m i * m j * ‖y j - y i‖⁻¹) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [h5] at h4
  linarith

/-! ### Trajectories -/

/-- A collision-free solution of the `N`-body equations. -/
structure Traj (G : ℝ) (m : Fin N → ℝ) where
  x : Fin N → ℝ → E
  v : Fin N → ℝ → E
  a : Fin N → ℝ → E
  hx : ∀ i t, HasDerivAt (x i) (v i t) t
  hv : ∀ i t, HasDerivAt (v i) (a i t) t
  distinct : ∀ t i j, i ≠ j → x i t ≠ x j t
  newton : ∀ t i, m i • a i t = force G m (fun j => x j t) i

variable {G : ℝ} {m : Fin N → ℝ} (S : Traj (E := E) G m)

/-- Position, velocity snapshots. -/
def X (t : ℝ) : Fin N → E := fun i => S.x i t
def V (t : ℝ) : Fin N → E := fun i => S.v i t

theorem hasDerivAt_inv_norm {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t)
    (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖⁻¹) (-(⟪f t, f'⟫ / ‖f t‖ ^ 3)) t := by
  have hn : ‖f t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hi : ⟪f t, f t⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hn
  have h1 := ((hf.inner ℝ hf).sqrt hi)
  have hs : ∀ s, √⟪f s, f s⟫ = ‖f s‖ := fun s => (norm_eq_sqrt_real_inner _).symm
  simp only [hs] at h1
  have h2 := h1.inv hn
  convert h2 using 1
  rw [real_inner_comm f' (f t)]
  field_simp
  ring

theorem hasDerivAt_pot (t : ℝ) :
    HasDerivAt (fun s => pot G m (X S s))
      ((1 / 2) * ∑ i, ∑ j, c G m (X S t) i j * ⟪S.x j t - S.x i t, S.v j t - S.v i t⟫) t := by
  unfold pot
  have hsum : HasDerivAt (fun s => ∑ i, ∑ j,
      (if i = j then (0 : ℝ) else G * m i * m j * ‖S.x j s - S.x i s‖⁻¹))
      (∑ i, ∑ j, -(c G m (X S t) i j * ⟪S.x j t - S.x i t, S.v j t - S.v i t⟫)) t := by
    apply HasDerivAt.sum; intro i _
    apply HasDerivAt.sum; intro j _
    by_cases h : i = j
    · subst h; simp only [if_true, c]; simpa using hasDerivAt_const t (0 : ℝ)
    · simp only [if_neg h, c, X]
      have hd := hasDerivAt_inv_norm ((S.hx j t).sub (S.hx i t))
        (sub_ne_zero.2 (S.distinct t j i (Ne.symm h)))
      convert hd.const_mul (G * m i * m j) using 1
      ring
  convert hsum.const_mul (-(1 / 2)) using 1
  simp only [sum_neg_distrib]
  ring

theorem hasDerivAt_kin (t : ℝ) :
    HasDerivAt (fun s => kin m (V S s)) (∑ i, ⟪S.v i t, m i • S.a i t⟫) t := by
  unfold kin V
  have h : HasDerivAt (fun s => ∑ i, m i * ⟪S.v i s, S.v i s⟫)
      (∑ i, m i * (⟪S.v i t, S.a i t⟫ + ⟪S.a i t, S.v i t⟫)) t := by
    apply HasDerivAt.sum; intro i _
    exact ((S.hv i t).inner ℝ (S.hv i t)).const_mul (m i)
  convert h.const_mul (1 / 2) using 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm (S.a i t)]
  ring

/-- **Energy conservation**: `d/dt (K + U) = 0`. -/
theorem energy_deriv (t : ℝ) :
    HasDerivAt (fun s => kin m (V S s) + pot G m (X S s)) 0 t := by
  convert (hasDerivAt_kin S t).add (hasDerivAt_pot S t) using 1
  simp only [S.newton t, force, inner_sum, real_inner_smul_right]
  set A := ∑ i, ∑ j, c G m (X S t) i j * ⟪S.v i t, S.x j t - S.x i t⟫
  have hB : ∑ i, ∑ j, c G m (X S t) i j * ⟪S.x j t - S.x i t, S.v j t⟫ = -A := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [c_symm, real_inner_comm, ← neg_sub, inner_neg_right]
    ring
  have e : ∑ i, ∑ j, c G m (X S t) i j * ⟪S.x j t - S.x i t, S.v j t - S.v i t⟫ =
      ∑ i, ∑ j, c G m (X S t) i j * ⟪S.x j t - S.x i t, S.v j t⟫ - A := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sub_right, real_inner_comm (S.v i t)]
    ring
  show (0 : ℝ) = A + 1 / 2 * _
  rw [e, hB]; ring

theorem energy_conservation (t : ℝ) :
    kin m (V S t) + pot G m (X S t) = kin m (V S 0) + pot G m (X S 0) :=
  is_const_of_deriv_eq_zero (fun s => (energy_deriv S s).differentiableAt)
    (fun s => (energy_deriv S s).deriv) t 0

/-! ### Lagrange–Jacobi -/

theorem hasDerivAt_inertia (t : ℝ) :
    HasDerivAt (fun s => inertia m (X S s)) (2 * vir m (X S t) (V S t)) t := by
  unfold inertia vir X V
  have h : HasDerivAt (fun s => ∑ i, m i * ⟪S.x i s, S.x i s⟫)
      (∑ i, m i * (⟪S.x i t, S.v i t⟫ + ⟪S.v i t, S.x i t⟫)) t := by
    apply HasDerivAt.sum; intro i _
    exact ((S.hx i t).inner ℝ (S.hx i t)).const_mul (m i)
  convert h using 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (S.v i t)]
  ring

/-- `Ḋ = 2K + U`. -/
theorem hasDerivAt_vir (t : ℝ) :
    HasDerivAt (fun s => vir m (X S s) (V S s))
      (2 * kin m (V S t) + pot G m (X S t)) t := by
  unfold vir
  have h : HasDerivAt (fun s => ∑ i, m i * ⟪X S s i, V S s i⟫)
      (∑ i, m i * (⟪S.x i t, S.a i t⟫ + ⟪S.v i t, S.v i t⟫)) t := by
    apply HasDerivAt.sum; intro i _
    exact ((S.hx i t).inner ℝ (S.hv i t)).const_mul (m i)
  convert h using 1
  rw [← virial_identity G m (X S t) (S.distinct t)]
  have hF : ∀ x, ⟪S.x x t, force G m (X S t) x⟫ = m x * ⟪S.x x t, S.a x t⟫ := by
    intro x; rw [← real_inner_smul_right]; congr 1; exact (S.newton t x).symm
  unfold kin
  simp only [X, V, mul_add, sum_add_distrib] at hF ⊢
  simp only [hF, mul_sum]
  ring_nf

/-- **Lagrange–Jacobi**: `Ï = 4K + 2U`. -/
theorem lagrange_jacobi (t : ℝ) :
    HasDerivAt (fun s => 2 * vir m (X S s) (V S s))
      (4 * kin m (V S t) + 2 * pot G m (X S t)) t := by
  convert (hasDerivAt_vir S t).const_mul 2 using 1; ring

/-! ### The virial theorem -/

theorem continuous_virDeriv :
    Continuous fun t => 2 * kin m (V S t) + pot G m (X S t) :=
  continuous_iff_continuousAt.2 fun t =>
    (((hasDerivAt_kin S t).continuousAt.const_mul 2).add (hasDerivAt_pot S t).continuousAt)

theorem integral_virDeriv (T : ℝ) :
    ∫ t in (0)..T, (2 * kin m (V S t) + pot G m (X S t)) =
      vir m (X S T) (V S T) - vir m (X S 0) (V S 0) :=
  integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_vir S t)
    ((continuous_virDeriv S).intervalIntegrable _ _)

/-- **Virial theorem**: for a bound system (`|D| ≤ C`), `|⟨2K + U⟩_T| ≤ 2C/T`. -/
theorem virial_average {C : ℝ} (hC : ∀ t, |vir m (X S t) (V S t)| ≤ C) {T : ℝ} (hT : 0 < T) :
    |(1 / T) * ∫ t in (0)..T, (2 * kin m (V S t) + pot G m (X S t))| ≤ 2 * C / T := by
  rw [integral_virDeriv, _root_.abs_mul, abs_of_pos (one_div_pos.2 hT)]
  have h := abs_sub (vir m (X S T) (V S T)) (vir m (X S 0) (V S 0))
  rw [one_div_mul_eq_div, div_le_div_right hT]
  linarith [hC T, hC 0]

theorem virial_tendsto {C : ℝ} (hC : ∀ t, |vir m (X S t) (V S t)| ≤ C) :
    Filter.Tendsto (fun T => (1 / T) * ∫ t in (0)..T, (2 * kin m (V S t) + pot G m (X S t)))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun T : ℝ => 2 * C / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with T hT
  exact virial_average S hC hT

theorem kin_nonneg (hm : ∀ i, 0 ≤ m i) (w : Fin N → E) : 0 ≤ kin m w := by
  unfold kin
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (hm i) real_inner_self_nonneg)

/-- A bound system has total energy `E ≤ 0`. -/
theorem bound_energy_nonpos (hm : ∀ i, 0 ≤ m i) {C : ℝ}
    (hC : ∀ t, |vir m (X S t) (V S t)| ≤ C) :
    kin m (V S 0) + pot G m (X S 0) ≤ 0 := by
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = kin m (V S 0) + pot G m (X S 0) := ⟨_, rfl⟩
  rw [← hE₀]
  have hfun : (fun t => 2 * kin m (V S t) + pot G m (X S t)) =
      fun t => kin m (V S t) + E₀ := by
    funext t; linarith [energy_conservation S t]
  have key : ∀ T, 0 < T → E₀ * T ≤ 2 * C := by
    intro T hT
    have h1 : ∫ _ in (0)..T, (E₀ : ℝ) ≤ ∫ t in (0)..T, (kin m (V S t) + E₀) := by
      apply integral_mono_on hT.le intervalIntegrable_const
      · rw [← hfun]; exact (continuous_virDeriv S).intervalIntegrable _ _
      · intro t _; linarith [kin_nonneg hm (V S t)]
    rw [← hfun, integral_virDeriv, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h := abs_sub (vir m (X S T) (V S T)) (vir m (X S 0) (V S 0))
    have h2 := le_abs_self (vir m (X S T) (V S T) - vir m (X S 0) (V S 0))
    linarith [hC T, hC 0]
  by_contra hpos
  push_neg at hpos
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have := key ((2 * C + 1) / E₀) (div_pos (by linarith) hpos)
  rw [mul_div_cancel₀ _ hpos.ne'] at this
  linarith

/-- **Dispersal**: `Ï = 4K + 2U ≥ 2E`. -/
theorem dispersal (hm : ∀ i, 0 ≤ m i) (t : ℝ) :
    2 * (kin m (V S 0) + pot G m (X S 0)) ≤ 4 * kin m (V S t) + 2 * pot G m (X S t) := by
  rw [← energy_conservation S t]
  linarith [kin_nonneg hm (V S t)]

end FormalPhys.NBodyVirial
