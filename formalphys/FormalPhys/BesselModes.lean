import Mathlib

/-!
# Inflationary modes for every index that is not a negative integer, by Frobenius series

`HankelModes.lean` solves the Mukhanov–Sasaki equation
`v'' + (k² − (ν² − 1/4)/τ²) v = 0` in closed form for half-integer `ν`. For general `ν` the
solutions are Bessel functions. Mathlib has no Bessel functions, so they are built here from
their power series.

* `c`: the coefficients `c₀ = 1`, `c_{j+1} = −c_j / (4(j+1)(j+1+ν))`, with
  `|c_j| ≤ M_ν/j!` whenever `ν` is not a negative integer (`c_bound`).
* `u`, `u₁`, `u₂`: the entire series `u(z) = Σ c_j z^j` and its termwise derivatives,
  which converge for every `z` (`summable_f0`, `summable_f1`, `summable_f2`).
* `hasDerivAt_u`, `hasDerivAt_u₁`: termwise differentiation (`u' = u₁`, `u₁' = u₂`), via
  `hasDerivAt_tsum_of_isPreconnected` on balls.
* `kummer`: `z u₂ + (ν + 1) u₁ + u/4 = 0`, by reindexing the series.
* `mode_equation`: `v(τ) = τ^{ν+1/2} u(k²τ²)` solves the Mukhanov–Sasaki equation for every
  `τ > 0`, `k` and real `ν ≥ 0`. (Up to normalization `v = √τ J_ν(kτ)`.)
-/

noncomputable section

open Real Filter Topology Metric

namespace FormalPhys.BesselModes

variable (ν : ℝ)

/-- The series coefficients. -/
def c : ℕ → ℝ
  | 0 => 1
  | j + 1 => -c j / (4 * (j + 1) * (j + 1 + ν))

variable {ν}

/-- Admissible indices: `ν` is not a negative integer, so no denominator `j + 1 + ν`
vanishes. This holds for every `ν ≥ 0` (`adm_of_nonneg`) and for `−ν` whenever `ν` is not a
positive integer, which gives the second solution `τ^{1/2−ν} u_{−ν}`. -/
def Adm (ν : ℝ) : Prop := ∀ j : ℕ, (j : ℝ) + 1 + ν ≠ 0

theorem adm_of_nonneg (hν : 0 ≤ ν) : Adm ν := fun j => by positivity

lemma adm_ne (hν : Adm ν) (j : ℕ) : (j : ℝ) + 1 + ν ≠ 0 := hν j

variable (ν) in
/-- The cutoff beyond which the coefficients decay like `1/j!`. -/
def N : ℕ := ⌈|ν|⌉₊

variable (ν) in
/-- The constant in `|c_j| ≤ M/j!`. -/
def M : ℝ := ∑ j ∈ Finset.range (N ν + 1), |c ν j| * j.factorial

lemma M_nonneg : 0 ≤ M ν := Finset.sum_nonneg fun j _ => by positivity

theorem c_bound' (hν : Adm ν) (j : ℕ) : |c ν j| * j.factorial ≤ M ν := by
  induction j with
  | zero =>
    exact Finset.single_le_sum (f := fun j => |c ν j| * (j.factorial : ℝ))
      (fun j _ => by positivity) (by simp)
  | succ j ih =>
    by_cases hj : j + 1 ≤ N ν
    · exact Finset.single_le_sum (f := fun j => |c ν j| * (j.factorial : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.2 (by omega))
    · have hN : (N ν : ℝ) ≤ j := by exact_mod_cast (by omega : N ν ≤ j)
      have hνN : |ν| ≤ N ν := Nat.le_ceil _
      have hbig : 1 ≤ (j : ℝ) + 1 + ν := by
        have := neg_abs_le ν; linarith
      have hpos : (0 : ℝ) < 4 * (j + 1) * (j + 1 + ν) := by positivity
      rw [c, abs_div, abs_neg, abs_of_pos hpos, Nat.factorial_succ]
      push_cast
      have hf : (0 : ℝ) ≤ |c ν j| * j.factorial := by positivity
      calc |c ν j| / (4 * (j + 1) * (j + 1 + ν)) * ((j + 1) * j.factorial)
          = (|c ν j| * j.factorial) / (4 * (j + 1 + ν)) := by field_simp; ring
        _ ≤ (|c ν j| * j.factorial) / 1 :=
            div_le_div_of_nonneg_left hf one_pos (by linarith)
        _ ≤ M ν := by rw [div_one]; exact ih

theorem c_bound (hν : Adm ν) (j : ℕ) : |c ν j| ≤ M ν / j.factorial := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j)]; exact c_bound' hν j

/-- The terms of `u`, `u₁ = u'`, `u₂ = u''`. -/
def f0 (j : ℕ) (z : ℝ) : ℝ := c ν j * z ^ j
def f1 (j : ℕ) (z : ℝ) : ℝ := c ν j * (j * z ^ (j - 1))
def f2 (j : ℕ) (z : ℝ) : ℝ := c ν j * (j * (((j - 1 : ℕ) : ℝ) * z ^ (j - 1 - 1)))

variable (ν)
def u (z : ℝ) : ℝ := ∑' j, f0 (ν := ν) j z
def u₁ (z : ℝ) : ℝ := ∑' j, f1 (ν := ν) j z
def u₂ (z : ℝ) : ℝ := ∑' j, f2 (ν := ν) j z
variable {ν}

lemma pow_bound1 (j : ℕ) {a : ℝ} (ha : 1 ≤ a) : (j : ℝ) * a ^ (j - 1) ≤ (2 * a) ^ j := by
  have h1 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow j).le
  have h2 : a ^ (j - 1) ≤ a ^ j := pow_le_pow_right ha (Nat.sub_le j 1)
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma pow_bound2 (j : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (j : ℝ) * (((j - 1 : ℕ) : ℝ) * a ^ (j - 1 - 1)) ≤ (4 * a) ^ j := by
  have h1 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow j).le
  have h1' : ((j - 1 : ℕ) : ℝ) ≤ 2 ^ j := by
    have : j - 1 ≤ j := Nat.sub_le j 1
    exact le_trans (by exact_mod_cast this) h1
  have h2 : a ^ (j - 1 - 1) ≤ a ^ j := pow_le_pow_right ha (by omega)
  rw [mul_pow, show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  have := mul_le_mul h1' h2 (by positivity) (by positivity)
  calc (j : ℝ) * (((j - 1 : ℕ) : ℝ) * a ^ (j - 1 - 1)) ≤ 2 ^ j * (2 ^ j * a ^ j) :=
        mul_le_mul h1 this (by positivity) (by positivity)
    _ = 2 ^ j * 2 ^ j * a ^ j := by ring

lemma summable_exp_series (b : ℝ) : Summable fun j : ℕ => b ^ j / j.factorial :=
  Real.summable_pow_div_factorial b

lemma f1_le (hν : Adm ν) (j : ℕ) {y R : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ R) :
    ‖f1 (ν := ν) j y‖ ≤ M ν * ((2 * R) ^ j / j.factorial) := by
  rw [Real.norm_eq_abs, f1, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have hc := c_bound hν j
  have h : (j : ℝ) * |y| ^ (j - 1) ≤ (2 * R) ^ j :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (abs_nonneg _) hy _) (by positivity))
      (pow_bound1 j hR)
  calc |c ν j| * ((j : ℝ) * |y| ^ (j - 1)) ≤ (M ν / j.factorial) * (2 * R) ^ j :=
        mul_le_mul hc h (by positivity) (div_nonneg M_nonneg (by positivity))
    _ = M ν * ((2 * R) ^ j / j.factorial) := by ring

lemma f2_le (hν : Adm ν) (j : ℕ) {y R : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ R) :
    ‖f2 (ν := ν) j y‖ ≤ M ν * ((4 * R) ^ j / j.factorial) := by
  rw [Real.norm_eq_abs, f2, abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
  have hc := c_bound hν j
  have h : (j : ℝ) * (((j - 1 : ℕ) : ℝ) * |y| ^ (j - 1 - 1)) ≤ (4 * R) ^ j :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left (abs_nonneg _) hy _) (by positivity)) (by positivity)) (pow_bound2 j hR)
  calc |c ν j| * ((j : ℝ) * (((j - 1 : ℕ) : ℝ) * |y| ^ (j - 1 - 1)))
        ≤ (M ν / j.factorial) * (4 * R) ^ j :=
          mul_le_mul hc h (by positivity) (div_nonneg M_nonneg (by positivity))
    _ = M ν * ((4 * R) ^ j / j.factorial) := by ring

lemma f0_le (hν : Adm ν) (j : ℕ) (y : ℝ) :
    ‖f0 (ν := ν) j y‖ ≤ M ν * (|y| ^ j / j.factorial) := by
  rw [Real.norm_eq_abs, f0, abs_mul, abs_pow]
  calc |c ν j| * |y| ^ j ≤ (M ν / j.factorial) * |y| ^ j :=
        mul_le_mul_of_nonneg_right (c_bound hν j) (by positivity)
    _ = M ν * (|y| ^ j / j.factorial) := by ring

theorem summable_f0 (hν : Adm ν) (z : ℝ) : Summable fun j => f0 (ν := ν) j z :=
  Summable.of_norm_bounded _ ((summable_exp_series |z|).mul_left (M ν)) fun j => f0_le hν j z

theorem summable_f1 (hν : Adm ν) (z : ℝ) : Summable fun j => f1 (ν := ν) j z :=
  Summable.of_norm_bounded _ ((summable_exp_series (2 * (|z| + 1))).mul_left (M ν))
    fun j => f1_le hν j (by linarith [abs_nonneg z]) (by linarith)

theorem summable_f2 (hν : Adm ν) (z : ℝ) : Summable fun j => f2 (ν := ν) j z :=
  Summable.of_norm_bounded _ ((summable_exp_series (4 * (|z| + 1))).mul_left (M ν))
    fun j => f2_le hν j (by linarith [abs_nonneg z]) (by linarith)

lemma hasDerivAt_f0 (j : ℕ) (y : ℝ) : HasDerivAt (f0 (ν := ν) j) (f1 (ν := ν) j y) y :=
  (hasDerivAt_pow j y).const_mul (c ν j)

lemma hasDerivAt_f1 (j : ℕ) (y : ℝ) : HasDerivAt (f1 (ν := ν) j) (f2 (ν := ν) j y) y :=
  ((hasDerivAt_pow (j - 1) y).const_mul (j : ℝ)).const_mul (c ν j)

/-- `u' = u₁`. -/
theorem hasDerivAt_u (hν : Adm ν) (z : ℝ) : HasDerivAt (u ν) (u₁ ν z) z := by
  set R := |z| + 1 with hRdef
  have hR : 1 ≤ R := by rw [hRdef]; linarith [abs_nonneg z]
  refine hasDerivAt_tsum_of_isPreconnected ((summable_exp_series (2 * R)).mul_left (M ν)) isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun j y _ => hasDerivAt_f0 j y)
    (fun j y hy => f1_le hν j hR ?_) (mem_ball_self (by linarith)) (summable_f0 hν 0) ?_
  · rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy.le
  · rw [mem_ball, dist_zero_right, Real.norm_eq_abs, hRdef]; linarith

/-- `u₁' = u₂`. -/
theorem hasDerivAt_u₁ (hν : Adm ν) (z : ℝ) : HasDerivAt (u₁ ν) (u₂ ν z) z := by
  set R := |z| + 1 with hRdef
  have hR : 1 ≤ R := by rw [hRdef]; linarith [abs_nonneg z]
  refine hasDerivAt_tsum_of_isPreconnected ((summable_exp_series (4 * R)).mul_left (M ν)) isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun j y _ => hasDerivAt_f1 j y)
    (fun j y hy => f2_le hν j hR ?_) (mem_ball_self (by linarith)) (summable_f1 hν 0) ?_
  · rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hy; exact hy.le
  · rw [mem_ball, dist_zero_right, Real.norm_eq_abs, hRdef]; linarith

/-- **Kummer-type equation** `z u'' + (ν + 1) u' + u/4 = 0`. -/
theorem kummer (hν : Adm ν) (z : ℝ) : z * u₂ ν z + (ν + 1) * u₁ ν z + u ν z / 4 = 0 := by
  set g : ℕ → ℝ := fun j => c ν j * (j * (j + ν)) * z ^ (j - 1)
  have hterm : ∀ j, z * f2 (ν := ν) j z + (ν + 1) * f1 (ν := ν) j z = g j := by
    intro j
    rcases j with _ | _ | j
    · simp [f1, f2, g]
    · simp [f1, f2, g]; ring
    · simp only [f1, f2, g, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
  have hs2 := (summable_f2 hν z).mul_left z
  have hs1 := (summable_f1 hν z).mul_left (ν + 1)
  have hsg : Summable g := by
    have := hs2.add hs1
    exact this.congr hterm
  have e1 : z * u₂ ν z + (ν + 1) * u₁ ν z = ∑' j, g j := by
    rw [u₂, u₁, ← tsum_mul_left, ← tsum_mul_left, ← tsum_add hs2 hs1]
    exact tsum_congr hterm
  have e2 : ∑' j, g j = ∑' j, g (j + 1) := by
    rw [tsum_eq_zero_add hsg]; simp [g]
  have e3 : ∀ j, g (j + 1) = -(f0 (ν := ν) j z) / 4 := by
    intro j
    simp only [g, f0, c, Nat.add_sub_cancel]
    have hpos : (4 : ℝ) * (j + 1) * (j + 1 + ν) ≠ 0 :=
      mul_ne_zero (by positivity) (adm_ne hν j)
    push_cast
    field_simp
    ring
  rw [e1, e2, tsum_congr e3, tsum_div_const, tsum_neg, u]
  ring

/-- The mode function `v(τ) = τ^{ν+1/2} u(k²τ²)`. -/
def v (n k τ : ℝ) : ℝ := τ ^ (n + 1 / 2) * u n (k ^ 2 * τ ^ 2)

/-- The first derivative of the mode on `τ > 0`. -/
theorem hasDerivAt_v (hν : Adm ν) (k s : ℝ) (hs : 0 < s) : HasDerivAt (v ν k)
    ((ν + 1 / 2) * s ^ (ν + 1 / 2 - 1) * u ν (k ^ 2 * s ^ 2)
      + 2 * k ^ 2 * s ^ (ν + 1 / 2 + 1) * u₁ ν (k ^ 2 * s ^ 2)) s := by
  have ha : HasDerivAt (fun s : ℝ => s ^ (ν + 1 / 2)) ((ν + 1 / 2) * s ^ (ν + 1 / 2 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hin : HasDerivAt (fun s : ℝ => k ^ 2 * s ^ 2) (k ^ 2 * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (k ^ 2)
  have hb := (hasDerivAt_u hν (k ^ 2 * s ^ 2)).comp s hin
  convert ha.mul hb using 1
  rw [Real.rpow_add_one hs.ne']
  simp only [Function.comp]
  ring

/-- **The Mukhanov–Sasaki equation for every `ν ≥ 0`:**
`v'' + (k² − (ν² − 1/4)/τ²) v = 0` for `τ > 0`. -/
theorem mode_equation (hν : Adm ν) (k τ : ℝ) (hτ : 0 < τ) :
    ∃ v' v'' : ℝ, HasDerivAt (v ν k) v' τ ∧
      (∀ᶠ s in 𝓝 τ, HasDerivAt (v ν k) (deriv (v ν k) s) s) ∧
      HasDerivAt (deriv (v ν k)) v'' τ ∧
      v'' + (k ^ 2 - (ν ^ 2 - 1 / 4) / τ ^ 2) * v ν k τ = 0 := by
  set p := ν + 1 / 2 with hpdef
  have hpow : ∀ n : ℕ, τ ^ (p - 2 + n) = τ ^ (p - 2) * τ ^ n := fun n => by
    rw [Real.rpow_add hτ, Real.rpow_natCast]
  have hT1 : τ ^ (p - 1) = τ ^ (p - 2) * τ := by
    rw [show p - 1 = p - 2 + (1 : ℕ) by push_cast; ring, hpow, pow_one]
  have hT0 : τ ^ p = τ ^ (p - 2) * τ ^ 2 := by
    rw [show p = p - 2 + (2 : ℕ) by push_cast; ring, hpow]; congr 2; ring
  have hT3 : τ ^ (p + 1) = τ ^ (p - 2) * τ ^ 3 := by
    rw [show p + 1 = p - 2 + (3 : ℕ) by push_cast; ring, hpow]
  have hT4 : τ ^ (p + 2) = τ ^ (p - 2) * τ ^ 4 := by
    rw [show p + 2 = p - 2 + (4 : ℕ) by push_cast; ring, hpow]
  -- first derivative on `τ > 0`
  have hd1 : ∀ s, 0 < s → HasDerivAt (v ν k)
      (p * s ^ (p - 1) * u ν (k ^ 2 * s ^ 2) + 2 * k ^ 2 * s ^ (p + 1) * u₁ ν (k ^ 2 * s ^ 2)) s := by
    intro s hs
    have ha : HasDerivAt (fun s : ℝ => s ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hin : HasDerivAt (fun s : ℝ => k ^ 2 * s ^ 2) (k ^ 2 * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (k ^ 2)
    have hb := (hasDerivAt_u hν (k ^ 2 * s ^ 2)).comp s hin
    convert ha.mul hb using 1
    rw [Real.rpow_add_one hs.ne']
    simp only [Function.comp]
    ring
  have hderiv : ∀ s, 0 < s → deriv (v ν k) s =
      p * s ^ (p - 1) * u ν (k ^ 2 * s ^ 2) + 2 * k ^ 2 * s ^ (p + 1) * u₁ ν (k ^ 2 * s ^ 2) :=
    fun s hs => (hd1 s hs).deriv
  refine ⟨_, ?v'', hd1 τ hτ, ?_, ?_, ?_⟩
  case v'' =>
    exact p * (p - 1) * τ ^ (p - 2) * u ν (k ^ 2 * τ ^ 2)
      + 2 * k ^ 2 * (2 * p + 1) * τ ^ p * u₁ ν (k ^ 2 * τ ^ 2)
      + 4 * k ^ 4 * τ ^ (p + 2) * u₂ ν (k ^ 2 * τ ^ 2)
  · filter_upwards [lt_mem_nhds hτ] with s hs
    rw [hderiv s hs]; exact hd1 s hs
  · have heq : deriv (v ν k) =ᶠ[𝓝 τ] fun s =>
        p * s ^ (p - 1) * u ν (k ^ 2 * s ^ 2) + 2 * k ^ 2 * s ^ (p + 1) * u₁ ν (k ^ 2 * s ^ 2) := by
      filter_upwards [lt_mem_nhds hτ] with s hs
      exact hderiv s hs
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have ha1 : HasDerivAt (fun s : ℝ => s ^ (p - 1)) ((p - 1) * τ ^ (p - 1 - 1)) τ :=
      Real.hasDerivAt_rpow_const (Or.inl hτ.ne')
    have ha2 : HasDerivAt (fun s : ℝ => s ^ (p + 1)) ((p + 1) * τ ^ (p + 1 - 1)) τ :=
      Real.hasDerivAt_rpow_const (Or.inl hτ.ne')
    have hin : HasDerivAt (fun s : ℝ => k ^ 2 * s ^ 2) (k ^ 2 * (2 * τ)) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_mul (k ^ 2)
    have hb0 := (hasDerivAt_u hν (k ^ 2 * τ ^ 2)).comp τ hin
    have hb1 := (hasDerivAt_u₁ hν (k ^ 2 * τ ^ 2)).comp τ hin
    have := ((ha1.const_mul p).mul hb0).add ((ha2.const_mul (2 * k ^ 2)).mul hb1)
    convert this using 1
    simp only [Function.comp]
    rw [show p - 1 - 1 = p - 2 by ring, show p + 1 - 1 = p by ring, hT1, hT3, hT4, hT0]
    ring
  · have hk := kummer hν (k ^ 2 * τ ^ 2)
    have hpp : p * (p - 1) = ν ^ 2 - 1 / 4 := by rw [hpdef]; ring
    set T := τ ^ (p - 2)
    set U := u ν (k ^ 2 * τ ^ 2)
    set U1 := u₁ ν (k ^ 2 * τ ^ 2)
    have hdiv : (ν ^ 2 - 1 / 4) / τ ^ 2 * (T * τ ^ 2 * U) = (ν ^ 2 - 1 / 4) * T * U := by
      field_simp; ring
    simp only [v]
    rw [hT0, hT4]
    linear_combination (4 * k ^ 2 * τ ^ 2 * T) * hk + (T * U) * hpp - hdiv
      + (4 * k ^ 2 * T * τ ^ 2 * U1) * hpdef

end FormalPhys.BesselModes
