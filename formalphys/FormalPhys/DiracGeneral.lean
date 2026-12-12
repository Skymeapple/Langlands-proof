import Mathlib

/-!
# Relativistic hydrogen: Dirac–Coulomb states for every radial quantum number

`DiracHydrogen`, `DiracNodes` and `DiracNodes2` treat `n_r = 0, 1, 2` with explicit
coefficients. Here every `n_r = N ≥ 1` is handled at once, without confluent hypergeometric
functions. With `a = Zα > 0`, `κ² > a²`, `γ = √(κ² − a²)`, `Γ = γ + N`, `S = √(Γ² + a²)`,
the Sommerfeld energy is `E = mΓ/S` and the decay rate `λ = ma/S`. The ansatz

  `G = r^γ e^{−λr} Σ_{j ≤ N} A_j r^j`,  `F = r^γ e^{−λr} Σ_{j ≤ N} B_j r^j`

turns the radial Dirac equations
`G' + κG/r − (E + m + a/r)F = 0`, `F' − κF/r + (E − m + a/r)G = 0`
into a two-term recursion for `(A_j, B_j)` plus two termination conditions.

* `coef`: the recursion, solved level by level; its `2 × 2` systems have determinant
  `j(2γ + j) ≠ 0` (`det_pos`), with `(A₀, B₀) = (a, γ + κ)` (`level_zero`, `level_succ`).
* `termination`: at the Sommerfeld energy the series stops: `λA_N + (E + m)B_N = 0` and
  `λB_N − (E − m)A_N = 0`. The proof combines the two level-`N` equations so that the
  lower coefficients cancel (this uses `λ² = m² − E²`), and uses `S > |κ|` and `S > Γ`.
* `telescope`: the bookkeeping identity that reduces the ODE residuals to the recursion.
* `radial_dirac`: `G` and `F` solve both radial Dirac equations for every `N ≥ 1`, with
  `A₀ = a ≠ 0` (`A_zero`), so the solution is nontrivial.
-/

noncomputable section

open Real Finset

namespace FormalPhys.DiracGeneral

/-- **Telescoping:** `Σ c_j r^j − Σ d_j r^{j+1}` regrouped by powers of `r`. -/
theorem telescope (c d : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    ∑ j ∈ range (N + 1), c j * r ^ j - ∑ j ∈ range (N + 1), d j * r ^ (j + 1) =
      c 0 + ∑ j ∈ range N, (c (j + 1) - d j) * r ^ (j + 1) - d N * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (fun j => c j * r ^ j), sum_range_succ (fun j => d j * r ^ (j + 1)),
      sum_range_succ (fun j => (c (j + 1) - d j) * r ^ (j + 1))]
    linear_combination ih

variable (m a k : ℝ) (N : ℕ)

def γ : ℝ := √(k ^ 2 - a ^ 2)
def Γ : ℝ := γ a k + N
def S : ℝ := √(Γ a k N ^ 2 + a ^ 2)
/-- The Sommerfeld–Dirac energy for radial quantum number `N`. -/
def E : ℝ := m * Γ a k N / S a k N
/-- The decay rate `λ = √(m² − E²)`. -/
def L : ℝ := m * a / S a k N

/-- The determinant of the level-`j` system. -/
def det (j : ℕ) : ℝ := (γ a k + j + k) * (γ a k + j - k) + a ^ 2

/-- The coefficients `(A_j, B_j)`, solved level by level. -/
def coef : ℕ → ℝ × ℝ
  | 0 => (a, γ a k + k)
  | j + 1 =>
    let A := (coef j).1
    let B := (coef j).2
    let u := L m a k N * A + (E m a k N + m) * B
    let v := L m a k N * B - (E m a k N - m) * A
    (((γ a k + (j + 1 : ℕ) - k) * u + a * v) / det a k (j + 1),
      ((γ a k + (j + 1 : ℕ) + k) * v - a * u) / det a k (j + 1))

def A (j : ℕ) : ℝ := (coef m a k N j).1
def B (j : ℕ) : ℝ := (coef m a k N j).2

/-- The polynomial parts. -/
def PA (r : ℝ) : ℝ := ∑ j ∈ range (N + 1), A m a k N j * r ^ j
def PB (r : ℝ) : ℝ := ∑ j ∈ range (N + 1), B m a k N j * r ^ j
def PA' (r : ℝ) : ℝ := ∑ j ∈ range (N + 1), A m a k N j * (j * r ^ (j - 1))
def PB' (r : ℝ) : ℝ := ∑ j ∈ range (N + 1), B m a k N j * (j * r ^ (j - 1))

/-- The radial functions. -/
def G (r : ℝ) : ℝ := r ^ γ a k * exp (-L m a k N * r) * PA m a k N r
def F (r : ℝ) : ℝ := r ^ γ a k * exp (-L m a k N * r) * PB m a k N r

variable {m a k N}

lemma γ_sq (hak : a ^ 2 < k ^ 2) : γ a k ^ 2 = k ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
lemma γ_nonneg : 0 ≤ γ a k := Real.sqrt_nonneg _

lemma det_pos (hak : a ^ 2 < k ^ 2) (j : ℕ) (hj : 1 ≤ j) : 0 < det a k j := by
  have h := γ_sq hak
  have hg := γ_nonneg (a := a) (k := k)
  have : det a k j = j * (2 * γ a k + j) := by unfold det; linear_combination h
  rw [this]; positivity

theorem A_zero : A m a k N 0 = a := rfl

/-- The level-`0` equations. -/
theorem level_zero (hak : a ^ 2 < k ^ 2) :
    (γ a k + k) * A m a k N 0 - a * B m a k N 0 = 0 ∧
      (γ a k - k) * B m a k N 0 + a * A m a k N 0 = 0 := by
  have h := γ_sq hak
  simp only [A, B, coef]
  constructor
  · ring
  · linear_combination h

/-- The level-`(j+1)` equations of the recursion. -/
theorem level_succ (hak : a ^ 2 < k ^ 2) (j : ℕ) :
    (γ a k + (j + 1 : ℕ) + k) * A m a k N (j + 1) - L m a k N * A m a k N j
        - (E m a k N + m) * B m a k N j - a * B m a k N (j + 1) = 0 ∧
      (γ a k + (j + 1 : ℕ) - k) * B m a k N (j + 1) - L m a k N * B m a k N j
        + (E m a k N - m) * A m a k N j + a * A m a k N (j + 1) = 0 := by
  have hd := (det_pos hak (j + 1) (by omega)).ne'
  simp only [A, B, coef]
  set g := γ a k
  set Lr := L m a k N
  set En := E m a k N
  set A0 := (coef m a k N j).1
  set B0 := (coef m a k N j).2
  set n : ℝ := ((j + 1 : ℕ) : ℝ)
  have hdet : det a k (j + 1) = (g + n + k) * (g + n - k) + a ^ 2 := by
    simp only [det, g, n]
  rw [hdet] at hd ⊢
  constructor
  · field_simp; ring
  · field_simp; ring

lemma S_pos (hN : 1 ≤ N) : 0 < S a k N := by
  have hg := γ_nonneg (a := a) (k := k)
  have : 0 < Γ a k N := by
    unfold Γ; have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact Real.sqrt_pos.2 (by positivity)

lemma S_sq : S a k N ^ 2 = Γ a k N ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)

/-- `S > κ`. -/
lemma S_gt_k (hak : a ^ 2 < k ^ 2) (hN : 1 ≤ N) : k < S a k N := by
  have hS := S_sq (a := a) (k := k) (N := N)
  have hSp := S_pos (a := a) (k := k) hN
  have hg := γ_sq hak
  have hg0 := γ_nonneg (a := a) (k := k)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : k ^ 2 < S a k N ^ 2 := by
    rw [hS]; unfold Γ; nlinarith
  exact (abs_lt.1 (abs_lt_of_sq_lt_sq this hSp.le)).2

/-- `S > Γ`. -/
lemma S_gt_Γ (ha : 0 < a) (hN : 1 ≤ N) : Γ a k N < S a k N := by
  have hS := S_sq (a := a) (k := k) (N := N)
  have hSp := S_pos (a := a) (k := k) hN
  nlinarith

/-- **Termination:** at the Sommerfeld energy, the series stops after `r^N`. -/
theorem termination (hm : 0 < m) (ha : 0 < a) (hak : a ^ 2 < k ^ 2) (n : ℕ) :
    L m a (k) (n + 1) * A m a k (n + 1) (n + 1) + (E m a k (n + 1) + m) * B m a k (n + 1) (n + 1) = 0 ∧
      L m a k (n + 1) * B m a k (n + 1) (n + 1) - (E m a k (n + 1) - m) * A m a k (n + 1) (n + 1) = 0 := by
  have hN : 1 ≤ n + 1 := by omega
  obtain ⟨e1, e2⟩ := level_succ (m := m) (N := n + 1) hak n
  have hSp := S_pos (a := a) (k := k) hN
  have hS := S_sq (a := a) (k := k) (N := n + 1)
  have hSk := S_gt_k hak hN
  have hSG := S_gt_Γ (k := k) ha hN
  have hE : E m a k (n + 1) * S a k (n + 1) = m * Γ a k (n + 1) := by
    unfold E; field_simp
  have hL : L m a k (n + 1) * S a k (n + 1) = m * a := by
    unfold L; field_simp
  have hΓ : Γ a k (n + 1) = γ a k + ((n + 1 : ℕ) : ℝ) := rfl
  set Sv := S a k (n + 1)
  set Gv := Γ a k (n + 1)
  set En := E m a k (n + 1)
  set Lr := L m a k (n + 1)
  set g := γ a k
  set A1 := A m a k (n + 1) n
  set B1 := A m a k (n + 1) n
  set AN := A m a k (n + 1) (n + 1)
  set BN := B m a k (n + 1) (n + 1)
  set A0 := A m a k (n + 1) n
  set B0 := B m a k (n + 1) n
  rw [← hΓ] at e1 e2
  -- `λ² = m² − E²`
  have h1 : Lr ^ 2 + En ^ 2 - m ^ 2 = 0 := by
    have : (Lr ^ 2 + En ^ 2 - m ^ 2) * Sv ^ 2 = 0 := by
      linear_combination (Lr * Sv + a * m) * hL + (En * Sv + m * Gv) * hE - m ^ 2 * hS
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (pow_ne_zero 2 hSp.ne')
  -- the combination `(E − m)·e1 + λ·e2` kills the lower coefficients
  have hP : m * (Sv - k) * ((Sv - Gv) * AN + a * BN) = 0 := by
    linear_combination Sv * ((En - m) * e1 + Lr * e2 + B0 * h1)
      - ((AN * (Gv + k) - BN * a) * hE + (AN * a + BN * (Gv - k)) * hL - AN * m * hS)
  have hP' : (Sv - Gv) * AN + a * BN = 0 := by
    rcases mul_eq_zero.1 hP with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hm.ne'
      · exact absurd h' (by linarith)
    · exact h
  have hQ : a * AN + (Sv + Gv) * BN = 0 := by
    have : (Sv - Gv) * (a * AN + (Sv + Gv) * BN) = 0 := by
      linear_combination a * hP' + BN * hS
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  constructor
  · have : Sv * (Lr * AN + (En + m) * BN) = 0 := by
      linear_combination AN * hL + BN * hE + m * hQ
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hSp.ne'
    · exact h
  · have : Sv * (Lr * BN - (En - m) * AN) = 0 := by
      linear_combination BN * hL - AN * hE + m * hP'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hSp.ne'
    · exact h

variable (m a k N)

/-- Derivative of a polynomial of degree `N`. -/
lemma hasDerivAt_poly (P : ℕ → ℝ) (r : ℝ) :
    HasDerivAt (fun r => ∑ j ∈ range (N + 1), P j * r ^ j)
      (∑ j ∈ range (N + 1), P j * (j * r ^ (j - 1))) r :=
  HasDerivAt.sum fun j _ => (hasDerivAt_pow j r).const_mul (P j)

lemma r_mul_poly' (P : ℕ → ℝ) (r : ℝ) :
    r * ∑ j ∈ range (N + 1), P j * (j * r ^ (j - 1)) = ∑ j ∈ range (N + 1), j * P j * r ^ j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with _ | j
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-- Derivative of `r^γ e^{−λr} P(r)`. -/
lemma hasDerivAt_ansatz (g Lr : ℝ) (P : ℕ → ℝ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r => r ^ g * exp (-Lr * r) * ∑ j ∈ range (N + 1), P j * r ^ j)
      (r ^ g * exp (-Lr * r) * ((g / r - Lr) * (∑ j ∈ range (N + 1), P j * r ^ j) +
        ∑ j ∈ range (N + 1), P j * (j * r ^ (j - 1)))) r := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ g) (g * r ^ (g - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun r : ℝ => exp (-Lr * r)) (exp (-Lr * r) * (-Lr)) r := by
    simpa using ((hasDerivAt_id r).const_mul (-Lr)).exp
  convert (h1.mul h2).mul (hasDerivAt_poly N P r) using 1
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

/-- The residual identity behind both radial equations: multiplying a residual by `r`
gives `Σ c_j r^j − Σ d_j r^{j+1}`. -/
lemma residual_sum (g Lr p q s : ℝ) (P Q : ℕ → ℝ) (r : ℝ) (hr : 0 < r) :
    r * ((g / r - Lr) * (∑ j ∈ range (N + 1), P j * r ^ j) +
        ∑ j ∈ range (N + 1), P j * (j * r ^ (j - 1)) + p * (∑ j ∈ range (N + 1), P j * r ^ j) / r
        - (q + s / r) * ∑ j ∈ range (N + 1), Q j * r ^ j) =
      ∑ j ∈ range (N + 1), ((g + j + p) * P j - s * Q j) * r ^ j
        - ∑ j ∈ range (N + 1), (Lr * P j + q * Q j) * r ^ (j + 1) := by
  have e : r * ((g / r - Lr) * (∑ j ∈ range (N + 1), P j * r ^ j) +
        ∑ j ∈ range (N + 1), P j * (j * r ^ (j - 1)) + p * (∑ j ∈ range (N + 1), P j * r ^ j) / r
        - (q + s / r) * ∑ j ∈ range (N + 1), Q j * r ^ j) =
      (g + p) * (∑ j ∈ range (N + 1), P j * r ^ j)
        + r * ∑ j ∈ range (N + 1), P j * (j * r ^ (j - 1))
        - s * (∑ j ∈ range (N + 1), Q j * r ^ j)
        - r * (Lr * (∑ j ∈ range (N + 1), P j * r ^ j) + q * ∑ j ∈ range (N + 1), Q j * r ^ j) := by
    field_simp; ring
  rw [e, r_mul_poly']
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable {m a k N}

/-- **Dirac–Coulomb bound states for every radial quantum number `N = n + 1 ≥ 1`:**
`G` and `F` solve both radial Dirac equations at the Sommerfeld energy. -/
theorem radial_dirac (hm : 0 < m) (ha : 0 < a) (hak : a ^ 2 < k ^ 2) (n : ℕ) (r : ℝ)
    (hr : 0 < r) :
    let N := n + 1
    HasDerivAt (G m a k N) (r ^ γ a k * exp (-L m a k N * r) *
        ((γ a k / r - L m a k N) * PA m a k N r + PA' m a k N r)) r ∧
    HasDerivAt (F m a k N) (r ^ γ a k * exp (-L m a k N * r) *
        ((γ a k / r - L m a k N) * PB m a k N r + PB' m a k N r)) r ∧
    r ^ γ a k * exp (-L m a k N * r) *
        ((γ a k / r - L m a k N) * PA m a k N r + PA' m a k N r)
      + k * G m a k N r / r - (E m a k N + m + a / r) * F m a k N r = 0 ∧
    r ^ γ a k * exp (-L m a k N * r) *
        ((γ a k / r - L m a k N) * PB m a k N r + PB' m a k N r)
      - k * F m a k N r / r + (E m a k N - m + a / r) * G m a k N r = 0 := by
  intro N
  obtain ⟨t1, t2⟩ := termination (m := m) (k := k) hm ha hak n
  obtain ⟨z1, z2⟩ := level_zero (m := m) (N := N) hak
  set g := γ a k
  set Lr := L m a k N
  set En := E m a k N
  set w := r ^ g * exp (-Lr * r)
  refine ⟨hasDerivAt_ansatz N g Lr (A m a k N) r hr, hasDerivAt_ansatz N g Lr (B m a k N) r hr,
    ?_, ?_⟩
  · have hsum := residual_sum N g Lr k (En + m) a (A m a k N) (B m a k N) r hr
    rw [telescope (fun j => (g + j + k) * A m a k N j - a * B m a k N j)
      (fun j => Lr * A m a k N j + (En + m) * B m a k N j)] at hsum
    have hzero : ∑ j ∈ range N, ((g + ((j + 1 : ℕ) : ℝ) + k) * A m a k N (j + 1)
        - a * B m a k N (j + 1) - (Lr * A m a k N j + (En + m) * B m a k N j)) * r ^ (j + 1)
        = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have := (level_succ (m := m) (N := N) hak j).1
      rw [show (g + ((j + 1 : ℕ) : ℝ) + k) * A m a k N (j + 1) - a * B m a k N (j + 1)
        - (Lr * A m a k N j + (En + m) * B m a k N j) = 0 by linear_combination this, zero_mul]
    have h0 : (g + ((0 : ℕ) : ℝ) + k) * A m a k N 0 - a * B m a k N 0 = 0 := by
      simp only [Nat.cast_zero, add_zero]; exact z1
    rw [h0, hzero, t1, zero_mul] at hsum
    have hb : (g / r - Lr) * PA m a k N r + PA' m a k N r + k * PA m a k N r / r
        - (En + m + a / r) * PB m a k N r = 0 := by
      have : r * ((g / r - Lr) * PA m a k N r + PA' m a k N r + k * PA m a k N r / r
          - (En + m + a / r) * PB m a k N r) = 0 := by
        simp only [PA, PB, PA']; rw [hsum]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hr.ne'
      · exact h
    simp only [G, F]
    linear_combination w * hb
  · have hsum := residual_sum N g Lr (-k) (-(En - m)) (-a) (B m a k N) (A m a k N) r hr
    rw [telescope (fun j => (g + j + -k) * B m a k N j - -a * A m a k N j)
      (fun j => Lr * B m a k N j + -(En - m) * A m a k N j)] at hsum
    have hzero : ∑ j ∈ range N, ((g + ((j + 1 : ℕ) : ℝ) + -k) * B m a k N (j + 1)
        - -a * A m a k N (j + 1) - (Lr * B m a k N j + -(En - m) * A m a k N j)) * r ^ (j + 1)
        = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have := (level_succ (m := m) (N := N) hak j).2
      rw [show (g + ((j + 1 : ℕ) : ℝ) + -k) * B m a k N (j + 1) - -a * A m a k N (j + 1)
        - (Lr * B m a k N j + -(En - m) * A m a k N j) = 0 by linear_combination this, zero_mul]
    have h0 : (g + ((0 : ℕ) : ℝ) + -k) * B m a k N 0 - -a * A m a k N 0 = 0 := by
      simp only [Nat.cast_zero, add_zero]; linear_combination z2
    have hN : Lr * B m a k N N + -(En - m) * A m a k N N = 0 := by linear_combination t2
    rw [h0, hzero, hN, zero_mul] at hsum
    have hb : (g / r - Lr) * PB m a k N r + PB' m a k N r - k * PB m a k N r / r
        + (En - m + a / r) * PA m a k N r = 0 := by
      have : r * ((g / r - Lr) * PB m a k N r + PB' m a k N r + -k * PB m a k N r / r
          - (-(En - m) + -a / r) * PA m a k N r) = 0 := by
        simp only [PA, PB, PB']; rw [hsum]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hr.ne'
      · linear_combination h
    simp only [G, F]
    linear_combination w * hb

end FormalPhys.DiracGeneral
