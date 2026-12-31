import Modularity32.Defs
import Mathlib

/-!
# A finite form of the Jacobi triple product

`Spoly n = (z − 1) ∏_{k=1}^{n} (1 − q^k z)(z − q^k)`, a polynomial in `z` over `ℤ[q]`.
A functional equation under `z ↦ qz` determines its coefficients, and evaluating at `z = −1`
and differentiating at `z = 1` gives, modulo `q^{n+1}`,

* `∏_{k ≤ n} (1 − q^k)(1 + q^k)² ≡ Σ_m q^{T_m}`            (Gauss),
* `∏_{k ≤ n} (1 − q^k)³ ≡ Σ_m (−1)^m (2m+1) q^{T_m}`       (Jacobi),

where `T_m = m(m+1)/2`.
-/

namespace Modularity32

open Polynomial

local notation "q" => (X : ℤ[X])
local notation "Z" => (X : ℤ[X][X])

theorem tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  unfold tri
  have h : (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

theorem le_tri' (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => rw [tri_succ]; omega

/-- `(z − 1) ∏_{k=1}^{n} (1 − q^k z)(z − q^k)`. -/
noncomputable def Spoly (n : ℕ) : ℤ[X][X] :=
  (Z - 1) * ∏ k ∈ Finset.range n, ((1 - C (q ^ (k + 1)) * Z) * (Z - C (q ^ (k + 1))))

theorem Spoly_succ (n : ℕ) :
    Spoly (n + 1) = Spoly n * ((1 - C (q ^ (n + 1)) * Z) * (Z - C (q ^ (n + 1)))) := by
  unfold Spoly; rw [Finset.prod_range_succ]; ring

/-- The functional equation under `z ↦ qz`. -/
theorem Spoly_funeq (n : ℕ) :
    (Z - C (q ^ n)) * (Spoly n).comp (C q * Z) =
      -C (q ^ n) * (1 - C (q ^ (n + 1)) * Z) * Spoly n := by
  induction n with
  | zero => simp [Spoly]; ring
  | succ n ih =>
    rw [Spoly_succ]
    simp only [mul_comp, sub_comp, one_comp, X_comp, C_comp, pow_comp, C_pow] at ih ⊢
    linear_combination (Z - C q ^ (n + 1)) * (1 - C q ^ (n + 2) * Z) * C q * ih

/-- The coefficient of `z^j` in `Spoly n`. -/
noncomputable def cf (n j : ℕ) : ℤ[X] := (Spoly n).coeff j

/-- The recursion satisfied by the coefficients. -/
theorem cf_rec (n j : ℕ) :
    cf n j * (q ^ j - q ^ (2 * n + 1)) = q ^ n * cf n (j + 1) * (q ^ (j + 1) - 1) := by
  have h0 : Z * (Spoly n).comp (C q * Z) - C (q ^ n) * (Spoly n).comp (C q * Z) =
      -(C (q ^ n) * Spoly n) + C (q ^ (2 * n + 1)) * (Z * Spoly n) := by
    have := Spoly_funeq n
    simp only [C_pow] at this ⊢
    linear_combination this
  have h := congrArg (fun P => P.coeff (j + 1)) h0
  simp only [coeff_sub, coeff_add, coeff_neg, coeff_X_mul, coeff_C_mul, comp_C_mul_X_coeff] at h
  unfold cf
  linear_combination h

theorem Spoly_natDegree_le (n : ℕ) : (Spoly n).natDegree ≤ 2 * n + 1 := by
  induction n with
  | zero => simp only [Spoly, Finset.range_zero, Finset.prod_empty, mul_one]; compute_degree
  | succ n ih =>
    rw [Spoly_succ]
    have h2 : ((1 - C (q ^ (n + 1)) * Z) * (Z - C (q ^ (n + 1)))).natDegree ≤ 2 := by
      compute_degree
    exact (natDegree_mul_le.trans (add_le_add ih h2)).trans (by omega)

theorem cf_eq_zero {n j : ℕ} (h : 2 * n + 1 < j) : cf n j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((Spoly_natDegree_le n).trans_lt h)

/-- The top coefficient. -/
theorem cf_top (n : ℕ) : cf n (2 * n + 1) = (-1) ^ n * q ^ tri n := by
  induction n with
  | zero => simp [cf, Spoly, tri, coeff_X, coeff_one]
  | succ n ih =>
    have e : Spoly (n + 1) = -(C (q ^ (n + 1)) * (Spoly n * Z ^ 2))
        + C (1 + (q ^ (n + 1)) ^ 2) * (Spoly n * Z) - C (q ^ (n + 1)) * Spoly n := by
      rw [Spoly_succ]; simp only [C_add, C_pow, C_1]; ring
    have i1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
    have z1 : cf n (2 * n + 2) = 0 := cf_eq_zero (by omega)
    have z2 : cf n (2 * n + 1 + 2) = 0 := cf_eq_zero (by omega)
    unfold cf at ih z1 z2 ⊢
    rw [i1, e]
    simp only [coeff_sub, coeff_add, coeff_neg, coeff_C_mul, coeff_mul_X_pow, coeff_mul_X]
    rw [ih, z1, z2, tri_succ]
    ring

/-- The bottom coefficient. -/
theorem cf_bot (n : ℕ) : cf n 0 = (-1) ^ (n + 1) * q ^ tri n := by
  induction n with
  | zero => simp [cf, Spoly, tri]
  | succ n ih =>
    unfold cf at ih ⊢
    rw [Spoly_succ, mul_coeff_zero, ih, tri_succ]
    simp only [mul_coeff_zero, coeff_sub, coeff_one, coeff_C_zero, coeff_X_zero, ite_true]
    ring

/-! ## Closed form of the coefficients -/

/-- `∏_{i=1}^{s} (1 − q^i)`. -/
noncomputable def Pi (s : ℕ) : ℤ[X] := ∏ i ∈ Finset.range s, (1 - q ^ (i + 1))

/-- `∏_{i=1}^{s} (1 − q^{j+i})`. -/
noncomputable def PiU (j s : ℕ) : ℤ[X] := ∏ i ∈ Finset.range s, (1 - q ^ (j + 1 + i))

theorem Pi_succ (s : ℕ) : Pi (s + 1) = Pi s * (1 - q ^ (s + 1)) := by
  unfold Pi; rw [Finset.prod_range_succ]

theorem PiU_succ (j s : ℕ) : PiU j (s + 1) = (1 - q ^ (j + 1)) * PiU (j + 1) s := by
  unfold PiU
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  ring

/-- Upper half: the coefficient of `z^j` for `j = 2n+1−s`, `s ≤ n`. -/
theorem cf_upper (n : ℕ) : ∀ s k j, s + k = n → j + s = 2 * n + 1 →
    cf n j * Pi s = (-1) ^ (n + s) * q ^ tri k * PiU j s := by
  intro s
  induction s with
  | zero =>
    intro k j hk hj
    obtain rfl : k = n := by omega
    obtain rfl : j = 2 * k + 1 := by omega
    simp [Pi, PiU, cf_top]
  | succ s ih =>
    intro k j hk hj
    obtain rfl : n = s + 1 + k := by omega
    obtain rfl : j = s + 2 * k + 2 := by omega
    have h1 := ih (k + 1) (s + 2 * k + 2 + 1) (by omega) (by omega)
    have h2 := cf_rec (s + 1 + k) (s + 2 * k + 2)
    rw [tri_succ] at h1
    rw [Pi_succ, PiU_succ]
    apply mul_right_cancel₀ (pow_ne_zero (s + 2 * k + 2) (X_ne_zero : q ≠ 0))
    linear_combination Pi s * h2 + q ^ (s + 1 + k) * (q ^ (s + 2 * k + 2 + 1) - 1) * h1

/-- Lower half: the coefficient of `z^s` for `s ≤ n`. -/
theorem cf_lower (n : ℕ) : ∀ s k j, s + k = n → j + s = 2 * n + 1 →
    cf n s * Pi s = (-1) ^ (n + 1 + s) * q ^ tri k * PiU j s := by
  intro s
  induction s with
  | zero =>
    intro k j hk hj
    obtain rfl : k = n := by omega
    simp [Pi, PiU, cf_bot]
  | succ s ih =>
    intro k j hk hj
    obtain rfl : n = s + 1 + k := by omega
    obtain rfl : j = s + 2 * k + 2 := by omega
    have h1 := ih (k + 1) (s + 2 * k + 2 + 1) (by omega) (by omega)
    have h2 := cf_rec (s + 1 + k) s
    rw [tri_succ] at h1
    rw [Pi_succ, PiU_succ]
    apply mul_right_cancel₀ (pow_ne_zero (s + 1 + k) (X_ne_zero : q ≠ 0))
    linear_combination Pi s * h2 - (q ^ s - q ^ (2 * (s + 1 + k) + 1)) * h1

/-! ## Truncation: the coefficients times `∏ (1 − q^i)` modulo `q^{n+1}` -/

theorem dvd_mul_sub_one {d a b : ℤ[X]} (ha : d ∣ a - 1) (hb : d ∣ b - 1) : d ∣ a * b - 1 := by
  have : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [this]; exact dvd_add (Dvd.dvd.mul_left hb a) ha

theorem X_pow_dvd_prod_sub_one {ι : Type} (s : Finset ι) (g : ι → ℕ) (e : ℕ)
    (h : ∀ i ∈ s, e ≤ g i) : q ^ e ∣ (∏ i ∈ s, (1 - q ^ g i)) - 1 := by
  apply Finset.prod_induction (fun i => 1 - q ^ g i) (fun x => q ^ e ∣ x - 1)
  · intro a b ha hb; exact dvd_mul_sub_one ha hb
  · simp
  · intro i hi
    have : (1 - q ^ g i) - 1 = -(q ^ e * q ^ (g i - e)) := by
      rw [← pow_add, Nat.add_sub_cancel' (h i hi)]; ring
    rw [this]; exact (dvd_mul_right _ _).neg_right

theorem coeff_sign_mul {n m s : ℕ} (hn : s + m = n) {a U : ℤ[X]} (sg : ℤ)
    (hU : q ^ (s + 1) ∣ U - 1) (h : a = C sg * q ^ tri m * U) {N : ℕ} (hN : N ≤ n) :
    a.coeff N = sg * (if N = tri m then 1 else 0) := by
  obtain ⟨V, hV⟩ := hU
  have hU' : U = 1 + q ^ (s + 1) * V := by linear_combination hV
  have e : a = C sg * q ^ tri m + C sg * (q ^ (tri m + (s + 1)) * V) := by
    rw [h, hU', pow_add]; ring
  have hlt : ¬ (tri m + (s + 1) ≤ N) := by have := le_tri' m; omega
  rw [e, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', if_neg hlt]
  simp

theorem Pi_add (s m : ℕ) : Pi (s + m) = Pi s * ∏ i ∈ Finset.range m, (1 - q ^ (s + i + 1)) := by
  unfold Pi; rw [Finset.prod_range_add]

theorem neg_one_pow_C (k : ℕ) : ((-1 : ℤ[X]) ^ k) = C ((-1 : ℤ) ^ k) := by simp

/-- Upper half modulo `q^{n+1}`. -/
theorem cf_upper_coeff {n m N : ℕ} (hm : m ≤ n) (hN : N ≤ n) :
    (cf n (n + 1 + m) * Pi n).coeff N = (-1) ^ m * (if N = tri m then 1 else 0) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + m := ⟨n - m, by omega⟩
  have h := cf_upper (s + m) s m (s + m + 1 + m) rfl (by omega)
  have hs : ((-1 : ℤ) ^ (s + m + s)) = (-1) ^ m := by
    rw [show s + m + s = 2 * s + m by ring, pow_add, pow_mul]; simp
  refine coeff_sign_mul (s := s) rfl ((-1) ^ m)
    (U := PiU (s + m + 1 + m) s * ∏ i ∈ Finset.range m, (1 - q ^ (s + i + 1))) ?_ ?_ hN
  · apply dvd_mul_sub_one
    · exact X_pow_dvd_prod_sub_one _ (fun i => s + m + 1 + m + 1 + i) _ (fun i _ => by omega)
    · exact X_pow_dvd_prod_sub_one _ (fun i => s + i + 1) _ (fun i _ => by omega)
  · rw [Pi_add, ← mul_assoc, h, neg_one_pow_C, hs]; ring

/-- Lower half modulo `q^{n+1}`. -/
theorem cf_lower_coeff {n m N : ℕ} (hm : m ≤ n) (hN : N ≤ n) :
    (cf n (n - m) * Pi n).coeff N = -(-1) ^ m * (if N = tri m then 1 else 0) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + m := ⟨n - m, by omega⟩
  rw [Nat.add_sub_cancel]
  have h := cf_lower (s + m) s m (s + m + 1 + m) rfl (by omega)
  have hs : ((-1 : ℤ) ^ (s + m + 1 + s)) = -(-1) ^ m := by
    rw [show s + m + 1 + s = 2 * s + m + 1 by ring, pow_succ, pow_add, pow_mul]; simp
  refine coeff_sign_mul (s := s) rfl (-(-1) ^ m)
    (U := PiU (s + m + 1 + m) s * ∏ i ∈ Finset.range m, (1 - q ^ (s + i + 1))) ?_ ?_ hN
  · apply dvd_mul_sub_one
    · exact X_pow_dvd_prod_sub_one _ (fun i => s + m + 1 + m + 1 + i) _ (fun i _ => by omega)
    · exact X_pow_dvd_prod_sub_one _ (fun i => s + i + 1) _ (fun i _ => by omega)
  · rw [Pi_add, ← mul_assoc, h, neg_one_pow_C, hs]; ring

/-! ## The two evaluations -/

/-- `∏_{k=1}^{n} (1 + q^k)`. -/
noncomputable def Qi (n : ℕ) : ℤ[X] := ∏ k ∈ Finset.range n, (1 + q ^ (k + 1))

theorem Spoly_eval_neg_one (n : ℕ) : (Spoly n).eval (-1) = -2 * (-1) ^ n * Qi n ^ 2 := by
  induction n with
  | zero => simp [Spoly, Qi]; norm_num
  | succ n ih =>
    rw [Spoly_succ, eval_mul, ih]
    unfold Qi
    rw [Finset.prod_range_succ]
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X]
    ring

theorem Spoly_derivative_eval_one (n : ℕ) : (derivative (Spoly n)).eval 1 = Pi n ^ 2 := by
  unfold Spoly Pi
  rw [derivative_mul]
  simp [eval_prod, sq, Finset.prod_mul_distrib]

theorem sum_halves {M : Type} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 2), F j =
      ∑ m ∈ Finset.range (n + 1), (F (n + 1 + m) + F (n - m)) := by
  rw [show 2 * n + 2 = (n + 1) + (n + 1) by ring, Finset.sum_range_add, Finset.sum_add_distrib,
    add_comm]
  congr 1
  rw [← Finset.sum_range_reflect F (n + 1)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1

/-- **Gauss.** `∏_{k ≤ n} (1 − q^k)(1 + q^k)² ≡ Σ_m q^{T_m}` modulo `q^{n+1}`. -/
theorem gauss_coeff {n N : ℕ} (hN : N ≤ n) :
    (Pi n * Qi n ^ 2).coeff N = ∑ m ∈ Finset.range (n + 1), if N = tri m then 1 else 0 := by
  have E : ∑ j ∈ Finset.range (2 * n + 2), cf n j * (-1) ^ j = -2 * (-1) ^ n * Qi n ^ 2 := by
    rw [← Spoly_eval_neg_one, eval_eq_sum_range' (n := 2 * n + 2)
      (lt_of_le_of_lt (Spoly_natDegree_le n) (by omega))]
    rfl
  have E2 := congrArg (fun P => (P * Pi n).coeff N) E
  simp only [Finset.sum_mul, finsetSum_coeff] at E2
  rw [sum_halves] at E2
  have key : ∀ m ∈ Finset.range (n + 1),
      (cf n (n + 1 + m) * (-1) ^ (n + 1 + m) * Pi n).coeff N +
        (cf n (n - m) * (-1) ^ (n - m) * Pi n).coeff N =
      (-2 * (-1) ^ n) * (if N = tri m then 1 else 0) := by
    intro m hm
    have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
    have a1 : cf n (n + 1 + m) * (-1) ^ (n + 1 + m) * Pi n =
        C ((-1 : ℤ) ^ (n + 1 + m)) * (cf n (n + 1 + m) * Pi n) := by rw [neg_one_pow_C]; ring
    have a2 : cf n (n - m) * (-1) ^ (n - m) * Pi n =
        C ((-1 : ℤ) ^ (n - m)) * (cf n (n - m) * Pi n) := by rw [neg_one_pow_C]; ring
    rw [a1, a2, coeff_C_mul, coeff_C_mul, cf_upper_coeff hm' hN, cf_lower_coeff hm' hN]
    have s1 : (-1 : ℤ) ^ (n + 1 + m) * (-1) ^ m = -(-1) ^ n := by
      rw [← pow_add, show n + 1 + m + m = 2 * m + n + 1 by ring, pow_succ, pow_add, pow_mul]; simp
    have s2 : (-1 : ℤ) ^ (n - m) * (-1) ^ m = (-1) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hm']
    linear_combination (if N = tri m then 1 else 0) * s1 - (if N = tri m then 1 else 0) * s2
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at E2
  have E3 : (-2 * (-1 : ℤ) ^ n) * (Pi n * Qi n ^ 2).coeff N =
      (-2 * (-1) ^ n * Qi n ^ 2 * Pi n).coeff N := by
    have : (-2 * (-1) ^ n * Qi n ^ 2 * Pi n : ℤ[X]) = C (-2 * (-1 : ℤ) ^ n) * (Pi n * Qi n ^ 2) := by
      simp; ring
    rw [this, coeff_C_mul]
  have hne : (-2 * (-1 : ℤ) ^ n) ≠ 0 := by simp
  exact mul_left_cancel₀ hne (E3.trans E2.symm)

/-- **Jacobi.** `∏_{k ≤ n} (1 − q^k)³ ≡ Σ_m (−1)^m (2m+1) q^{T_m}` modulo `q^{n+1}`. -/
theorem jacobi_coeff {n N : ℕ} (hN : N ≤ n) :
    (Pi n ^ 3).coeff N =
      ∑ m ∈ Finset.range (n + 1), (-1) ^ m * (2 * (m : ℤ) + 1) * (if N = tri m then 1 else 0) := by
  have E : ∑ j ∈ Finset.range (2 * n + 2), cf n j * (j : ℤ[X]) = Pi n ^ 2 := by
    rw [← Spoly_derivative_eval_one, derivative_eval,
      sum_over_range' _ (by simp) (2 * n + 2)
        (lt_of_le_of_lt (Spoly_natDegree_le n) (by omega))]
    simp [cf]
  have E2 := congrArg (fun P => (P * Pi n).coeff N) E
  simp only [Finset.sum_mul, finsetSum_coeff] at E2
  rw [sum_halves] at E2
  have key : ∀ m ∈ Finset.range (n + 1),
      (cf n (n + 1 + m) * ((n + 1 + m : ℕ) : ℤ[X]) * Pi n).coeff N +
        (cf n (n - m) * ((n - m : ℕ) : ℤ[X]) * Pi n).coeff N =
      (-1) ^ m * (2 * (m : ℤ) + 1) * (if N = tri m then 1 else 0) := by
    intro m hm
    have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
    have a1 : cf n (n + 1 + m) * ((n + 1 + m : ℕ) : ℤ[X]) * Pi n =
        C ((n + 1 + m : ℕ) : ℤ) * (cf n (n + 1 + m) * Pi n) := by simp; ring
    have a2 : cf n (n - m) * ((n - m : ℕ) : ℤ[X]) * Pi n =
        C ((n - m : ℕ) : ℤ) * (cf n (n - m) * Pi n) := by simp; ring
    rw [a1, a2, coeff_C_mul, coeff_C_mul, cf_upper_coeff hm' hN, cf_lower_coeff hm' hN]
    push_cast [Nat.cast_sub hm']
    ring
  rw [Finset.sum_congr rfl key] at E2
  rw [E2, show Pi n ^ 3 = Pi n ^ 2 * Pi n by ring]

end Modularity32
