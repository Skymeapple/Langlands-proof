import Mathlib

/-!
# The infinite-mode bosonic Fock space

`FockModes.lean` works with an abstract CCR algebra. Here is a concrete realisation with
**countably many modes**. A basis state is an occupation configuration `n : ℕ →₀ ℕ` (finitely
many excited modes), and a state is an amplitude `ψ : (ℕ →₀ ℕ) → ℂ`; the Hilbert space is
`ℓ²` of these, with the finitely supported amplitudes as a dense domain. With `e_k` the
configuration with a single quantum in mode `k`:

  `(a_k ψ)(n) = √(n_k + 1) ψ(n + e_k)`,  `(a_k† ψ)(n) = √n_k ψ(n − e_k)` (`0` if `n_k = 0`).

* `ccr`: `[a_j, a_k†] = δ_jk` on every amplitude;
* `ann_comm`: `[a_j, a_k] = 0`;
* `vacuum_annihilated`: `a_k Ω = 0` for the vacuum `Ω = δ_0`;
* `number`: `a_k† a_k` multiplies by the occupation `n_k`;
* `adjoint`: `Σ conj((a_k† φ)(n)) ψ(n) = Σ conj(φ(n)) (a_k ψ)(n)`, i.e. `a_k†` is the
  adjoint of `a_k` for the `ℓ²` pairing (as an identity of `tsum`s, by reindexing
  `n = m + e_k`).
-/

open Finsupp

namespace FormalPhys.FockSpace

/-- Occupation configurations of countably many modes. -/
abbrev Occ := ℕ →₀ ℕ

/-- Annihilation operator of mode `k`. -/
noncomputable def ann (k : ℕ) (ψ : Occ → ℂ) (n : Occ) : ℂ :=
  (Real.sqrt (n k + 1) : ℂ) * ψ (n + single k 1)

/-- Creation operator of mode `k`. -/
noncomputable def cre (k : ℕ) (ψ : Occ → ℂ) (n : Occ) : ℂ :=
  if n k = 0 then 0 else (Real.sqrt (n k) : ℂ) * ψ (n - single k 1)

/-- The vacuum. -/
noncomputable def Ω (n : Occ) : ℂ := if n = 0 then 1 else 0

lemma sub_add_single (n : Occ) (k : ℕ) (h : n k ≠ 0) : n - single k 1 + single k 1 = n := by
  ext i
  simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, single_apply]
  split_ifs with hi
  · subst hi; omega
  · simp

lemma sqrt_mul_self_cast (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- **The canonical commutation relations** `[a_j, a_k†] = δ_jk`. -/
theorem ccr (j k : ℕ) (ψ : Occ → ℂ) (n : Occ) :
    ann j (cre k ψ) n - cre k (ann j ψ) n = if j = k then ψ n else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [ann, cre, if_pos rfl, coe_add, Pi.add_apply, single_eq_same]
    rw [if_neg (by omega)]
    have h1 : n + single j 1 - single j 1 = n := by
      ext i; simp
    rw [h1]
    by_cases h0 : n j = 0
    · rw [if_pos h0, h0]; simp
    · rw [if_neg h0, sub_add_single n j h0]
      have : (((n - single j 1 : Occ) j : ℕ) : ℝ) + 1 = n j := by
        simp only [coe_tsub, Pi.sub_apply, single_eq_same]
        have : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr h0
        push_cast [Nat.cast_sub this]; ring
      rw [this]
      push_cast
      rw [← mul_assoc, ← mul_assoc, sqrt_mul_self_cast _ (by positivity),
        sqrt_mul_self_cast _ (by positivity)]
      push_cast; ring
  · rw [if_neg hjk]
    have hkj : ¬k = j := Ne.symm hjk
    simp only [ann, cre, coe_add, Pi.add_apply, single_apply, hjk, hkj, if_false, add_zero]
    by_cases h0 : n k = 0
    · rw [if_pos h0, if_pos h0]; ring
    · rw [if_neg h0, if_neg h0]
      have hc : n + single j 1 - single k 1 = n - single k 1 + single j 1 := by
        ext i
        simp only [coe_add, coe_tsub, Pi.add_apply, Pi.sub_apply, single_apply]
        split_ifs with h1 h2 <;> omega
      have hj : (n - single k 1 : Occ) j = n j := by
        simp [single_apply, Ne.symm hjk]
      rw [hc, hj]; ring

/-- **Annihilators commute.** -/
theorem ann_comm (j k : ℕ) (ψ : Occ → ℂ) (n : Occ) : ann j (ann k ψ) n = ann k (ann j ψ) n := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hkj : ¬k = j := Ne.symm hjk
    simp only [ann, coe_add, Pi.add_apply, single_apply, hjk, hkj, if_false, add_zero]
    rw [show n + single j 1 + single k 1 = n + single k 1 + single j 1 by abel]
    ring

/-- **The vacuum is annihilated by every `a_k`.** -/
theorem vacuum_annihilated (k : ℕ) (n : Occ) : ann k Ω n = 0 := by
  simp only [ann, Ω]
  rw [if_neg, mul_zero]
  intro h
  have := congrArg (fun f : Occ => f k) h
  simp at this

/-- **Number operators:** `a_k† a_k` multiplies by the occupation `n_k`. -/
theorem number (k : ℕ) (ψ : Occ → ℂ) (n : Occ) : cre k (ann k ψ) n = (n k : ℂ) * ψ n := by
  simp only [cre, ann]
  by_cases h0 : n k = 0
  · rw [if_pos h0, h0]; simp
  · rw [if_neg h0, sub_add_single n k h0]
    have : (((n - single k 1 : Occ) k : ℕ) : ℝ) + 1 = n k := by
      simp only [coe_tsub, Pi.sub_apply, single_eq_same]
      have : 1 ≤ n k := Nat.one_le_iff_ne_zero.mpr h0
      push_cast [Nat.cast_sub this]; ring
    rw [this, ← mul_assoc, sqrt_mul_self_cast _ (by positivity)]
    push_cast; ring

/-- **`a_k†` is the adjoint of `a_k`** for the `ℓ²` pairing. -/
theorem adjoint (k : ℕ) (φ ψ : Occ → ℂ) :
    ∑' n, star (cre k φ n) * ψ n = ∑' n, star (φ n) * ann k ψ n := by
  have hinj : Function.Injective (fun m : Occ => m + single k 1) := add_left_injective _
  have hsupp : Function.support (fun n => star (cre k φ n) * ψ n) ⊆
      Set.range (fun m : Occ => m + single k 1) := by
    intro n hn
    by_contra hr
    apply hn
    have h0 : n k = 0 := by
      by_contra h0
      exact hr ⟨n - single k 1, sub_add_single n k h0⟩
    simp [cre, h0]
  rw [← hinj.tsum_eq hsupp]
  congr 1; ext m
  simp only [cre, ann, coe_add, Pi.add_apply, single_eq_same]
  rw [if_neg (by omega)]
  have : m + single k 1 - single k 1 = m := by ext i; simp
  rw [this]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

end FormalPhys.FockSpace
