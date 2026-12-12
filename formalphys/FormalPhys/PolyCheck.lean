import Mathlib

/-!
# A reflective checker for polynomial identities

Sparse polynomials with integer coefficients, as lists of `(exponent list, coefficient)`,
evaluated at a list of real numbers.  Addition, multiplication and normalization (a merge
sort that combines equal monomials) are proved to commute with evaluation, so a closed
identity `isZero p = true`, checked by the kernel with `rfl`, proves `pval ρ p = 0` for
every `ρ` (`pval_eq_zero`).  Formal partial derivatives in the first two variables come
with `HasDerivAt` lemmas (`hasDerivAt_pd0`, `hasDerivAt_pd1`).

This replaces `ring`-style elaboration, whose cost grows with the size of the identity, by
kernel evaluation; it is the infrastructure for the Kerr Ricci-flatness proof.
-/

noncomputable section

namespace FormalPhys.PolyCheck

abbrev Mono := List ℕ
abbrev Poly := List (Mono × ℤ)

/-! ### Evaluation -/

def mval : List ℝ → Mono → ℝ
  | r :: ρ, e :: m => r ^ e * mval ρ m
  | _, _ => 1

def pval (ρ : List ℝ) (p : Poly) : ℝ := (p.map fun t => (t.2 : ℝ) * mval ρ t.1).sum

@[simp] theorem pval_nil (ρ : List ℝ) : pval ρ [] = 0 := rfl

@[simp] theorem pval_cons (ρ : List ℝ) (x : Mono × ℤ) (p : Poly) :
    pval ρ (x :: p) = (x.2 : ℝ) * mval ρ x.1 + pval ρ p := by
  simp [pval]

@[simp] theorem pval_append (ρ : List ℝ) (p q : Poly) : pval ρ (p ++ q) = pval ρ p + pval ρ q := by
  simp [pval]

/-! ### Arithmetic -/

def madd : Mono → Mono → Mono
  | [], m => m
  | m, [] => m
  | a :: m, b :: m' => (a + b) :: madd m m'

theorem mval_madd (ρ : List ℝ) (m m' : Mono) : mval ρ (madd m m') = mval ρ m * mval ρ m' := by
  induction m generalizing ρ m' with
  | nil => cases m' <;> simp [madd, mval]
  | cons a m ih =>
    cases m' with
    | nil => cases ρ <;> simp [madd, mval]
    | cons b m' =>
      cases ρ with
      | nil => simp [madd, mval]
      | cons r ρ => simp only [madd, mval, ih, pow_add]; ring

def pneg (p : Poly) : Poly := p.map fun x => (x.1, -x.2)

theorem pval_pneg (ρ : List ℝ) (p : Poly) : pval ρ (pneg p) = -pval ρ p := by
  induction p with
  | nil => simp [pneg]
  | cons x p ih => simp only [pneg, List.map_cons] at ih ⊢; rw [pval_cons, pval_cons, ih]; push_cast; ring

def smul1 (x : Mono × ℤ) : Poly → Poly
  | [] => []
  | y :: q => (madd x.1 y.1, x.2 * y.2) :: smul1 x q

theorem pval_smul1 (ρ : List ℝ) (x : Mono × ℤ) (q : Poly) :
    pval ρ (smul1 x q) = (x.2 : ℝ) * mval ρ x.1 * pval ρ q := by
  induction q with
  | nil => simp [smul1]
  | cons y q ih => simp only [smul1, pval_cons, ih, mval_madd]; push_cast; ring

def pmul0 : Poly → Poly → Poly
  | [], _ => []
  | x :: p, q => smul1 x q ++ pmul0 p q

theorem pval_pmul0 (ρ : List ℝ) (p q : Poly) : pval ρ (pmul0 p q) = pval ρ p * pval ρ q := by
  induction p with
  | nil => simp [pmul0]
  | cons x p ih => simp only [pmul0, pval_append, pval_smul1, ih, pval_cons]; ring

/-! ### Normalization -/

def mlt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: m, b :: m' => a < b || (a == b && mlt m m')

def merge : Poly → Poly → ℕ → Poly
  | [], q, _ => q
  | p, [], _ => p
  | p, q, 0 => p ++ q
  | x :: p, y :: q, n + 1 =>
      if x.1 = y.1 then (x.1, x.2 + y.2) :: merge p q n
      else if mlt x.1 y.1 then x :: merge p (y :: q) n else y :: merge (x :: p) q n

theorem pval_merge (ρ : List ℝ) (n : ℕ) (p q : Poly) :
    pval ρ (merge p q n) = pval ρ p + pval ρ q := by
  induction n generalizing p q with
  | zero =>
    cases p with
    | nil => simp [merge]
    | cons x p => cases q with
      | nil => simp [merge]
      | cons y q => simp [merge]; ring
  | succ n ih =>
    cases p with
    | nil => simp [merge]
    | cons x p => cases q with
      | nil => simp [merge]
      | cons y q =>
        simp only [merge]
        split_ifs with h1 h2
        · simp only [pval_cons, ih, h1]; push_cast; ring
        · simp only [pval_cons, ih]; ring
        · simp only [pval_cons, ih]; ring

def msort : ℕ → Poly → Poly
  | 0, p => p
  | k + 1, p =>
      if p.length ≤ 1 then p
      else merge (msort k (p.take (p.length / 2))) (msort k (p.drop (p.length / 2)))
        (p.length + 1)

theorem pval_msort (ρ : List ℝ) (k : ℕ) (p : Poly) : pval ρ (msort k p) = pval ρ p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [msort]
    split_ifs
    · rfl
    · rw [pval_merge, ih, ih, ← pval_append, List.take_append_drop]

/-- Drop trailing zero exponents, so that equal monomials have equal representations. -/
def trim : Mono → Mono
  | [] => []
  | e :: m => if e = 0 ∧ trim m = [] then [] else e :: trim m

theorem mval_trim (ρ : List ℝ) (m : Mono) : mval ρ (trim m) = mval ρ m := by
  induction m generalizing ρ with
  | nil => rfl
  | cons e m ih =>
    cases ρ with
    | nil => simp only [trim]; split_ifs <;> simp [mval]
    | cons r ρ =>
      simp only [trim]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        have := ih ρ
        rw [h2] at this
        simp [mval, h1, ← this]
      · simp [mval, ih]

theorem pval_trim (ρ : List ℝ) (p : Poly) :
    pval ρ (p.map fun x => (trim x.1, x.2)) = pval ρ p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons, pval_cons, mval_trim, ih]

/-- Normal form: trimmed, sorted, equal monomials combined, zero coefficients dropped. -/
def norm (p : Poly) : Poly := (msort 64 (p.map fun x => (trim x.1, x.2))).filter fun x => x.2 != 0

theorem pval_filter (ρ : List ℝ) (p : Poly) :
    pval ρ (p.filter fun x => x.2 != 0) = pval ρ p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    by_cases h : x.2 = 0
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

@[simp] theorem pval_norm (ρ : List ℝ) (p : Poly) : pval ρ (norm p) = pval ρ p := by
  rw [norm, pval_filter, pval_msort, pval_trim]

def padd (p q : Poly) : Poly := norm (p ++ q)
def pmul (p q : Poly) : Poly := norm (pmul0 p q)
def psub (p q : Poly) : Poly := padd p (pneg q)

@[simp] theorem pval_padd (ρ : List ℝ) (p q : Poly) : pval ρ (padd p q) = pval ρ p + pval ρ q := by
  simp [padd]

@[simp] theorem pval_pmul (ρ : List ℝ) (p q : Poly) : pval ρ (pmul p q) = pval ρ p * pval ρ q := by
  simp [pmul, pval_pmul0]

@[simp] theorem pval_psub (ρ : List ℝ) (p q : Poly) : pval ρ (psub p q) = pval ρ p - pval ρ q := by
  simp [psub, pval_pneg, sub_eq_add_neg]

def pconst (c : ℤ) : Poly := if c = 0 then [] else [([], c)]

@[simp] theorem pval_pconst (ρ : List ℝ) (c : ℤ) : pval ρ (pconst c) = c := by
  unfold pconst; split_ifs with h <;> simp [h, mval]

def ppow (p : Poly) : ℕ → Poly
  | 0 => pconst 1
  | k + 1 => pmul p (ppow p k)

@[simp] theorem pval_ppow (ρ : List ℝ) (p : Poly) (k : ℕ) : pval ρ (ppow p k) = pval ρ p ^ k := by
  induction k with
  | zero => simp [ppow]
  | succ k ih => simp [ppow, ih, pow_succ, mul_comm]

/-- The zero test. -/
def isZero (p : Poly) : Bool := norm p = []

theorem pval_eq_zero {p : Poly} (h : isZero p = true) (ρ : List ℝ) : pval ρ p = 0 := by
  rw [← pval_norm]
  simp only [isZero, decide_eq_true_eq] at h
  rw [h]; rfl

/-! ### Formal partial derivatives in the first two variables -/

def dmono0 : Mono × ℤ → Mono × ℤ
  | (e :: m, c) => ((e - 1) :: m, c * e)
  | ([], _) => ([], 0)

def dmono1 : Mono × ℤ → Mono × ℤ
  | (e0 :: e1 :: m, c) => (e0 :: (e1 - 1) :: m, c * e1)
  | (m, _) => (m, 0)

def pd0 (p : Poly) : Poly := norm (p.map dmono0)
def pd1 (p : Poly) : Poly := norm (p.map dmono1)

theorem hasDerivAt_pow_mul (e : ℕ) (K : ℝ) (t : ℝ) :
    HasDerivAt (fun s => s ^ e * K) (((e : ℤ) : ℝ) * (t ^ (e - 1) * K)) t := by
  have := (hasDerivAt_pow e t).mul_const K
  convert this using 1; push_cast; ring

theorem hasDerivAt_mono0 (ρ : List ℝ) (x : Mono × ℤ) (t : ℝ) :
    HasDerivAt (fun s => (x.2 : ℝ) * mval (s :: ρ) x.1)
      (((dmono0 x).2 : ℝ) * mval (t :: ρ) (dmono0 x).1) t := by
  obtain ⟨m, c⟩ := x
  cases m with
  | nil => simpa [dmono0, mval] using hasDerivAt_const t (c : ℝ)
  | cons e m =>
    simp only [dmono0, mval]
    have := (hasDerivAt_pow_mul e (mval ρ m) t).const_mul (c : ℝ)
    convert this using 1; push_cast; ring

theorem hasDerivAt_pd0 (ρ : List ℝ) (p : Poly) (t : ℝ) :
    HasDerivAt (fun s => pval (s :: ρ) p) (pval (t :: ρ) (pd0 p)) t := by
  rw [pd0, pval_norm]
  induction p with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons x p ih =>
    simp only [pval_cons, List.map_cons]
    exact (hasDerivAt_mono0 ρ x t).add ih

theorem hasDerivAt_mono1 (r : ℝ) (ρ : List ℝ) (x : Mono × ℤ) (t : ℝ) :
    HasDerivAt (fun s => (x.2 : ℝ) * mval (r :: s :: ρ) x.1)
      (((dmono1 x).2 : ℝ) * mval (r :: t :: ρ) (dmono1 x).1) t := by
  obtain ⟨m, c⟩ := x
  match m with
  | [] => simpa [dmono1, mval] using hasDerivAt_const t (c : ℝ)
  | [e0] => simpa [dmono1, mval] using hasDerivAt_const t ((c : ℝ) * r ^ e0)
  | e0 :: e1 :: m =>
    simp only [dmono1, mval]
    have := ((hasDerivAt_pow_mul e1 (mval ρ m) t).const_mul ((c : ℝ) * r ^ e0))
    convert this using 1
    · funext s; ring
    · push_cast; ring

theorem hasDerivAt_pd1 (r : ℝ) (ρ : List ℝ) (p : Poly) (t : ℝ) :
    HasDerivAt (fun s => pval (r :: s :: ρ) p) (pval (r :: t :: ρ) (pd1 p)) t := by
  rw [pd1, pval_norm]
  induction p with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons x p ih =>
    simp only [pval_cons, List.map_cons]
    exact (hasDerivAt_mono1 r ρ x t).add ih

end FormalPhys.PolyCheck
