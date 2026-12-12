import FormalPhys.PolyCheck

/-!
# Rational functions with Kerr denominators

Elements `N / (2^e₀ Σ^e₁ Δ^e₂ (1 − x²)^e₃)` with `N` a sparse integer polynomial in
`(r, x, a, M)`, `Σ = r² + a²x²`, `Δ = r² − 2Mr + a²`.  Addition (over a common
denominator), multiplication, negation and the formal partial derivatives `∂_r`, `∂_x`
(quotient rule) commute with evaluation wherever `Σ, Δ, 1 − x² ≠ 0` (`ev_add`, `ev_mul`,
`hasDerivAt_D0`, `hasDerivAt_D1`); a kernel-checked `isZ` proves vanishing (`ev_eq_zero`).
-/

noncomputable section

namespace FormalPhys.KerrRF

open PolyCheck

structure RF where
  n : Poly
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ

/-- `Σ = r² + a²x²`, `Δ = r² − 2Mr + a²`, `1 − x²` in the variables `(r, x, a, M)`. -/
def pS : Poly := [([2, 0, 0, 0], 1), ([0, 2, 2, 0], 1)]
def pD : Poly := [([2, 0, 0, 0], 1), ([1, 0, 0, 1], -2), ([0, 0, 2, 0], 1)]
def pX : Poly := [([0, 0, 0, 0], 1), ([0, 2, 0, 0], -1)]
def p2 : Poly := pconst 2

def scale (F : RF) (E0 E1 E2 E3 : ℕ) : Poly :=
  pmul F.n (pmul (ppow p2 (E0 - F.e0)) (pmul (ppow pS (E1 - F.e1))
    (pmul (ppow pD (E2 - F.e2)) (ppow pX (E3 - F.e3)))))

def add (F G : RF) : RF :=
  ⟨padd (scale F (max F.e0 G.e0) (max F.e1 G.e1) (max F.e2 G.e2) (max F.e3 G.e3))
    (scale G (max F.e0 G.e0) (max F.e1 G.e1) (max F.e2 G.e2) (max F.e3 G.e3)),
    max F.e0 G.e0, max F.e1 G.e1, max F.e2 G.e2, max F.e3 G.e3⟩

def mul (F G : RF) : RF := ⟨pmul F.n G.n, F.e0 + G.e0, F.e1 + G.e1, F.e2 + G.e2, F.e3 + G.e3⟩
def neg (F : RF) : RF := ⟨pneg F.n, F.e0, F.e1, F.e2, F.e3⟩
def sub (F G : RF) : RF := add F (neg G)
def zero : RF := ⟨[], 0, 0, 0, 0⟩
def half : RF := ⟨pconst 1, 1, 0, 0, 0⟩
def isZ (F : RF) : Bool := isZero F.n

section ev
variable (ρ : List ℝ)

def Sv : ℝ := pval ρ pS
def Dv : ℝ := pval ρ pD
def Xv : ℝ := pval ρ pX

def den (F : RF) : ℝ := 2 ^ F.e0 * Sv ρ ^ F.e1 * Dv ρ ^ F.e2 * Xv ρ ^ F.e3

def ev (F : RF) : ℝ := pval ρ F.n / den ρ F

/-- The point is away from the horizons and the axis. -/
structure Good : Prop where
  hS : Sv ρ ≠ 0
  hD : Dv ρ ≠ 0
  hX : Xv ρ ≠ 0

variable {ρ}

theorem den_ne (h : Good ρ) (F : RF) : den ρ F ≠ 0 := by
  have := h.hS; have := h.hD; have := h.hX
  unfold den; positivity

theorem pow_split (y : ℝ) {e E : ℕ} (he : e ≤ E) : y ^ E = y ^ e * y ^ (E - e) := by
  rw [← pow_add, Nat.add_sub_cancel' he]

theorem ev_scale (h : Good ρ) (F : RF) {E0 E1 E2 E3 : ℕ} (h0 : F.e0 ≤ E0) (h1 : F.e1 ≤ E1)
    (h2 : F.e2 ≤ E2) (h3 : F.e3 ≤ E3) :
    pval ρ (scale F E0 E1 E2 E3) / (2 ^ E0 * Sv ρ ^ E1 * Dv ρ ^ E2 * Xv ρ ^ E3) = ev ρ F := by
  have hS := h.hS; have hD := h.hD; have hX := h.hX
  simp only [scale, pval_pmul, pval_ppow, ev, den]
  have e2 : pval ρ p2 = 2 := by simp [p2]
  rw [e2, pow_split (2 : ℝ) h0, pow_split (Sv ρ) h1, pow_split (Dv ρ) h2, pow_split (Xv ρ) h3]
  simp only [Sv, Dv, Xv] at hS hD hX ⊢
  field_simp
  ring

theorem ev_add (h : Good ρ) (F G : RF) : ev ρ (add F G) = ev ρ F + ev ρ G := by
  simp only [ev, add, den, pval_padd]
  rw [add_div, ev_scale h F (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _),
    ev_scale h G (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)]
  rfl

theorem ev_mul (F G : RF) : ev ρ (mul F G) = ev ρ F * ev ρ G := by
  simp only [ev, mul, den, pval_pmul]
  rw [div_mul_div_comm]; congr 1; rw [pow_add, pow_add, pow_add, pow_add]; ring

theorem ev_neg (F : RF) : ev ρ (neg F) = -ev ρ F := by
  simp only [ev, neg, den, pval_pneg, neg_div]

theorem ev_sub (h : Good ρ) (F G : RF) : ev ρ (sub F G) = ev ρ F - ev ρ G := by
  rw [sub, ev_add h, ev_neg, sub_eq_add_neg]

theorem ev_zero : ev ρ zero = 0 := by simp [ev, zero]

theorem ev_half : ev ρ half = 1 / 2 := by simp [ev, half, den]

theorem ev_eq_zero {F : RF} (hz : isZ F = true) : ev ρ F = 0 := by
  rw [ev, pval_eq_zero hz, zero_div]

theorem ev_eq_of (h : Good ρ) {F G : RF} (hz : isZ (sub F G) = true) : ev ρ F = ev ρ G := by
  have := ev_eq_zero (ρ := ρ) hz
  rw [ev_sub h, sub_eq_zero] at this
  exact this

end ev

/-! ### Formal derivatives (quotient rule) -/

def Dgen (d : Poly → Poly) (F : RF) : RF :=
  ⟨psub (pmul (d F.n) (pmul pS (pmul pD pX)))
    (pmul F.n (padd (padd (pmul (pconst F.e1) (pmul (d pS) (pmul pD pX)))
      (pmul (pconst F.e2) (pmul pS (pmul (d pD) pX))))
      (pmul (pconst F.e3) (pmul pS (pmul pD (d pX)))))),
    F.e0, F.e1 + 1, F.e2 + 1, F.e3 + 1⟩

def D0 : RF → RF := Dgen pd0
def D1 : RF → RF := Dgen pd1

theorem hasDerivAt_pow' {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) (n : ℕ) :
    HasDerivAt (fun s => f s ^ n) ((n : ℝ) * f t ^ n * f' / f t) t := by
  have := hf.pow n
  convert this using 1
  cases n with
  | zero => simp
  | succ n => field_simp; ring

/-- Generic quotient-rule lemma: if the numerator and the three bases have derivatives
`N', S', D', X'` along a curve, the formal derivative evaluates to the true one. -/
theorem quot_rule {N S D X : ℝ → ℝ} {N' S' D' X' t : ℝ} (e0 e1 e2 e3 : ℕ)
    (hN : HasDerivAt N N' t) (hS : HasDerivAt S S' t) (hD : HasDerivAt D D' t)
    (hX : HasDerivAt X X' t) (hS0 : S t ≠ 0) (hD0 : D t ≠ 0) (hX0 : X t ≠ 0) :
    HasDerivAt (fun s => N s / (2 ^ e0 * S s ^ e1 * D s ^ e2 * X s ^ e3))
      ((N' * (S t * (D t * X t)) - N t * ((e1 : ℤ) * (S' * (D t * X t)) +
        (e2 : ℤ) * (S t * (D' * X t)) + (e3 : ℤ) * (S t * (D t * X'))) ) /
        (2 ^ e0 * S t ^ (e1 + 1) * D t ^ (e2 + 1) * X t ^ (e3 + 1))) t := by
  have hden := (((hasDerivAt_const t ((2 : ℝ) ^ e0)).mul (hasDerivAt_pow' hS hS0 e1)).mul
    (hasDerivAt_pow' hD hD0 e2)).mul (hasDerivAt_pow' hX hX0 e3)
  have hne : 2 ^ e0 * S t ^ e1 * D t ^ e2 * X t ^ e3 ≠ 0 := by positivity
  have := hN.div hden hne
  convert this using 1
  push_cast
  field_simp
  ring

theorem hasDerivAt_D0 (F : RF) (rest : List ℝ) (t : ℝ) (h : Good (t :: rest)) :
    HasDerivAt (fun s => ev (s :: rest) F) (ev (t :: rest) (D0 F)) t := by
  have := quot_rule F.e0 F.e1 F.e2 F.e3 (hasDerivAt_pd0 rest F.n t) (hasDerivAt_pd0 rest pS t)
    (hasDerivAt_pd0 rest pD t) (hasDerivAt_pd0 rest pX t) h.hS h.hD h.hX
  simp only [ev, den, Sv, Dv, Xv]
  refine this.congr_deriv ?_
  simp only [D0, Dgen, pval_psub, pval_pmul, pval_padd, pval_pconst]

theorem hasDerivAt_D1 (F : RF) (r : ℝ) (rest : List ℝ) (t : ℝ) (h : Good (r :: t :: rest)) :
    HasDerivAt (fun s => ev (r :: s :: rest) F) (ev (r :: t :: rest) (D1 F)) t := by
  have := quot_rule F.e0 F.e1 F.e2 F.e3 (hasDerivAt_pd1 r rest F.n t)
    (hasDerivAt_pd1 r rest pS t) (hasDerivAt_pd1 r rest pD t) (hasDerivAt_pd1 r rest pX t)
    h.hS h.hD h.hX
  simp only [ev, den, Sv, Dv, Xv]
  refine this.congr_deriv ?_
  simp only [D1, Dgen, pval_psub, pval_pmul, pval_padd, pval_pconst]

end FormalPhys.KerrRF
