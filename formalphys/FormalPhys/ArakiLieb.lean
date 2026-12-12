import FormalPhys.Subadditivity

/-!
# Schmidt symmetry of pure states and the Araki–Lieb inequality

* `trace_pow_comm`: `Tr((XY)^{k+1}) = Tr((YX)^{k+1})` for rectangular `X, Y`;
* `trace_herm_pow`: `Tr((U diag p U*)^k) = Σ pᵢ^k` for unitary `U`;
* `poly_sum_eq`: if `X X*` and `X* X` have spectral data `p`, `q`, then `Σ P(pᵢ) = Σ P(qⱼ)`
  for every polynomial with `P(0) = 0`;
* `spectral_sum_eq`: **`Σ f(pᵢ) = Σ f(qⱼ)` for every function with `f(0) = 0`**,
  by Lagrange interpolation of `f` on the (finite) joint spectrum together with `0`.
  The nonzero spectra of `X X*` and `X* X` agree with multiplicity, whatever the dimensions;
* `ptraceB_pure`, `ptraceA_pure`: the marginals of a pure state `|ψ⟩⟨ψ|` are `M M*` and
  `Mᵀ (Mᵀ)*`, where `M_{ab} = ψ(a, b)`;
* `entropy_pure`: **for a pure bipartite state `S(A) = S(B)`** (and likewise every Rényi or
  other spectral entropy agrees);
* `araki_lieb`: for a pure tripartite state on `A ⊗ C ⊗ B`, subadditivity
  `S(AC) ≤ S(A) + S(C)` together with `S(AC) = S(B)` and `S(C) = S(AB)` gives the
  **Araki–Lieb triangle inequality `S(B) − S(A) ≤ S(AB)`** (with faithful marginals on
  `A` and `C`, as `Subadditivity.lean` requires); since every mixed state has such a
  purification, this is the general inequality up to that hypothesis.
-/

open Matrix BigOperators Finset

namespace FormalPhys.ArakiLieb

open FormalPhys.Klein FormalPhys.Subadditivity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma mul_pow_comm (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (k : ℕ) :
    B * (A * B) ^ k = (B * A) ^ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]

theorem trace_pow_comm (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (k : ℕ) :
    trace ((A * B) ^ (k + 1)) = trace ((B * A) ^ (k + 1)) := by
  rw [pow_succ, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, mul_pow_comm,
    Matrix.mul_assoc, ← pow_succ]

lemma herm_pow (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (p : ι → ℝ) (k : ℕ) :
    herm U p ^ k = herm U (fun i => p i ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, herm, dg]
    simp [hU']
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [herm, dg]
    rw [show U * diagonal (fun i => ((p i ^ k : ℝ) : ℂ)) * Uᴴ * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ)
        = U * (diagonal (fun i => ((p i ^ k : ℝ) : ℂ)) * (Uᴴ * U) * diagonal (fun i => (p i : ℂ))) * Uᴴ
        by simp only [Matrix.mul_assoc]]
    rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
    congr 2; exact congrArg diagonal (funext fun i => by push_cast; ring)

lemma trace_herm_pow (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (p : ι → ℝ)
    (k : ℕ) : trace (herm U p ^ k) = ∑ i, ((p i ^ k : ℝ) : ℂ) := by
  rw [herm_pow U hU hU', herm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU,
    Matrix.mul_one, dg, trace_diagonal]

/-- Power sums of the two spectra agree. -/
theorem power_sum_eq {X : Matrix ι κ ℂ} {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} {p : ι → ℝ}
    {q : κ → ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hp : X * Xᴴ = herm U p) (hq : Xᴴ * X = herm V q) (k : ℕ) :
    ∑ i, p i ^ (k + 1) = ∑ j, q j ^ (k + 1) := by
  have h := trace_pow_comm X Xᴴ k
  rw [hp, hq, trace_herm_pow U hU hU', trace_herm_pow V hV hV'] at h
  exact_mod_cast h

theorem poly_sum_eq {X : Matrix ι κ ℂ} {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} {p : ι → ℝ}
    {q : κ → ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hp : X * Xᴴ = herm U p) (hq : Xᴴ * X = herm V q) (P : Polynomial ℝ) (h0 : P.coeff 0 = 0) :
    ∑ i, P.eval (p i) = ∑ j, P.eval (q j) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl; intro m _
  rw [← mul_sum, ← mul_sum]
  rcases m with _ | m
  · simp [h0]
  · rw [power_sum_eq hU hU' hV hV' hp hq m]

/-- **The spectral sums of `X X*` and `X* X` agree for every `f` with `f 0 = 0`.** -/
theorem spectral_sum_eq {X : Matrix ι κ ℂ} {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} {p : ι → ℝ}
    {q : κ → ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hp : X * Xᴴ = herm U p) (hq : Xᴴ * X = herm V q) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (p i) = ∑ j, f (q j) := by
  classical
  let S : Finset ℝ := insert 0 (univ.image p ∪ univ.image q)
  let P := Lagrange.interpolate S id f
  have hP : ∀ x ∈ S, P.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id _) hx
  have hcoeff : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP 0 (mem_insert_self _ _), hf]
  have hpS : ∀ i, p i ∈ S := fun i =>
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have hqS : ∀ j, q j ∈ S := fun j =>
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  calc ∑ i, f (p i) = ∑ i, P.eval (p i) := sum_congr rfl fun i _ => (hP _ (hpS i)).symm
    _ = ∑ j, P.eval (q j) := poly_sum_eq hU hU' hV hV' hp hq P hcoeff
    _ = ∑ j, f (q j) := sum_congr rfl fun j _ => hP _ (hqS j)

/-- The pure state `|ψ⟩⟨ψ|`. -/
noncomputable def pure (ψ : ι → ℂ) : Matrix ι ι ℂ := fun x y => ψ x * star (ψ y)

/-- The coefficient matrix `M_{ab} = ψ(a, b)`. -/
def coef (ψ : ι × κ → ℂ) : Matrix ι κ ℂ := fun a b => ψ (a, b)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem ptraceB_pure (ψ : ι × κ → ℂ) : ptraceB (pure ψ) = coef ψ * (coef ψ)ᴴ := by
  ext a a'; simp [ptraceB, pure, coef, Matrix.mul_apply]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem ptraceA_pure (ψ : ι × κ → ℂ) : (coef ψ)ᴴ * coef ψ = (ptraceA (pure ψ))ᵀ := by
  ext b b'; simp [ptraceA, pure, coef, Matrix.mul_apply, mul_comm]

omit [Fintype ι] in
lemma dg_transpose (p : ι → ℝ) : (dg p)ᵀ = dg p := by simp [dg]

omit [Fintype ι] [DecidableEq ι] in
lemma cTt (U : Matrix ι ι ℂ) : Uᴴᵀᴴ = Uᵀ := by ext i j; simp

theorem herm_transpose (U : Matrix ι ι ℂ) (p : ι → ℝ) : (herm U p)ᵀ = herm (Uᴴᵀ) p := by
  simp only [herm, transpose_mul, dg_transpose, Matrix.mul_assoc]
  rw [cTt]

lemma conj_unitary {U : Matrix ι ι ℂ} (h : Uᴴ * U = 1) : (Uᴴᵀ)ᴴ * Uᴴᵀ = 1 := by
  rw [cTt, ← transpose_mul, h, transpose_one]

lemma conj_unitary' {U : Matrix ι ι ℂ} (h : U * Uᴴ = 1) : Uᴴᵀ * (Uᴴᵀ)ᴴ = 1 := by
  rw [cTt, ← transpose_mul, h, transpose_one]

/-- **Schmidt symmetry: the two marginals of a pure state have the same spectral sums.** -/
theorem spectral_pure {ψ : ι × κ → ℂ} {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} {p : ι → ℝ}
    {q : κ → ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hA : ptraceB (pure ψ) = herm U p) (hB : ptraceA (pure ψ) = herm V q)
    (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i, f (p i) = ∑ j, f (q j) := by
  refine spectral_sum_eq (X := coef ψ) hU hU' (conj_unitary hV) (conj_unitary' hV') ?_ ?_ f hf
  · rw [← ptraceB_pure, hA]
  · rw [ptraceA_pure, hB, herm_transpose]

/-- **Entanglement entropy is symmetric: `S(A) = S(B)` for a pure state.** -/
theorem entropy_pure {ψ : ι × κ → ℂ} {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} {p : ι → ℝ}
    {q : κ → ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hA : ptraceB (pure ψ) = herm U p) (hB : ptraceA (pure ψ) = herm V q) :
    -∑ i, p i * Real.log (p i) = -∑ j, q j * Real.log (q j) := by
  rw [spectral_pure hU hU' hV hV' hA hB (fun x => x * Real.log x) (by simp)]

lemma trace_herm (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (p : ι → ℝ) :
    trace (herm U p) = ∑ i, (p i : ℂ) := by
  simpa using trace_herm_pow U hU hU' p 1

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_ptraceB (M : Matrix (ι × κ) (ι × κ) ℂ) : trace (ptraceB M) = trace M := by
  simp [trace, ptraceB, Fintype.sum_prod_type]

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_ptraceA (M : Matrix (ι × κ) (ι × κ) ℂ) : trace (ptraceA M) = trace M := by
  simp only [trace, ptraceA, Matrix.diag, Fintype.sum_prod_type]; exact sum_comm

lemma sum_eq_one {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) {p : ι → ℝ}
    {M : Matrix ι ι ℂ} (hM : M = herm U p) (htr : trace M = 1) : ∑ i, p i = 1 := by
  have h := trace_herm U hU hU' p
  rw [← hM, htr] at h
  exact_mod_cast h.symm

section AL

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- Regroup a state on `(A ⊗ C) ⊗ B` as one on `(A ⊗ B) ⊗ C`. -/
def regroup (ψ : (ι × μ) × κ → ℂ) : (ι × κ) × μ → ℂ := fun x => ψ ((x.1.1, x.2), x.1.2)

omit [DecidableEq ι] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
/-- Both groupings give the same `C` marginal. -/
theorem marginal_C (ψ : (ι × μ) × κ → ℂ) :
    ptraceA (ptraceB (pure ψ)) = ptraceA (pure (regroup ψ)) := by
  ext c c'
  simp only [ptraceA, ptraceB, pure, regroup]
  rw [Fintype.sum_prod_type]

/-- **Araki–Lieb triangle inequality** `S(B) − S(A) ≤ S(AB)`, via the purification `ψ`
on `A ⊗ C ⊗ B`. -/
theorem araki_lieb {ψ : (ι × μ) × κ → ℂ} (hnorm : ∑ x, ψ x * star (ψ x) = 1)
    {W : Matrix (ι × μ) (ι × μ) ℂ} {r : ι × μ → ℝ} (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    {UA : Matrix ι ι ℂ} {p : ι → ℝ} (hUA : UAᴴ * UA = 1) (hUA' : UA * UAᴴ = 1)
    {UC : Matrix μ μ ℂ} {q : μ → ℝ} (hUC : UCᴴ * UC = 1) (hUC' : UC * UCᴴ = 1)
    {VB : Matrix κ κ ℂ} {t : κ → ℝ} (hVB : VBᴴ * VB = 1) (hVB' : VB * VBᴴ = 1)
    {Z : Matrix (ι × κ) (ι × κ) ℂ} {s : ι × κ → ℝ} (hZ : Zᴴ * Z = 1) (hZ' : Z * Zᴴ = 1)
    (hr : ∀ x, 0 ≤ r x) (hp : ∀ a, 0 < p a) (hq : ∀ c, 0 < q c)
    (hAC : ptraceB (pure ψ) = herm W r) (hB : ptraceA (pure ψ) = herm VB t)
    (hA : ptraceB (herm W r) = herm UA p) (hC : ptraceA (herm W r) = herm UC q)
    (hAB : ptraceB (pure (regroup ψ)) = herm Z s) :
    -∑ b, t b * Real.log (t b) - (-∑ a, p a * Real.log (p a)) ≤
      -∑ y, s y * Real.log (s y) := by
  have h1 := entropy_pure hW hW' hVB hVB' hAC hB
  have h2 := entropy_pure hZ hZ' hUC hUC' hAB (by rw [← marginal_C, hAC, hC])
  have htr : trace (herm W r) = 1 := by
    rw [← hAC, trace_ptraceB]; simpa [trace, pure] using hnorm
  have hsr : ∑ x, r x = 1 := sum_eq_one hW hW' rfl htr
  have hsp : ∑ a, p a = 1 := sum_eq_one hUA hUA' hA (by rw [trace_ptraceB, htr])
  have hsq : ∑ c, q c = 1 := sum_eq_one hUC hUC' hC (by rw [trace_ptraceA, htr])
  have h3 := subadditivity hW hUA' hUA hUC' hUC hr hp hq hA hC
    (by rw [hsr, hsp, hsq, one_mul])
  linarith

end AL

end FormalPhys.ArakiLieb
