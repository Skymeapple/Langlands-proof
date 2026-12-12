import FormalPhys.QWZChern

/-!
# Lattice bulk–edge correspondence for the QWZ Chern insulator

The Qi–Wu–Zhang model `H(k) = sin kₓ σₓ + sin k_y σ_y + (m + cos kₓ + cos k_y) σ_z` on the
**half-plane lattice** `y ∈ {0, 1, 2, …}` (open boundary at `y = 0`, momentum `kₓ` along the
edge). In real space along `y` the Bloch Hamiltonian is
`(Hψ)_n = h₀ψ_n + Tψ_{n−1} + T†ψ_{n+1}`, `h₀ = sin kₓ σₓ + (m + cos kₓ) σ_z`,
`T = (σ_z + iσ_y)/2`, with `ψ_{−1} = 0`.

* `bloch`: on plane waves `h₀ + e^{−ik}T + e^{ik}T†` is exactly the QWZ Bloch matrix
  `H(kₓ, k)` (so `Hedge` is the right half-plane operator);
* `edge_eigen`: **`ψ_n = λⁿ(1, −1)`, `λ = −(m + cos kₓ)`, is an exact eigenstate with
  energy `E = −sin kₓ`**, the boundary condition holding because `(1, −1) ∈ ker T`;
* `edge_normalizable`: it is square-summable iff `|m + cos kₓ| < 1`;
* `edge_in_gap`: then `E² + (1 − |m + cos kₓ|)² ≤ |d(kₓ, k_y)|²` for every `k_y`: the edge
  band lies strictly inside the bulk gap;
* `edge_exists_iff`: normalizable edge states exist for some `kₓ` iff `|m| < 2`;
* `edge_iff_chern`: **away from the gap closings, edge states exist iff the Chern number of
  the bulk is nonzero**;
* `crossing`: the zero-energy edge modes sit at `kₓ ∈ {0, π}` with group velocity
  `dE/dkₓ = −cos kₓ = ∓1`, and `bulk_edge`: **the signed count of zero-energy edge crossings
  equals `−C`** in every gapped phase (`C = −1, +1, 0` for `0 < m < 2`, `−2 < m < 0`,
  `|m| > 2`).
-/

open Real Complex

namespace FormalPhys.QWZEdge

open FormalPhys.QWZ FormalPhys.QWZChern

/-- The half-plane QWZ Hamiltonian at edge momentum `kₓ`, sites `n ≥ 0`, `ψ_{−1} = 0`. -/
noncomputable def Hedge (m kx : ℝ) (ψ : ℕ → ℂ × ℂ) (n : ℕ) : ℂ × ℂ :=
  let M : ℂ := m + Real.cos kx
  let s : ℂ := Real.sin kx
  let p : ℂ × ℂ := if n = 0 then (0, 0) else ψ (n - 1)
  let q := ψ (n + 1)
  (M * (ψ n).1 + s * (ψ n).2 + (p.1 + p.2) / 2 + (q.1 - q.2) / 2,
   s * (ψ n).1 - M * (ψ n).2 - (p.1 + p.2) / 2 + (q.1 - q.2) / 2)

/-- **Consistency with the Bloch Hamiltonian:** `h₀ + e^{−ik}T + e^{ik}T† = H(kₓ, k)`. -/
theorem bloch (m kx k : ℝ) (a b : ℂ) :
    let M : ℂ := m + Real.cos kx
    let s : ℂ := Real.sin kx
    (M * a + s * b + Complex.exp (-(k * I)) * (a + b) / 2 + Complex.exp (k * I) * (a - b) / 2,
     s * a - M * b - Complex.exp (-(k * I)) * (a + b) / 2 + Complex.exp (k * I) * (a - b) / 2)
    = ((H m kx k).mulVec ![a, b] 0, (H m kx k).mulVec ![a, b] 1) := by
  intro M s
  have e1 : Complex.exp (k * I) = Real.cos k + Real.sin k * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e2 : Complex.exp (-(k * I)) = Real.cos k - Real.sin k * I := by
    rw [show -(↑k * I) = ↑(-k) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [e1, e2]
  simp only [H, d, M, s, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const]
  push_cast
  refine Prod.ext ?_ ?_ <;> ring_nf

/-- The edge-state amplitude ratio `λ = −(m + cos kₓ)`. -/
noncomputable def lam (m kx : ℝ) : ℝ := -(m + Real.cos kx)

/-- The edge state `ψ_n = λⁿ (1, −1)`. -/
noncomputable def ψedge (m kx : ℝ) (n : ℕ) : ℂ × ℂ := ((lam m kx : ℂ) ^ n, -(lam m kx : ℂ) ^ n)

/-- **The exact edge eigenstate:** `H ψ = −sin kₓ · ψ` on the half-plane, boundary included. -/
theorem edge_eigen (m kx : ℝ) (n : ℕ) :
    Hedge m kx (ψedge m kx) n = ((-Real.sin kx : ℝ) : ℂ) • ψedge m kx n := by
  unfold Hedge ψedge lam
  refine Prod.ext ?_ ?_
  · split_ifs <;> simp only [Prod.smul_mk, smul_eq_mul, pow_succ] <;> push_cast <;> ring
  · split_ifs <;> simp only [Prod.smul_mk, smul_eq_mul, pow_succ] <;> push_cast <;> ring

/-- **Normalizability:** `Σ ‖ψ_n‖² < ∞` iff `|m + cos kₓ| < 1`. -/
theorem edge_normalizable (m kx : ℝ) :
    Summable (fun n : ℕ => ‖(ψedge m kx n).1‖ ^ 2 + ‖(ψedge m kx n).2‖ ^ 2) ↔
      |m + Real.cos kx| < 1 := by
  have e : (fun n : ℕ => ‖(ψedge m kx n).1‖ ^ 2 + ‖(ψedge m kx n).2‖ ^ 2) =
      fun n => 2 * (lam m kx ^ 2) ^ n := by
    funext n
    simp only [ψedge, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [← pow_mul, mul_comm n 2, pow_mul, _root_.sq_abs]; ring
  rw [e, summable_mul_left_iff (by norm_num : (2 : ℝ) ≠ 0), summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _), lam, neg_sq, sq_lt_one_iff_abs_lt_one]

/-- **The edge band lies inside the bulk gap:** `E² + (1 − |M|)² ≤ |d(kₓ, k_y)|²`. -/
theorem edge_in_gap (m kx ky : ℝ) (h : |m + Real.cos kx| < 1) :
    (-Real.sin kx) ^ 2 + (1 - |m + Real.cos kx|) ^ 2 ≤ dsq m kx ky ∧
      (-Real.sin kx) ^ 2 < dsq m kx ky := by
  have hM := abs_nonneg (m + Real.cos kx)
  have key : (1 - |m + Real.cos kx|) ^ 2 ≤ Real.sin ky ^ 2 + (m + Real.cos kx + Real.cos ky) ^ 2 := by
    have hc := Real.sin_sq_add_cos_sq ky
    have h1 : -(|m + Real.cos kx|) * 1 ≤ (m + Real.cos kx) * Real.cos ky := by
      have := neg_abs_le ((m + Real.cos kx) * Real.cos ky)
      rw [abs_mul] at this
      nlinarith [Real.abs_cos_le_one ky, abs_nonneg (Real.cos ky)]
    nlinarith [_root_.sq_abs (m + Real.cos kx)]
  have hd : dsq m kx ky = Real.sin kx ^ 2 + (Real.sin ky ^ 2 + (m + Real.cos kx + Real.cos ky) ^ 2) := by
    simp only [dsq, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]; ring
  have hpos : 0 < (1 - |m + Real.cos kx|) ^ 2 := by
    have : 0 < 1 - |m + Real.cos kx| := by linarith
    positivity
  rw [hd, neg_sq]
  exact ⟨by linarith, by linarith⟩

/-- **Edge states exist for some `kₓ` iff `|m| < 2`.** -/
theorem edge_exists_iff (m : ℝ) : (∃ kx : ℝ, |m + Real.cos kx| < 1) ↔ |m| < 2 := by
  constructor
  · rintro ⟨kx, h⟩
    have := abs_add (m + Real.cos kx) (-Real.cos kx)
    rw [add_neg_cancel_right, abs_neg] at this
    linarith [Real.abs_cos_le_one kx]
  · intro h
    have h1 : -1 ≤ -m / 2 := by linarith [(abs_lt.1 h).2]
    have h2 : -m / 2 ≤ 1 := by linarith [(abs_lt.1 h).1]
    refine ⟨Real.arccos (-m / 2), ?_⟩
    rw [Real.cos_arccos h1 h2]
    rw [show m + -m / 2 = m / 2 by ring, _root_.abs_div, _root_.abs_two]
    linarith

/-- **Bulk–edge correspondence (existence):** away from the gap closings `m ∈ {−2, 0, 2}`,
normalizable edge states exist iff the bulk Chern number is nonzero. -/
theorem edge_iff_chern (m : ℝ) (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) :
    (∃ kx : ℝ, |m + Real.cos kx| < 1) ↔ chern m ≠ 0 := by
  rw [edge_exists_iff]
  constructor
  · intro h
    rcases lt_or_gt_of_ne h2 with hm | hm
    · rw [chern_topological_neg m (by linarith [(abs_lt.1 h).1]) hm]; norm_num
    · rw [chern_topological_pos m hm (by linarith [(abs_lt.1 h).2])]; norm_num
  · intro hc
    by_contra hn
    push_neg at hn
    have h' : 2 < |m| := by
      rcases eq_or_lt_of_le hn with e | e
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 e.symm with e' | e'
        · exact absurd e' h3
        · exact absurd e' h1
      · exact e
    exact hc (chern_trivial m h')

/-- The edge dispersion `E(kₓ) = −sin kₓ` has group velocity `−cos kₓ`. -/
theorem crossing (kx : ℝ) : HasDerivAt (fun k => -Real.sin k) (-Real.cos kx) kx :=
  (Real.hasDerivAt_sin kx).neg

/-- Zero-energy edge modes in the Brillouin zone sit at `kₓ ∈ {0, π}`. -/
theorem zero_modes (kx : ℝ) (h0 : 0 ≤ kx) (h1 : kx < 2 * π) :
    -Real.sin kx = 0 ↔ kx = 0 ∨ kx = π := by
  rw [neg_eq_zero, sin_zero_iff kx h0 h1]
  constructor
  · rintro ⟨s, rfl⟩; fin_cases s <;> simp [pt]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [pt]⟩
    · exact ⟨1, by simp [pt]⟩

/-- Signed count of normalizable zero-energy edge crossings, each weighted by the sign of its
group velocity `−cos kₓ` (`−1` at `kₓ = 0`, `+1` at `kₓ = π`). -/
noncomputable def edgeCount (m : ℝ) : ℤ :=
  (if |m + Real.cos 0| < 1 then -1 else 0) + (if |m + Real.cos π| < 1 then 1 else 0)

/-- **Bulk–edge correspondence (index form):** in every gapped phase the signed number of
chiral edge crossings equals `−C`. -/
theorem bulk_edge (m : ℝ) (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) :
    edgeCount m = -chern m := by
  unfold edgeCount
  rw [Real.cos_zero, Real.cos_pi]
  rcases lt_or_gt_of_ne h2 with hm | hm
  · by_cases hm2 : -2 < m
    · rw [chern_topological_neg m hm2 hm, if_pos (by rw [abs_lt]; constructor <;> linarith),
        if_neg (by rw [abs_lt]; push_neg; intro; linarith)]
      norm_num
    · have : m < -2 := lt_of_le_of_ne (not_lt.1 hm2) h1
      rw [chern_trivial m (by rw [abs_of_neg (by linarith)]; linarith),
        if_neg (by rw [abs_lt]; push_neg; intro; linarith),
        if_neg (by rw [abs_lt]; push_neg; intro; linarith)]
      norm_num
  · by_cases hm2 : m < 2
    · rw [chern_topological_pos m hm hm2, if_neg (by rw [abs_lt]; push_neg; intro; linarith),
        if_pos (by rw [abs_lt]; constructor <;> linarith)]
      norm_num
    · have : 2 < m := lt_of_le_of_ne (not_lt.1 hm2) (Ne.symm h3)
      rw [chern_trivial m (by rw [abs_of_pos (by linarith)]; linarith),
        if_neg (by rw [abs_lt]; push_neg; intro; linarith),
        if_neg (by rw [abs_lt]; push_neg; intro; linarith)]
      norm_num

end FormalPhys.QWZEdge
