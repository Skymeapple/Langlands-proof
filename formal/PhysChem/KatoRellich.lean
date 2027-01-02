import Mathlib

/-!
# Perturbing a non-negative self-adjoint operator

`A` is an unbounded self-adjoint operator with `⟪u, A u⟫ ≥ 0`, and `B` is symmetric on its domain.

* `isSelfAdjoint_add`: if `‖B u‖ ≤ a ‖A u‖ + b ‖u‖` with `a < 1`, then `A + B` is self-adjoint on the
  domain of `A` (Kato–Rellich).
* `isSelfAdjoint_and_bound`: if `‖B u‖² ≤ C ⟪u, A u⟫`, then moreover `⟪u, (A + B) u⟫ ≥ -(C/4) ‖u‖²`.
  This is the form in which Hardy's inequality controls the Coulomb potential.
-/

namespace PhysChem.Quantum

open Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Symmetric: `⟪T x, y⟫ = ⟪x, T y⟫` on the domain. -/
def IsSymm (T : H →ₗ.[ℂ] H) : Prop := ∀ x y : T.domain, ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ

/-- `A + B` for `B` defined on the domain of `A`. -/
def addOn (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) : H →ₗ.[ℂ] H := ⟨A.domain, A.toFun + B⟩

omit [CompleteSpace H] in
theorem addOn_apply (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) (u : A.domain) :
    addOn A B u = A u + B u := rfl

/-- A vector on which `A` acts weakly lies in the domain of a self-adjoint `A`. -/
theorem exists_mem_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {z w : H}
    (h : ∀ x : A.domain, ⟪w, (x : H)⟫_ℂ = ⟪z, A x⟫_ℂ) : ∃ hz : z ∈ A.domain, A ⟨z, hz⟩ = w := by
  have hd := hA.dense_domain
  have hz : z ∈ (LinearPMap.adjoint A).domain := LinearPMap.mem_adjoint_domain_of_exists z ⟨w, h⟩
  have hw : LinearPMap.adjoint A ⟨z, hz⟩ = w := LinearPMap.adjoint_apply_eq hd ⟨z, hz⟩ h
  have hg : (z, w) ∈ (LinearPMap.adjoint A).graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨⟨z, hz⟩, rfl, hw⟩
  rw [show LinearPMap.adjoint A = A from hA] at hg
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hg
  obtain ⟨y, hy⟩ := y
  obtain rfl : y = z := hy1
  exact ⟨hy, hy2⟩

theorem isSymm_of_isSelfAdjoint {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) : IsSymm A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [show LinearPMap.adjoint A = A from hA] at h
  exact h

/-- A densely defined symmetric operator with `T + l` onto, for one real `l`, is self-adjoint. -/
theorem isSelfAdjoint_of_surjective {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hs : IsSymm T) (l : ℝ) (hsurj : ∀ w, ∃ x : T.domain, T x + (l : ℂ) • (x : H) = w) :
    IsSelfAdjoint T := by
  refine le_antisymm ?_ (LinearPMap.IsFormalAdjoint.le_adjoint hd hs)
  refine LinearPMap.le_of_le_graph fun p hp => ?_
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hp
  obtain ⟨x, hx⟩ := hsurj (LinearPMap.adjoint T y + (l : ℂ) • (y : H))
  have hadj : ∀ u : T.domain, ⟪LinearPMap.adjoint T y, (u : H)⟫_ℂ = ⟪(y : H), T u⟫_ℂ := fun u =>
    LinearPMap.adjoint_isFormalAdjoint hd y u
  have h0 : ∀ u : T.domain, ⟪(x : H) - y, T u + (l : ℂ) • (u : H)⟫_ℂ = 0 := by
    intro u
    have h1 : ⟪T x + (l : ℂ) • (x : H), (u : H)⟫_ℂ =
        ⟪LinearPMap.adjoint T y + (l : ℂ) • (y : H), (u : H)⟫_ℂ := by rw [hx]
    simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal, hadj, hs x u] at h1
    simp only [inner_sub_left, inner_add_right, inner_smul_right]
    linear_combination h1
  obtain ⟨u, hu⟩ := hsurj ((x : H) - y)
  have h1 := h0 u
  rw [hu, inner_self_eq_zero, sub_eq_zero] at h1
  refine (LinearPMap.mem_graph_iff _).mpr ⟨x, h1.trans hy1, ?_⟩
  rw [← hy2]
  rw [h1] at hx
  exact add_right_cancel hx

section Nonneg

variable {A : H →ₗ.[ℂ] H}

omit [CompleteSpace H] in
theorem norm_add_smul_sq (l : ℝ) (u : A.domain) : ‖A u + (l : ℂ) • (u : H)‖ ^ 2 =
    ‖A u‖ ^ 2 + 2 * l * (⟪(u : H), A u⟫_ℂ).re + l ^ 2 * ‖(u : H)‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) (A u) ((l : ℂ) • (u : H))
  have hs : (⟪A u, (u : H)⟫_ℂ).re = (⟪(u : H), A u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [h, inner_smul_right, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, ← hs]
  simp
  ring

omit [CompleteSpace H] in
theorem norm_le_norm_add (hpos : ∀ u : A.domain, 0 ≤ (⟪(u : H), A u⟫_ℂ).re) {l : ℝ} (hl : 0 ≤ l)
    (u : A.domain) : ‖A u‖ ≤ ‖A u + (l : ℂ) • (u : H)‖ ∧
      l * ‖(u : H)‖ ≤ ‖A u + (l : ℂ) • (u : H)‖ := by
  have h := norm_add_smul_sq l u
  have h1 : 0 ≤ 2 * l * (⟪(u : H), A u⟫_ℂ).re := mul_nonneg (by linarith) (hpos u)
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _); rw [h]; nlinarith [sq_nonneg (l * ‖(u : H)‖)]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _); rw [h]; nlinarith [sq_nonneg ‖A u‖]

/-- `A + l` is onto for every `l > 0`. -/
theorem surjective_add (hA : IsSelfAdjoint A)
    (hpos : ∀ u : A.domain, 0 ≤ (⟪(u : H), A u⟫_ℂ).re) {l : ℝ} (hl : 0 < l) (w : H) :
    ∃ x : A.domain, A x + (l : ℂ) • (x : H) = w := by
  let L : A.domain →ₗ[ℂ] H := A.toFun + (l : ℂ) • A.domain.subtype
  have hL : ∀ u, L u = A u + (l : ℂ) • (u : H) := fun _ => rfl
  have hclosed : IsClosed (LinearMap.range L : Set H) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hy
    choose x hx using hv
    have hc : CauchySeq fun n => (x n : H) := by
      have hvc := hlim.cauchySeq
      rw [Metric.cauchySeq_iff] at hvc ⊢
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := hvc (l * ε) (by positivity)
      refine ⟨n₀, fun m hm n hn => ?_⟩
      have h1 := hn₀ m hm n hn
      have h2 := (norm_le_norm_add hpos hl.le (x m - x n)).2
      rw [← hL, map_sub, hx, hx] at h2
      rw [dist_eq_norm] at h1 ⊢
      exact lt_of_mul_lt_mul_left (h2.trans_lt h1) hl.le
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    have hAx : Tendsto (fun n => A (x n)) atTop (𝓝 (y - (l : ℂ) • z)) := by
      have : (fun n => A (x n)) = fun n => v n - (l : ℂ) • (x n : H) := by
        funext n; rw [← hx, hL]; abel
      rw [this]
      exact hlim.sub (hz.const_smul _)
    have hg : (z, y - (l : ℂ) • z) ∈ A.graph := by
      have hcl : IsClosed (A.graph : Set (H × H)) := hA.isClosed
      exact hcl.mem_of_tendsto (hz.prodMk_nhds hAx)
        (Eventually.of_forall fun n => A.mem_graph (x n))
    obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff _).mp hg
    refine ⟨u, ?_⟩
    rw [hL, hu2, hu1]; simp
  have hbot : (LinearMap.range L)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
    have h0 : ∀ u : A.domain, ⟪-((l : ℂ) • z), (u : H)⟫_ℂ = ⟪z, A u⟫_ℂ := by
      intro u
      have h1 := (Submodule.mem_orthogonal' _ _).mp hz (L u) ⟨u, rfl⟩
      rw [hL, inner_add_right, inner_smul_right] at h1
      rw [inner_neg_left, inner_smul_left, Complex.conj_ofReal]
      linear_combination -h1
    obtain ⟨hz', hz2⟩ := exists_mem_domain hA h0
    have h1 := hpos ⟨z, hz'⟩
    rw [hz2, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : 0 ≤ -(l * ‖z‖ ^ 2) := by
      convert h1 using 1
      simp [← Complex.ofReal_pow]
    have h3 : ‖z‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _)))
  have : CompleteSpace (LinearMap.range L) := hclosed.completeSpace_coe
  have htop := Submodule.orthogonal_eq_bot_iff.mp hbot
  have : w ∈ LinearMap.range L := htop ▸ Submodule.mem_top
  exact this

/-- **Kato–Rellich theorem** for non-negative `A`. -/
theorem isSelfAdjoint_add (hA : IsSelfAdjoint A)
    (hpos : ∀ u : A.domain, 0 ≤ (⟪(u : H), A u⟫_ℂ).re) (B : A.domain →ₗ[ℂ] H)
    (hB : ∀ u v : A.domain, ⟪B u, (v : H)⟫_ℂ = ⟪(u : H), B v⟫_ℂ) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a < 1) (hb : 0 ≤ b) (h : ∀ u : A.domain, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) :
    IsSelfAdjoint (addOn A B) := by
  set l := 2 * b / (1 - a) + 1
  have h1a : 0 < 1 - a := by linarith
  have hl : 0 < l := by positivity
  set q := a + b / l
  have hq0 : 0 ≤ q := by positivity
  have hq : q < 1 := by
    have : b / l < 1 - a := by
      rw [div_lt_iff₀ hl]
      have : (1 - a) * l = 2 * b + (1 - a) := by simp only [l]; field_simp
      rw [this]; linarith
    simp only [q]; linarith
  -- `B` is small compared with `A + l`
  have hsmall : ∀ u : A.domain, ‖B u‖ ≤ q * ‖A u + (l : ℂ) • (u : H)‖ := by
    intro u
    obtain ⟨h1, h2⟩ := norm_le_norm_add hpos hl.le u
    have h3 : ‖(u : H)‖ ≤ ‖A u + (l : ℂ) • (u : H)‖ / l := by rw [le_div_iff₀ hl]; linarith
    calc _ ≤ a * ‖A u‖ + b * ‖(u : H)‖ := h u
      _ ≤ a * ‖A u + (l : ℂ) • (u : H)‖ + b * (‖A u + (l : ℂ) • (u : H)‖ / l) := by gcongr
      _ = _ := by simp only [q]; ring
  refine isSelfAdjoint_of_surjective hA.dense_domain (fun (x y : A.domain) => ?_) l fun w => ?_
  · change ⟪A x + B x, (y : H)⟫_ℂ = ⟪(x : H), A y + B y⟫_ℂ
    rw [inner_add_left, inner_add_right, hB]
    congr 1
    exact isSymm_of_isSelfAdjoint hA x y
  · choose r hr using fun w => surjective_add hA hpos hl w
    have hcon : ContractingWith ⟨q, hq0⟩ fun v => w - B (r v) := by
      refine ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have h1 := hsmall (r v' - r v)
      have h2 : A (r v' - r v) + (l : ℂ) • ((r v' - r v : A.domain) : H) = v' - v := by
        rw [LinearPMap.map_sub, Submodule.coe_sub]
        have h3 := congrArg₂ (· - ·) (hr v') (hr v)
        rw [← h3, smul_sub]
        abel
      rw [h2, map_sub] at h1
      calc _ = ‖B (r v') - B (r v)‖ := by congr 1; abel
        _ ≤ q * ‖v' - v‖ := h1
        _ = _ := by rw [norm_sub_rev]; rfl
    have hfix : w - B (r (hcon.fixedPoint _)) = hcon.fixedPoint _ := hcon.fixedPoint_isFixedPt
    refine ⟨r (hcon.fixedPoint _), ?_⟩
    change A _ + B _ + _ = w
    rw [add_right_comm, hr, ← eq_sub_iff_add_eq]
    exact hfix.symm

/-- If `‖B u‖² ≤ C ⟪u, A u⟫`, then `A + B` is self-adjoint and bounded below by `-C/4`. -/
theorem isSelfAdjoint_and_bound (hA : IsSelfAdjoint A)
    (hpos : ∀ u : A.domain, 0 ≤ (⟪(u : H), A u⟫_ℂ).re) (B : A.domain →ₗ[ℂ] H)
    (hB : ∀ u v : A.domain, ⟪B u, (v : H)⟫_ℂ = ⟪(u : H), B v⟫_ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : A.domain, ‖B u‖ ^ 2 ≤ C * (⟪(u : H), A u⟫_ℂ).re) :
    IsSelfAdjoint (addOn A B) ∧
      ∀ u : A.domain, -(C / 4) * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), A u + B u⟫_ℂ).re := by
  have hcs : ∀ v w : H, |(⟪v, w⟫_ℂ).re| ≤ ‖v‖ * ‖w‖ := fun v w =>
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm v w)
  constructor
  · refine isSelfAdjoint_add hA hpos B hB (a := 1 / 2) (b := C / 2) (by norm_num) (by norm_num)
      (by positivity) fun u => le_of_sq_le_sq ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcs u (A u))) hC
    nlinarith [h u, sq_nonneg (‖A u‖ - C * ‖(u : H)‖)]
  · intro u
    rw [inner_add_right, Complex.add_re]
    set k := (⟪(u : H), A u⟫_ℂ).re
    have h1 := (abs_le.mp (hcs u (B u))).1
    -- `‖u‖ ‖B u‖ ≤ k + (C/4) ‖u‖²`
    have h2 : ‖(u : H)‖ * ‖B u‖ ≤ k + C / 4 * ‖(u : H)‖ ^ 2 := by
      refine le_of_sq_le_sq ?_ (add_nonneg (hpos u) (by positivity))
      have h3 := mul_le_mul_of_nonneg_left (h u) (sq_nonneg ‖(u : H)‖)
      nlinarith [sq_nonneg (k - C / 4 * ‖(u : H)‖ ^ 2)]
    linarith

end Nonneg

end PhysChem.Quantum
