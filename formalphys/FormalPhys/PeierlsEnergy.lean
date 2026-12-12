import FormalPhys.Peierls

/-!
# The Peierls energy estimate and the assembled low-temperature bound

For a Gibbs measure `P(σ) = e^{−βH(σ)}/Z` on a finite configuration space:

* `contour_removal`: **if an injective map `T` on the event `A` lowers the energy by `c`
  (flipping the spins inside a contour of length `L` lowers it by `c = 2L`), then
  `P(A) ≤ e^{−βc}`**;
* `union_bound`: `P(⋃ A_γ) ≤ Σ_γ P(A_γ)`;
* `group_by_length`: `Σ_γ e^{−2β|γ|} ≤ Σ_L N_L e^{−2βL}` for the numbers `N_L` of contours
  of length `L`;
* `count_le`: `⌈L/2⌉` crossing positions (`PeierlsDistance.lean`) times `4·3^{L−1}`
  non-backtracking walks (`Peierls.walks_card`) is at most `L·3^L`;
* `peierls_assembled`: **if the event `{σ₀ = −}` is covered by the events "`γ` is a contour of
  `σ`", each removable at energy gain `2|γ|`, and there are at most `L·3^L` contours of length
  `L`, then `P(σ₀ = −) < ½` whenever `e^{−2β} ≤ 1/12`**.
-/

open Finset Real

namespace FormalPhys.PeierlsEnergy

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Unnormalized Gibbs weight. -/
noncomputable def w (β : ℝ) (H : Ω → ℝ) (σ : Ω) : ℝ := exp (-β * H σ)

/-- Gibbs probability of an event. -/
noncomputable def prob (β : ℝ) (H : Ω → ℝ) (A : Finset Ω) : ℝ :=
  (∑ σ ∈ A, w β H σ) / ∑ σ, w β H σ

omit [DecidableEq Ω] in
theorem Z_pos [Nonempty Ω] (β : ℝ) (H : Ω → ℝ) : 0 < ∑ σ, w β H σ :=
  Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- **Contour removal.** -/
theorem contour_removal [Nonempty Ω] (β c : ℝ) (H : Ω → ℝ) (A : Finset Ω) (T : Ω → Ω)
    (hT : Set.InjOn T A) (hE : ∀ σ ∈ A, H (T σ) = H σ - c) :
    prob β H A ≤ exp (-β * c) := by
  unfold prob
  rw [div_le_iff₀ (Z_pos β H)]
  have h1 : ∑ σ ∈ A, w β H σ = exp (-β * c) * ∑ σ ∈ A, w β H (T σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [w, w, hE σ hσ, ← exp_add]; congr 1; ring
  have h2 : ∑ σ ∈ A, w β H (T σ) = ∑ τ ∈ A.image T, w β H τ :=
    (Finset.sum_image fun a ha b hb h => hT ha hb h).symm
  have h3 : ∑ τ ∈ A.image T, w β H τ ≤ ∑ τ, w β H τ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (exp_pos _).le)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le

omit [Fintype Ω] in
theorem sum_biUnion_le {ι : Type*} [DecidableEq ι] (f : Ω → ℝ) (hf : ∀ σ, 0 ≤ f σ)
    (Γ : Finset ι) (A : ι → Finset Ω) :
    ∑ σ ∈ Γ.biUnion A, f σ ≤ ∑ γ ∈ Γ, ∑ σ ∈ A γ, f σ := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | @insert a Γ ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (f := f) (s₁ := A a) (s₂ := Γ.biUnion A)
    have h0 : 0 ≤ ∑ σ ∈ A a ∩ Γ.biUnion A, f σ := Finset.sum_nonneg fun σ _ => hf σ
    linarith

/-- **Union bound.** -/
theorem union_bound {ι : Type*} [DecidableEq ι] (β : ℝ) (H : Ω → ℝ) (Γ : Finset ι) (A : ι → Finset Ω)
    (B : Finset Ω) (hB : B ⊆ Γ.biUnion A) : prob β H B ≤ ∑ γ ∈ Γ, prob β H (A γ) := by
  unfold prob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (exp_pos _).le)
  calc ∑ σ ∈ B, w β H σ ≤ ∑ σ ∈ Γ.biUnion A, w β H σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => (exp_pos _).le)
    _ ≤ ∑ γ ∈ Γ, ∑ σ ∈ A γ, w β H σ :=
        sum_biUnion_le _ (fun _ => (exp_pos _).le) Γ A

/-- Grouping contours by length. -/
theorem group_by_length {ι : Type*} (Γ : Finset ι) (len : ι → ℕ) (f : ℕ → ℝ) (M : ℕ) (hM : ∀ γ ∈ Γ, len γ < M) :
    ∑ γ ∈ Γ, f (len γ) = ∑ L ∈ range M, ((Γ.filter (fun γ => len γ = L)).card : ℝ) * f L := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := len) (t := range M)
    (fun γ hγ => Finset.mem_range.2 (hM γ hγ))]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.sum_congr rfl (fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- The counting bound: `⌈L/2⌉ · 4 · 3^{L−1} ≤ L · 3^L` for `L ≥ 2` (contours have `L ≥ 4`). -/
theorem count_le (L : ℕ) (hL : 2 ≤ L) : (L + 1) / 2 * (4 * 3 ^ (L - 1)) ≤ L * 3 ^ L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  have : (m + 1 + 1) / 2 * 4 ≤ (m + 1) * 3 := by omega
  nlinarith [pow_pos (show 0 < 3 by norm_num) m]

/-- **The assembled Peierls bound.** -/
theorem peierls_assembled [Nonempty Ω] {ι : Type*} [DecidableEq ι] (β : ℝ)
    (hβ : exp (-2 * β) ≤ 1 / 12) (H : Ω → ℝ) (Γ : Finset ι) (len : ι → ℕ)
    (A : ι → Finset Ω) (T : ι → Ω → Ω) (hT : ∀ γ ∈ Γ, Set.InjOn (T γ) (A γ))
    (hE : ∀ γ ∈ Γ, ∀ σ ∈ A γ, H (T γ σ) = H σ - 2 * len γ)
    (B : Finset Ω) (hB : B ⊆ Γ.biUnion A)
    (hcount : ∀ L, ((Γ.filter (fun γ => len γ = L)).card : ℝ) ≤ L * 3 ^ L) :
    prob β H B < 1 / 2 := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ γ ∈ Γ, len γ < M :=
    ⟨Γ.sup len + 1, fun γ hγ => Nat.lt_succ_of_le (Finset.le_sup hγ)⟩
  set x := 3 * exp (-2 * β)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by simp only [x]; linarith
  have h1 := union_bound β H Γ A B hB
  have h2 : ∑ γ ∈ Γ, prob β H (A γ) ≤ ∑ γ ∈ Γ, exp (-2 * β) ^ len γ := by
    refine Finset.sum_le_sum fun γ hγ => ?_
    have := contour_removal β (2 * len γ) H (A γ) (T γ) (hT γ hγ) (hE γ hγ)
    rw [← exp_nat_mul]
    convert this using 2; ring
  have h3 := group_by_length Γ len (fun L => exp (-2 * β) ^ L) M hM
  have h4 : ∑ L ∈ range M, ((Γ.filter (fun γ => len γ = L)).card : ℝ) * exp (-2 * β) ^ L ≤
      ∑ L ∈ range M, (L : ℝ) * x ^ L := by
    refine Finset.sum_le_sum fun L _ => ?_
    calc ((Γ.filter (fun γ => len γ = L)).card : ℝ) * exp (-2 * β) ^ L
        ≤ (L * 3 ^ L) * exp (-2 * β) ^ L :=
          mul_le_mul_of_nonneg_right (hcount L) (by positivity)
      _ = L * x ^ L := by simp only [x]; rw [mul_pow]; ring
  have hsum : Summable (fun L : ℕ => (L : ℝ) * x ^ L) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg hx0]; exact hx1)
    simpa using this
  have h5 : ∑ L ∈ range M, (L : ℝ) * x ^ L ≤ ∑' L : ℕ, (L : ℝ) * x ^ L :=
    sum_le_tsum _ (fun L _ => by positivity) hsum
  have h6 := FormalPhys.Peierls.peierls_sum β hβ
  have : prob β H B ≤ 4 / 9 := by
    calc prob β H B ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := h4
      _ ≤ _ := h5
      _ ≤ 4 / 9 := h6
  linarith

end FormalPhys.PeierlsEnergy
