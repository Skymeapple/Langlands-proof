import PhysChem.Contours

/-!
# Spontaneous magnetisation of the two-dimensional Ising model

At low temperature the boundary spins are felt in the middle of the box, however large the box is
(Peierls 1936). Together with `Ising1D.lean` (no transition in one dimension) this shows that
dimension matters.
-/

namespace PhysChem.Peierls

open Finset Real Relation

theorem box_connected (n : ℕ) (x o : Site n) : ReflTransGen (Adj (boxU n) (boxV n)) x o := by
  have hs : ∀ {p q : Site n}, ReflTransGen (Adj (boxU n) (boxV n)) p q →
      ReflTransGen (Adj (boxU n) (boxV n)) q p := by
    intro p q h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head h.symm
  have h1 : ∀ (i j : Fin (n + 1)), ReflTransGen (Adj (boxU n) (boxV n)) (0, j) (i, j) := by
    intro i j
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨.inl (i, j), .inl ⟨rfl, rfl⟩⟩
  have h2 : ∀ j : Fin (n + 1), ReflTransGen (Adj (boxU n) (boxV n)) (0, 0) (0, j) := by
    intro j
    induction j using Fin.induction with
    | zero => exact .refl
    | succ j ih => exact ih.tail ⟨.inr (0, j), .inl ⟨rfl, rfl⟩⟩
  exact (hs ((h2 x.2).trans (h1 x.1 x.2))).trans ((h2 o.2).trans (h1 o.1 o.2))

/-- The contour series, summed: with `x = 64 e^{-2β} < 1`, `P(-) ≤ x / (1 - x)²`. -/
theorem probMinus_box_le {β : ℝ} (hβ : 64 * exp (-(2 * β)) < 1) (n : ℕ) (o : Site n) :
    probMinus (boxU n) (boxV n) β (boxB n) o ≤
      64 * exp (-(2 * β)) / (1 - 64 * exp (-(2 * β))) ^ 2 := by
  classical
  set x := 64 * exp (-(2 * β)) with hx
  have hx0 : 0 < x := by positivity
  let F := univ.filter (IsContourSet (boxU n) (boxV n) (boxB n) o)
  let len : Finset (Site n) → ℕ := fun A => (cut (boxU n) (boxV n) A).card
  let M := Fintype.card (BoxEdge n)
  have hP : probMinus (boxU n) (boxV n) β (boxB n) o ≤
      ∑ A ∈ F, exp (-(2 * β * (len A : ℝ))) := by
    convert probMinus_le β fun y => box_connected n y o
  have hlen : ∀ A ∈ F, len A ∈ range (M + 1) := fun A _ =>
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have hfib : ∀ m, ∑ A ∈ F with len A = m, exp (-(2 * β * (len A : ℝ))) ≤ m * x ^ m := by
    intro m
    have h1 : ∑ A ∈ F with len A = m, exp (-(2 * β * (len A : ℝ))) =
        ((F.filter fun A => len A = m).card : ℝ) * exp (-(2 * β)) ^ m := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun A hA => ?_
      rw [(mem_filter.mp hA).2, ← exp_natCast_mul]
      congr 1; ring
    have h2 : (F.filter fun A => len A = m).card ≤ m * 64 ^ m := by
      rw [filter_filter]
      convert card_contourSets_le n m o
    have h3 : ((F.filter fun A => len A = m).card : ℝ) ≤ m * 64 ^ m := by exact_mod_cast h2
    rw [h1, hx, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := x)
    (by rw [norm_eq_abs, abs_of_pos hx0]; exact hβ)
  calc _ ≤ ∑ A ∈ F, exp (-(2 * β * (len A : ℝ))) := hP
    _ = ∑ m ∈ range (M + 1), ∑ A ∈ F with len A = m, exp (-(2 * β * (len A : ℝ))) :=
        (sum_fiberwise_of_maps_to hlen _).symm
    _ ≤ ∑ m ∈ range (M + 1), (m : ℝ) * x ^ m := sum_le_sum fun m _ => hfib m
    _ ≤ _ := sum_le_hasSum _ (fun m _ => by positivity) hsum

/-- **Low temperature.** With `+` boundary spins, for every `β ≥ log 512 / 2`, every box and every
site, the probability of a `-` spin is at most `1/4`. -/
theorem probMinus_le_quarter {β : ℝ} (hβ : log 512 / 2 ≤ β) (n : ℕ) (o : Site n) :
    probMinus (boxU n) (boxV n) β (boxB n) o ≤ 1 / 4 := by
  have h1 : exp (-(2 * β)) ≤ 1 / 512 := by
    have : exp (-(2 * β)) ≤ exp (-log 512) := exp_le_exp.mpr (by linarith)
    rwa [exp_neg (log 512), exp_log (by norm_num), ← one_div] at this
  have h0 := exp_pos (-(2 * β))
  refine (probMinus_box_le (by linarith) n o).trans ?_
  set x := 64 * exp (-(2 * β)) with hx
  have hx1 : x ≤ 1 / 8 := by linarith
  have hx0 : 0 < x := by positivity
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

/-- Mean spin at `o` with `+` boundary condition. -/
noncomputable def magnetisation (n : ℕ) (β : ℝ) (o : Site n) : ℝ :=
  (∑ σ ∈ configs (boxB n), spin (σ o) * weight (boxU n) (boxV n) β σ) /
    ∑ σ ∈ configs (boxB n), weight (boxU n) (boxV n) β σ

theorem magnetisation_eq (n : ℕ) (β : ℝ) (o : Site n) :
    magnetisation n β o = 1 - 2 * probMinus (boxU n) (boxV n) β (boxB n) o := by
  have hZ : 0 < ∑ σ ∈ configs (boxB n), weight (boxU n) (boxV n) β σ :=
    sum_pos (fun _ _ => exp_pos _) ⟨fun _ => true, by simp [configs]⟩
  have h : ∑ σ ∈ configs (boxB n), spin (σ o) * weight (boxU n) (boxV n) β σ =
      ∑ σ ∈ configs (boxB n), weight (boxU n) (boxV n) β σ -
        2 * ∑ σ ∈ (configs (boxB n)).filter (fun σ => σ o = false),
          weight (boxU n) (boxV n) β σ := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    cases σ o <;> simp [spin]; ring
  rw [magnetisation, probMinus, h, sub_div, div_self hZ.ne', mul_div_assoc]

/-- **Spontaneous magnetisation in two dimensions.** For `β ≥ log 512 / 2` the mean spin is at
least `1/2` at every site of every box. -/
theorem half_le_magnetisation {β : ℝ} (hβ : log 512 / 2 ≤ β) (n : ℕ) (o : Site n) :
    1 / 2 ≤ magnetisation n β o := by
  rw [magnetisation_eq]
  linarith [probMinus_le_quarter hβ n o]

end PhysChem.Peierls
