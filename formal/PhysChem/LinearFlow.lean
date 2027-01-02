import Mathlib

/-!
# Global solutions of Lipschitz equations with continuous coefficients

`x' = B(t, x)` in a Banach space, where `t ↦ B(t, x)` is continuous for each `x` and the Lipschitz
constant is bounded on bounded time intervals. The linear case needs only strong continuity. Mathlib's Picard–Lindelöf theorem is local; the right-hand side is clipped
to a ball that the solution cannot leave.
-/

namespace PhysChem

open Set Real
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Grönwall, in both directions of time. -/
theorem norm_le_exp_of_deriv {α α' : ℝ → F} {K T : ℝ}
    (h : ∀ t, |t| < T → HasDerivAt α (α' t) t) (hb : ∀ t, |t| < T → ‖α' t‖ ≤ K * ‖α t‖)
    {t : ℝ} (ht : |t| < T) : ‖α t‖ ≤ ‖α 0‖ * exp (K * |t|) := by
  have fwd : ∀ {β β' : ℝ → F}, (∀ t, |t| < T → HasDerivAt β (β' t) t) →
      (∀ t, |t| < T → ‖β' t‖ ≤ K * ‖β t‖) → ∀ {t : ℝ}, 0 ≤ t → |t| < T →
      ‖β t‖ ≤ ‖β 0‖ * exp (K * t) := by
    intro β β' h hb t h0 ht
    rw [abs_of_nonneg h0] at ht
    have hm : ∀ x, 0 ≤ x → x ≤ t → |x| < T := fun x hx hxt => by
      rw [abs_of_nonneg hx]; exact hxt.trans_lt ht
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := β) (f' := β') (δ := ‖β 0‖) (K := K)
      (ε := 0) (a := 0) (b := t)
      (fun x hx => (h x (hm x hx.1 hx.2)).continuousAt.continuousWithinAt)
      (fun x hx => (h x (hm x hx.1 hx.2.le)).hasDerivWithinAt) le_rfl
      (fun x hx => by rw [add_zero]; exact hb x (hm x hx.1 hx.2.le)) t ⟨h0, le_rfl⟩
    rwa [gronwallBound_ε0, sub_zero] at this
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0]; exact fwd h hb h0 ht
  · have h1 := fwd (β := fun s => α (-s)) (β' := fun s => -α' (-s)) (t := -t)
      (fun s hs => by
        have := (h (-s) (by rwa [abs_neg])).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using this)
      (fun s hs => by rw [norm_neg]; exact hb (-s) (by rwa [abs_neg])) (by linarith)
      (by rwa [abs_neg])
    simpa [abs_of_nonpos h0] using h1

/-- Radial clipping to the ball of radius `R`. -/
noncomputable def clipBall (R : ℝ) (x : F) : F := (R / max R ‖x‖) • x

theorem clipBall_norm {R : ℝ} (hR : 0 < R) (x : F) : ‖clipBall R x‖ ≤ R ∧ ‖clipBall R x‖ ≤ ‖x‖ := by
  have hm : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have h : ‖clipBall R x‖ = R * ‖x‖ / max R ‖x‖ := by
    rw [clipBall, norm_smul, norm_of_nonneg (by positivity)]; ring
  rw [h, div_le_iff₀ hm, div_le_iff₀ hm]
  exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le, by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)⟩

theorem clipBall_eq {R : ℝ} (hR : 0 < R) {x : F} (hx : ‖x‖ ≤ R) : clipBall R x = x := by
  rw [clipBall, max_eq_left hx, div_self hR.ne', one_smul]

theorem clipBall_lipschitz {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (clipBall R : F → F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hx : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have hy : 0 < max R ‖y‖ := lt_max_of_lt_left hR
  have e : clipBall R x - clipBall R y =
      (R / max R ‖x‖) • (x - y) + (R / max R ‖x‖ - R / max R ‖y‖) • y := by
    simp only [clipBall]; module
  have h1 : R / max R ‖x‖ ≤ 1 := (div_le_one hx).mpr (le_max_left _ _)
  have h2 : |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖ := by
    have := abs_max_sub_max_le_abs ‖y‖ ‖x‖ R
    rw [max_comm R, max_comm R]
    exact this.trans ((abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x))
  have h3 : ‖(R / max R ‖x‖ - R / max R ‖y‖) • y‖ ≤ ‖x - y‖ := by
    have e2 : R / max R ‖x‖ - R / max R ‖y‖ =
        R / max R ‖x‖ * ((max R ‖y‖ - max R ‖x‖) / max R ‖y‖) := by field_simp
    have h4 : ‖y‖ / max R ‖y‖ ≤ 1 := (div_le_one hy).mpr (le_max_right _ _)
    rw [norm_smul, e2, norm_mul, norm_of_nonneg (show 0 ≤ R / max R ‖x‖ by positivity), norm_div,
      norm_of_nonneg hy.le, norm_eq_abs]
    calc _ = R / max R ‖x‖ * (|max R ‖y‖ - max R ‖x‖| * (‖y‖ / max R ‖y‖)) := by ring
      _ ≤ 1 * (|max R ‖y‖ - max R ‖x‖| * 1) := by gcongr
      _ ≤ _ := by rw [one_mul, mul_one]; exact h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_of_nonneg (show 0 ≤ R / max R ‖x‖ by positivity)]
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - y))
  rw [NNReal.coe_ofNat]; linarith

/-- Global solutions of `x' = B(t, x)`, for `B` Lipschitz in `x` and bounded at `x = 0`, uniformly on
bounded time intervals. -/
theorem exists_global [CompleteSpace F] (B : ℝ → F → F)
    (hc : ∀ x, Continuous fun t => B t x)
    (hb : ∀ T, ∃ K : ℝ≥0, ∀ t, |t| ≤ T → LipschitzWith K (B t) ∧ ‖B t 0‖ ≤ K) (x₀ : F) :
    ∃ α : ℝ → F, α 0 = x₀ ∧ ∀ t, HasDerivAt α (B t (α t)) t := by
  have loc : ∀ n : ℕ, ∃ α : ℝ → F, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt α (B t (α t)) t := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨K, hK⟩ := hb (n + 1)
    have hK0 : (0 : ℝ) ≤ K := K.2
    have hg : ∀ t, |t| ≤ (n + 1 : ℝ) → ∀ x, ‖B t x‖ ≤ K * (‖x‖ + 1) := fun t ht x => by
      have h1 := (hK t ht).1.dist_le_mul x 0
      rw [dist_eq_norm, dist_zero_right] at h1
      have h2 := norm_le_norm_sub_add (B t x) (B t 0)
      linarith [(hK t ht).2]
    set R := max ‖x₀‖ 1 * exp (2 * K * (n + 1)) + 1 with hR
    have hR0 : 0 < R := by positivity
    have hp : IsPicardLindelof (fun t x => B t (clipBall R x)) (tmin := -(n + 1 : ℝ)) (tmax := n + 1)
        ⟨0, by constructor <;> linarith⟩ x₀ ⟨K * (R + 1) * (n + 1), by positivity⟩ 0
        ⟨K * (R + 1), by positivity⟩ (K * 2) := by
      constructor
      · intro t ht
        exact ((hK t (abs_le.mpr ht)).1.comp (clipBall_lipschitz hR0)).lipschitzOnWith
      · exact fun x _ => (hc _).continuousOn
      · intro t ht x _
        exact (hg t (abs_le.mpr ht) _).trans (mul_le_mul_of_nonneg_left
          (by linarith [(clipBall_norm hR0 x).1]) hK0)
      · simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
        exact le_rfl
    obtain ⟨α, h0, h⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hd : ∀ t, |t| < (n + 1 : ℝ) → HasDerivAt α (B t (clipBall R (α t))) t := fun t ht =>
      (h t (abs_le.mp ht.le)).hasDerivAt (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
    refine ⟨α, h0, fun t ht => ?_⟩
    have ht' : |t| < (n + 1 : ℝ) := abs_lt.mpr ht
    have h1 := norm_le_exp_of_deriv (α := fun s => (α s, (1 : ℝ))) (K := 2 * K) (T := n + 1)
      (fun s hs => (hd s hs).prodMk (hasDerivAt_const s (1 : ℝ))) (fun s hs => by
        have h3 := hg s hs.le (clipBall R (α s))
        have h4 := (clipBall_norm hR0 (α s)).2
        have h5 : ‖α s‖ ≤ ‖(α s, (1 : ℝ))‖ := norm_fst_le (α s, (1 : ℝ))
        have h6 : (1 : ℝ) ≤ ‖(α s, (1 : ℝ))‖ := by simpa using norm_snd_le (α s, (1 : ℝ))
        have h7 : ‖(B s (clipBall R (α s)), (0 : ℝ))‖ = ‖B s (clipBall R (α s))‖ := by
          simp [Prod.norm_def]
        rw [h7]
        nlinarith) ht'
    have h2 : ‖α t‖ ≤ R := by
      refine (norm_fst_le (α t, (1 : ℝ))).trans (h1.trans ?_)
      rw [h0, hR]
      have h8 : ‖(x₀, (1 : ℝ))‖ = max ‖x₀‖ 1 := by simp [Prod.norm_def]
      rw [h8]
      have : exp (2 * K * |t|) ≤ exp (2 * K * (n + 1)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht'.le (by positivity))
      have h9 : 0 ≤ max ‖x₀‖ 1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h9]
    have := hd t ht'
    rwa [clipBall_eq hR0 h2] at this
  choose α h0 hd using loc
  have agree : ∀ m n : ℕ, m ≤ n → ∀ t, |t| < (m + 1 : ℝ) → α m t = α n t := by
    intro m n hmn t ht
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    obtain ⟨K, hK⟩ := hb (m + 1)
    have h1 := norm_le_exp_of_deriv (α := fun t => α m t - α n t)
      (α' := fun t => B t (α m t) - B t (α n t)) (K := K) (T := m + 1)
      (fun s hs => (hd m s (abs_lt.mp hs)).sub (hd n s (abs_lt.mp (by linarith))))
      (fun s hs => by
        have := (hK s hs.le).1.dist_le_mul (α m s) (α n s)
        rwa [dist_eq_norm, dist_eq_norm] at this)
      ht
    rw [h0, h0, sub_self, norm_zero, zero_mul] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  refine ⟨fun t => α ⌈|t|⌉₊ t, h0 _, fun t => ?_⟩
  set n := ⌈|t|⌉₊ + 1 with hn
  have ht : |t| ≤ ⌈|t|⌉₊ := Nat.le_ceil _
  have hnhds : ∀ᶠ u in nhds t, α ⌈|u|⌉₊ u = α n u := by
    have : ∀ᶠ u in nhds t, |u| < |t| + 1 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [this] with u hu
    have h1 : |u| ≤ ⌈|u|⌉₊ := Nat.le_ceil _
    refine agree _ n (Nat.ceil_le.mpr ?_) u (by linarith)
    rw [hn]; push_cast; linarith
  have h := hd n t (abs_lt.mp (by rw [hn]; push_cast; linarith))
  have e := hnhds.self_of_nhds
  simp only [e]
  exact h.congr_of_eventuallyEq hnhds

theorem exists_global_linear [CompleteSpace F] (B : ℝ → F →L[ℝ] F)
    (hc : ∀ x, Continuous fun t => B t x) (hb : ∀ T, ∃ K, ∀ t, |t| ≤ T → ‖B t‖ ≤ K) (x₀ : F) :
    ∃ α : ℝ → F, α 0 = x₀ ∧ ∀ t, HasDerivAt α (B t (α t)) t := by
  refine exists_global (fun t => B t) hc (fun T => ?_) x₀
  obtain ⟨K, hK⟩ := hb T
  refine ⟨K.toNNReal, fun t ht => ⟨(B t).lipschitzWith.weaken ?_, by simp⟩⟩
  exact NNReal.coe_le_coe.mp ((hK t ht).trans (le_coe_toNNReal K))

end PhysChem
