import PhysChem.Siphon

/-!
# Mass-action trajectories exist for all time and stay positive

For a conservative network (one with a strictly positive conserved weight) every positive initial
state has exactly one trajectory, defined and positive for all `t ≥ 0`.

Concentrations are clipped to `[0, M]`, which makes the rate equation globally Lipschitz and bounded.
Its solution conserves the weight whatever the clipping does, stays positive by comparison with
`x₀ e^{-(K+1)t}`, and so never leaves the region where clipping changes nothing.
-/

namespace PhysChem

open Finset Real Set
open scoped NNReal

/-! ## Global solutions of bounded Lipschitz equations -/

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_global_solution {f : E → E} {K : ℝ≥0} {L : ℝ} (hf : LipschitzWith K f)
    (hL : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t, HasDerivAt α (f (α t)) t := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x₀)
  have loc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt α (f (α t)) t := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hp : IsPicardLindelof (fun _ => f) (tmin := -(n + 1 : ℝ)) (tmax := n + 1)
        ⟨0, by constructor <;> linarith⟩ x₀ ⟨L * (n + 1), mul_nonneg hL0 hn.le⟩ 0 ⟨L, hL0⟩ K := by
      refine IsPicardLindelof.of_time_independent (fun x _ => hL x) hf.lipschitzOnWith ?_
      simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
      exact le_rfl
    obtain ⟨α, h0, h⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hd using loc
  have agree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Ioo (-(m + 1 : ℝ)) (m + 1)) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun _ _ => hf.lipschitzOnWith) ⟨by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)],
        by positivity⟩ (fun t ht => ⟨hd m t ht, trivial⟩)
      (fun t ht => ⟨hd n t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩) (by rw [h0, h0])
  refine ⟨fun t => α ⌈|t|⌉₊ t, h0 _, fun t => ?_⟩
  set n := ⌈|t|⌉₊ + 1 with hn
  have ht : |t| ≤ ⌈|t|⌉₊ := Nat.le_ceil _
  have hnhds : ∀ᶠ u in nhds t, α ⌈|u|⌉₊ u = α n u := by
    have : ∀ᶠ u in nhds t, |u| < |t| + 1 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [this] with u hu
    have h1 : |u| ≤ ⌈|u|⌉₊ := Nat.le_ceil _
    refine agree _ n (Nat.ceil_le.mpr ?_) (abs_lt.mp (by linarith))
    rw [hn]; push_cast; linarith
  have h := hd n t (abs_lt.mp (by rw [hn]; push_cast; linarith))
  have e := hnhds.self_of_nhds
  simp only [e]
  exact h.congr_of_eventuallyEq hnhds

end Global

namespace Network

variable {S R : Type*} [Fintype S] [Fintype R] {N : Network S R}

/-- Some strictly positive weight (such as mass) is unchanged by every reaction. -/
def Conservative (N : Network S R) : Prop := ∃ w : S → ℝ, (∀ s, 0 < w s) ∧ N.IsLaw w

/-- Clip every concentration to `[0, M]`. -/
def clip (M : ℝ) (x : S → ℝ) : S → ℝ := fun s => max 0 (min (x s) M)

theorem clip_mem {M : ℝ} (hM : 0 ≤ M) (x : S → ℝ) :
    clip M x ∈ Set.pi univ fun _ => Icc (0 : ℝ) M := fun _ _ =>
  ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩

theorem clip_eq {M : ℝ} {x : S → ℝ} (h0 : ∀ s, 0 ≤ x s) (h1 : ∀ s, x s ≤ M) : clip M x = x := by
  funext s; simp [clip, h0 s, h1 s]

theorem clip_lipschitz (M : ℝ) : LipschitzWith 1 (clip M : (S → ℝ) → S → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun s => le_trans ?_ (dist_le_pi_dist x y s)
  simp only [clip, Real.dist_eq]
  have h1 := abs_max_sub_max_le_abs (min (x s) M) (min (y s) M) 0
  have h2 := abs_min_sub_min_le_max (x s) M (y s) M
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
  rw [max_comm 0, max_comm 0]
  exact h1.trans h2

theorem rhs_contDiff : ContDiff ℝ 1 N.rhs := by
  unfold rhs flux mono
  fun_prop

/-- The clipped rate equation is Lipschitz and bounded. -/
theorem clipped_lipschitz_bounded (N : Network S R) {M : ℝ} (hM : 0 ≤ M) :
    (∃ K, LipschitzWith K fun x => N.rhs (clip M x)) ∧ ∃ L, ∀ x, ‖N.rhs (clip M x)‖ ≤ L := by
  have hc : IsCompact (Set.pi univ fun _ : S => Icc (0 : ℝ) M) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hv : Convex ℝ (Set.pi univ fun _ : S => Icc (0 : ℝ) M) := convex_pi fun _ _ => convex_Icc _ _
  constructor
  · obtain ⟨K, hK⟩ := (rhs_contDiff (N := N)).contDiffOn.exists_lipschitzOnWith one_ne_zero hv hc
    refine ⟨K * 1, lipschitzOnWith_univ.mp ?_⟩
    exact hK.comp (clip_lipschitz M).lipschitzOnWith fun x _ => clip_mem hM x
  · obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn (rhs_contDiff (N := N)).continuous.continuousOn
    exact ⟨L, fun x => hL _ (clip_mem hM x)⟩

/-- A species is consumed at most in proportion to its own concentration. -/
theorem exists_rhs_ge (N : Network S R) (M : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ z : S → ℝ, (∀ s, 0 ≤ z s) → (∀ s, z s ≤ M) → ∀ s, -(K * z s) ≤ N.rhs z s := by
  classical
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  let c : R → S → ℝ := fun r s => N.k r * (B ^ N.src r s * ∏ t ∈ univ.erase s, B ^ N.src r t) * N.src r s
  have hc : ∀ r s, 0 ≤ c r s := fun r s => by have := N.k_nonneg r; positivity
  refine ⟨∑ r, ∑ s, c r s, sum_nonneg fun r _ => sum_nonneg fun s _ => hc r s, ?_⟩
  intro z h0 h1 s
  have key : ∀ r, -(c r s * z s) ≤ N.flux z r * ((N.tgt r s : ℝ) - N.src r s) := by
    intro r
    have hm : 0 ≤ mono z (N.src r) := prod_nonneg fun t _ => pow_nonneg (h0 t) _
    have hf : 0 ≤ N.flux z r := mul_nonneg (N.k_nonneg r) hm
    have ht : 0 ≤ N.flux z r * (N.tgt r s : ℝ) := by positivity
    suffices h : N.flux z r * N.src r s ≤ c r s * z s by linarith
    rcases Nat.eq_zero_or_pos (N.src r s) with hz | hz
    · simp [c, hz]
    · have h2 : mono z (N.src r) ≤
          B ^ N.src r s * (∏ t ∈ univ.erase s, B ^ N.src r t) * z s := by
        unfold mono
        rw [← mul_prod_erase univ _ (mem_univ s)]
        have h3 : z s ^ N.src r s ≤ B ^ N.src r s * z s := by
          obtain ⟨m, hm⟩ : ∃ m, N.src r s = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hz).symm⟩
          rw [hm, pow_succ]
          refine mul_le_mul_of_nonneg_right ?_ (h0 s)
          exact (pow_le_pow_left₀ (h0 s) ((h1 s).trans (le_max_left _ _)) m).trans
            (pow_le_pow_right₀ hB (Nat.le_succ m))
        have h4 : ∏ t ∈ univ.erase s, z t ^ N.src r t ≤ ∏ t ∈ univ.erase s, B ^ N.src r t :=
          prod_le_prod₀ (fun t _ => pow_nonneg (h0 t) _) fun t _ =>
            pow_le_pow_left₀ (h0 t) ((h1 t).trans (le_max_left _ _)) _
        calc _ ≤ (B ^ N.src r s * z s) * ∏ t ∈ univ.erase s, B ^ N.src r t :=
              mul_le_mul h3 h4 (prod_nonneg fun t _ => pow_nonneg (h0 t) _)
                (mul_nonneg (by positivity) (h0 s))
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (N.k_nonneg r))
        (Nat.cast_nonneg (α := ℝ) (N.src r s))
      calc _ ≤ _ := this
        _ = c r s * z s := by simp only [c]; ring
  calc _ ≤ -((∑ r, c r s) * z s) := by
        refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ (h0 s))
        exact sum_le_sum fun r _ => single_le_sum (f := c r) (fun s _ => hc r s) (mem_univ s)
    _ = ∑ r, -(c r s * z s) := by rw [sum_mul, sum_neg_distrib]
    _ ≤ _ := sum_le_sum fun r _ => key r

/-- Solutions of the clipped equation that start positive stay positive. -/
theorem clipped_pos {M : ℝ} (hM : 0 ≤ M) {x : ℝ → S → ℝ} (h0 : ∀ s, 0 < x 0 s)
    (hx : ∀ t, HasDerivAt x (N.rhs (clip M (x t))) t) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    0 < x t s := by
  obtain ⟨K, hK, hlow⟩ := N.exists_rhs_ge M
  have hd : ∀ t, HasDerivAt (fun τ => x τ s) (N.rhs (clip M (x t)) s) t := fun t =>
    hasDerivAt_pi.mp (hx t) s
  have hb : ∀ t, HasDerivAt (fun τ => -(x 0 s * exp (-(K + 1) * τ)))
      (-(x 0 s * (exp (-(K + 1) * t) * (-(K + 1))))) t := fun t => by
    have : HasDerivAt (fun τ => -(K + 1) * τ) (-(K + 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(K + 1))
    exact (this.exp.const_mul _).neg
  have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
    (f := fun τ => -(x τ s)) (f' := fun τ => -(N.rhs (clip M (x τ)) s))
    (fun τ _ => (hd τ).neg.continuousAt.continuousWithinAt)
    (fun τ _ => (hd τ).neg.hasDerivWithinAt) (B := fun τ => -(x 0 s * exp (-(K + 1) * τ)))
    (by simp) hb (fun τ _ hτ => by
      have hτ : x τ s = x 0 s * exp (-(K + 1) * τ) := neg_injective hτ
      have hpos : 0 < x τ s := by rw [hτ]; exact mul_pos (h0 s) (exp_pos _)
      have h1 := hlow (clip M (x τ)) (fun s => (clip_mem hM (x τ) s trivial).1)
        (fun s => (clip_mem hM (x τ) s trivial).2) s
      have h2 : clip M (x τ) s ≤ x τ s := max_le hpos.le (min_le_left _ _)
      have h3 := mul_le_mul_of_nonneg_left h2 hK
      have h4 : -(x 0 s * (exp (-(K + 1) * τ) * (-(K + 1)))) = (K + 1) * x τ s := by rw [hτ]; ring
      rw [h4]; linarith) ⟨ht, le_rfl⟩
  have : 0 < x 0 s * exp (-(K + 1) * t) := mul_pos (h0 s) (exp_pos _)
  have key : -(x t s) ≤ -(x 0 s * exp (-(K + 1) * t)) := key
  linarith

/-- With a positive conserved weight, concentrations are bounded by the initial state. -/
theorem le_of_weight {w x x₀ : S → ℝ} (hw : ∀ s, 0 < w s) (hx : ∀ s, 0 ≤ x s)
    (h : ∑ s, w s * x s = ∑ s, w s * x₀ s) (s : S) :
    x s ≤ ∑ t, (∑ u, w u * x₀ u) / w t := by
  have hC : 0 ≤ ∑ u, w u * x₀ u := by
    rw [← h]; exact sum_nonneg fun s _ => mul_nonneg (hw s).le (hx s)
  have h1 : w s * x s ≤ ∑ u, w u * x₀ u := by
    rw [← h]
    exact single_le_sum (f := fun s => w s * x s) (fun s _ => mul_nonneg (hw s).le (hx s))
      (mem_univ s)
  calc x s ≤ (∑ u, w u * x₀ u) / w s := by rw [le_div_iff₀ (hw s)]; linarith
    _ ≤ _ := single_le_sum (f := fun t => (∑ u, w u * x₀ u) / w t)
        (fun t _ => div_nonneg hC (hw t).le) (mem_univ s)

/-- **Global existence and positivity.** -/
theorem Conservative.exists_solution (hN : N.Conservative) {x₀ : S → ℝ} (h0 : ∀ s, 0 < x₀ s) :
    ∃ x : ℝ → S → ℝ, x 0 = x₀ ∧ N.IsSolution x := by
  obtain ⟨w, hw, hl⟩ := hN
  set M := ∑ t, (∑ u, w u * x₀ u) / w t
  have hM : 0 ≤ M := sum_nonneg fun t _ =>
    div_nonneg (sum_nonneg fun u _ => mul_nonneg (hw u).le (h0 u).le) (hw t).le
  obtain ⟨⟨K, hK⟩, L, hL⟩ := N.clipped_lipschitz_bounded hM
  obtain ⟨x, hx0, hx⟩ := exists_global_solution hK hL x₀
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s := fun t ht s =>
    clipped_pos hM (by rw [hx0]; exact h0) hx ht s
  have hcons : ∀ t, ∑ s, w s * x t s = ∑ s, w s * x₀ s := by
    intro t
    have hd : ∀ t, HasDerivAt (fun τ => ∑ s, w s * x τ s) 0 t := by
      intro t
      have h : HasDerivAt (fun τ => ∑ s, w s * x τ s) (∑ s, w s * N.rhs (clip M (x t)) s) t :=
        HasDerivAt.fun_sum fun s _ => (hasDerivAt_pi.mp (hx t) s).const_mul (w s)
      rw [sum_mul_rhs] at h
      have hl' : ∀ r, dot w (N.tgt r) = dot w (N.src r) := hl
      simpa [hl'] using h
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    rw [this, hx0]
  refine ⟨x, hx0, hpos, fun t ht s => ?_⟩
  have h := hasDerivAt_pi.mp (hx t) s
  rwa [clip_eq (fun s => (hpos t ht s).le) (le_of_weight hw (fun s => (hpos t ht s).le) (hcons t))]
    at h

/-- **Uniqueness.** Two trajectories with the same initial state agree for all `t ≥ 0`. -/
theorem Conservative.solution_unique (hN : N.Conservative) {x y : ℝ → S → ℝ}
    (hx : N.IsSolution x) (hy : N.IsSolution y) (h : x 0 = y 0) {t : ℝ} (ht : 0 ≤ t) :
    x t = y t := by
  obtain ⟨w, hw, hl⟩ := hN
  set M := ∑ t, (∑ u, w u * x 0 u) / w t
  have hM : 0 ≤ M := sum_nonneg fun t _ =>
    div_nonneg (sum_nonneg fun u _ => mul_nonneg (hw u).le (hx.pos 0 le_rfl u).le) (hw t).le
  obtain ⟨⟨K, hK⟩, -⟩ := N.clipped_lipschitz_bounded hM
  have key : ∀ z : ℝ → S → ℝ, N.IsSolution z → z 0 = x 0 → ∀ τ, 0 ≤ τ →
      HasDerivAt z (N.rhs (clip M (z τ))) τ := by
    intro z hz h0 τ hτ
    have hp := fun s => (hz.pos τ hτ s).le
    rw [clip_eq hp (le_of_weight hw hp (by rw [conserved hz w hl hτ, h0]))]
    exact hasDerivAt_pi.mpr (hz.deriv τ hτ)
  have h1 := key x hx rfl
  have h2 := key y hy h.symm
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ z => N.rhs (clip M z))
    (s := fun _ => univ) (K := K) (a := 0) (b := t) (fun _ _ => hK.lipschitzOnWith)
    (fun τ hτ => (h1 τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ => (h1 τ hτ.1).hasDerivWithinAt) (fun _ _ => trivial)
    (fun τ hτ => (h2 τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ => (h2 τ hτ.1).hasDerivWithinAt) (fun _ _ => trivial) h ⟨ht, le_rfl⟩

end Network
end PhysChem
