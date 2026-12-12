import FormalPhys.SpectralInterval

/-!
# Resolution of the identity

For a self-adjoint operator `T` (`SA T`) the spectral projections of the growing windows
`(-3(m+1), 3(m+1))` (`Q`) converge strongly to the identity:

* the range of the resolvent `(T + i)⁻¹` is dense (`dense_range_R`), because its orthogonal
  complement is killed by the adjoint `(T − i)⁻¹`, which is injective;
* `‖(1 − Q_m)(T + i)⁻¹ψ‖ ≤ ‖ψ‖/(m + 1)` (`resolvent_tail`), from the functional-calculus
  bound `sup_{|x| ≥ m+1} |1/(x + i)| ≤ 1/(m + 1)` and `‖(1 − Q)w‖ ≤ ‖w‖` (`norm_sub_P_le`);
* hence **`1_{(-3(m+1), 3(m+1))}(T) → 1` strongly** (`resolution`), the completeness half of
  the spectral theorem;
* **probability conservation**: `Prob(E ∈ (-3(m+1), 3(m+1))) = ‖Q_mψ‖² → ‖ψ‖²`
  (`total_probability`);
* **the spectrum is nonempty** on a nonzero Hilbert space (`spec_nonempty`).
-/

open Complex ContinuousLinearMap Filter Topology Set

namespace FormalPhys.SpectralResolution

open SAResolvent SpectralCalculus SpectralGap SpectralInterval

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H} (hS : SA T)

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-! ### Density of the range of the resolvent -/

theorem R_neg_injective {χ : H} (h : R hS (-1) χ = 0) : χ = 0 := by
  have hp : pre hS (-1) χ = 0 := Subtype.ext (by rw [← SAResolvent.R_apply]; exact h)
  have h0 := SAResolvent.A_sub (T := T) (-1) 0 0
  rw [sub_self, sub_self] at h0
  rw [← A_pre hS (by norm_num : (-1 : ℝ) ≠ 0) χ, hp, h0]

/-- The range of `(T + i)⁻¹` is dense. -/
theorem dense_range_R : Dense (range (R hS 1)) := by
  have hK : (LinearMap.range (R hS 1))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun χ hχ => ?_
    rw [Submodule.mem_orthogonal] at hχ
    have h := hχ _ (LinearMap.mem_range_self (R hS 1) (R hS (-1) χ))
    rw [R_adjoint hS one_ne_zero, inner_self_eq_zero] at h
    exact R_neg_injective hS h
  rw [← LinearMap.range_coe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  exact hK

/-! ### The windows -/

theorem hwin (m : ℕ) : -(3 * ((m : ℝ) + 1)) < 3 * ((m : ℝ) + 1) := by
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- `Q_m = 1_{(-3(m+1), 3(m+1))}(T)`. -/
def Q (m : ℕ) : H →L[ℂ] H := P hS (hwin m)

/-- `‖(1 − P)w‖ ≤ ‖w‖`. -/
theorem norm_sub_P_le {a b : ℝ} (hab : a < b) (w : H) : ‖w - P hS hab w‖ ≤ ‖w‖ := by
  have hb := (born hS hab w).1
  have e : ‖w - P hS hab w‖ ^ 2 = ‖w‖ ^ 2 - ‖P hS hab w‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, ← P_symm, hb]; ring
  refine le_of_pow_le_pow_left two_ne_zero (norm_nonneg _) ?_
  rw [e]
  nlinarith [sq_nonneg ‖P hS hab w‖]

/-- The first tent of the `m`-th window is `1` on `[-(m+1), m+1]`. -/
theorem t0_one (m : ℕ) {x : ℝ} (hx : |x| ≤ (m : ℝ) + 1) :
    t (-(3 * ((m : ℝ) + 1))) (3 * ((m : ℝ) + 1)) 0 x = 1 := by
  have hδ : δ (-(3 * ((m : ℝ) + 1))) (3 * ((m : ℝ) + 1)) 0 = 2 * ((m : ℝ) + 1) := by
    unfold δ; push_cast; ring
  rw [abs_le] at hx
  exact t_one (hwin m) 0 (by rw [hδ]; linarith [hx.1]) (by rw [hδ]; linarith [hx.2])

/-- The resolvent symbol. -/
def r (x : ℝ) : ℂ := 1 / ((x : ℂ) + I)

/-- **Tail bound**: `‖(1 − Q_m)(T + i)⁻¹ψ‖ ≤ ‖ψ‖/(m + 1)`. -/
theorem resolvent_tail (m : ℕ) (ψ : H) :
    ‖R hS 1 ψ - Q hS m (R hS 1 ψ)‖ ≤ ‖ψ‖ / ((m : ℝ) + 1) := by
  set a := -(3 * ((m : ℝ) + 1))
  set b := 3 * ((m : ℝ) + 1)
  have hab : a < b := hwin m
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ht := (radm_t hab 0).adm
  have hr : Adm r 0 := adm_resolvent
  have hfr : fT hS r 0 = R hS 1 := fT_resolvent hS
  have hB : Adm (fun x => (t a b 0 x : ℂ) * r x) 0 := by
    simpa only [mul_zero] using ht.mul hr
  have hA : Adm (fun x => r x - (t a b 0 x : ℂ) * r x) 0 :=
    ⟨hr.cont.sub hB.cont, by simpa only [sub_zero] using hr.lim.sub hB.lim⟩
  -- `R − Pₙ₀R = s(T)`
  have hPR : Pn hS a b 0 * R hS 1 = fT hS (fun x => (t a b 0 x : ℂ) * r x) 0 := by
    unfold Pn op
    rw [← hfr, ← fT_mul hS ht hr, mul_zero]
  have hsplit : R hS 1 = fT hS (fun x => r x - (t a b 0 x : ℂ) * r x) 0 +
      fT hS (fun x => (t a b 0 x : ℂ) * r x) 0 := by
    rw [← fT_add hS hA hB, add_zero, ← hfr]
    congr 1
    funext x
    ring
  -- the symbol bound
  have hbound : ‖fT hS (fun x => r x - (t a b 0 x : ℂ) * r x) 0‖ ≤ 1 / ((m : ℝ) + 1) := by
    refine norm_fT_le hS hA (by positivity) (fun x => ?_) (by simp; positivity)
    by_cases hx : |x| ≤ (m : ℝ) + 1
    · rw [t0_one m hx]; simp; positivity
    · push_neg at hx
      have e1 : r x - (t a b 0 x : ℂ) * r x = ((1 - t a b 0 x : ℝ) : ℂ) * r x := by
        push_cast; ring
      have hre : |x| ≤ ‖(x : ℂ) + I‖ := by
        rw [Complex.norm_eq_abs]
        simpa using Complex.abs_re_le_abs ((x : ℂ) + I)
      have hpos : 0 < ‖(x : ℂ) + I‖ := by linarith
      rw [e1, norm_mul, norm_real, Real.norm_eq_abs,
        _root_.abs_of_nonneg (by linarith [t_le_one (a := a) (b := b) 0 x]), r, norm_div, norm_one]
      calc (1 - t a b 0 x) * (1 / ‖(x : ℂ) + I‖) ≤ 1 * (1 / ‖(x : ℂ) + I‖) := by
            gcongr; linarith [t_nonneg (a := a) (b := b) 0 x]
        _ ≤ 1 / ((m : ℝ) + 1) := by
            rw [one_mul]; exact one_div_le_one_div_of_le hm (by linarith)
  -- `(1 − Q)Rψ = (1 − Q)(s(T)ψ)`
  have hQP : Q hS m (Pn hS a b 0 (R hS 1 ψ)) = Pn hS a b 0 (R hS 1 ψ) := P_Pn hS hab 0 _
  set w := fT hS (fun x => r x - (t a b 0 x : ℂ) * r x) 0 ψ
  have hw : R hS 1 ψ = w + Pn hS a b 0 (R hS 1 ψ) := by
    rw [← mul_apply, hPR]
    conv_lhs => rw [hsplit]
    rfl
  have e : R hS 1 ψ - Q hS m (R hS 1 ψ) = w - Q hS m w := by
    conv_lhs => rw [hw]
    rw [map_add, hQP]; abel
  rw [e]
  calc ‖w - Q hS m w‖ ≤ ‖w‖ := norm_sub_P_le hS hab w
    _ ≤ ‖fT hS (fun x => r x - (t a b 0 x : ℂ) * r x) 0‖ * ‖ψ‖ := le_opNorm _ _
    _ ≤ 1 / ((m : ℝ) + 1) * ‖ψ‖ := by gcongr
    _ = ‖ψ‖ / ((m : ℝ) + 1) := by ring

/-! ### Completeness -/

/-- **Resolution of the identity**: `1_{(-3(m+1), 3(m+1))}(T) → 1` strongly. -/
theorem resolution (χ : H) : Tendsto (fun m => Q hS m χ) atTop (𝓝 χ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := (dense_range_R hS).exists_dist_lt χ (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (‖ψ‖ / (ε / 2))
  refine ⟨M, fun m hmM => ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast hmM
  have htail : ‖ψ‖ / ((m : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff hm]
    rw [div_lt_iff (half_pos hε)] at hM
    nlinarith
  rw [dist_eq_norm] at hψ ⊢
  have e : Q hS m χ - χ = -(((χ - R hS 1 ψ) - Q hS m (χ - R hS 1 ψ)) +
      (R hS 1 ψ - Q hS m (R hS 1 ψ))) := by
    rw [map_sub]; abel
  rw [e, norm_neg]
  calc ‖((χ - R hS 1 ψ) - Q hS m (χ - R hS 1 ψ)) + (R hS 1 ψ - Q hS m (R hS 1 ψ))‖
      ≤ ‖(χ - R hS 1 ψ) - Q hS m (χ - R hS 1 ψ)‖ + ‖R hS 1 ψ - Q hS m (R hS 1 ψ)‖ :=
        norm_add_le _ _
    _ ≤ ‖χ - R hS 1 ψ‖ + ‖ψ‖ / ((m : ℝ) + 1) :=
        add_le_add (norm_sub_P_le hS (hwin m) _) (resolvent_tail hS m ψ)
    _ < ε / 2 + ε / 2 := add_lt_add hψ htail
    _ = ε := add_halves ε

/-- **Probability conservation**: `Prob(E ∈ (-3(m+1), 3(m+1))) = ‖Q_mψ‖² → ‖ψ‖²`. -/
theorem total_probability (ψ : H) :
    Tendsto (fun m => RCLike.re ⟪Q hS m ψ, ψ⟫) atTop (𝓝 (‖ψ‖ ^ 2)) := by
  have h := ((continuous_norm.pow 2).tendsto ψ).comp (resolution hS ψ)
  refine h.congr fun m => ?_
  simp only [Function.comp_apply]
  exact ((born hS (hwin m) ψ).1).symm

/-- **The spectrum of a self-adjoint operator on a nonzero space is nonempty.** -/
theorem spec_nonempty (h : ∃ χ : H, χ ≠ 0) : (spec hS).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨χ, hχ⟩ := h
  have h0 : ∀ m, Q hS m χ = 0 := fun m => by
    rw [Q, P_eq_zero hS (hwin m) (fun x hx => by rw [hne] at hx; exact absurd hx (not_mem_empty x))]
    rfl
  have := resolution hS χ
  simp only [h0] at this
  exact hχ (tendsto_nhds_unique this tendsto_const_nhds)

end

end FormalPhys.SpectralResolution
