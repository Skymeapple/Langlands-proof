import PhysChem.Ising2D

/-!
# The Ising model at high temperature

* `gks_nonneg`: correlations with `+` boundary spins are non-negative (Griffiths' first inequality).
* `mean_le`: on a finite graph with at most `Δ` edges at each site, the mean spin at distance `k` from the `+`
  boundary is at most `(Δ tanh β)^k`.
* `magnetisation_high`: on the square lattice, `0 ≤ ⟨σ_o⟩ ≤ (4 tanh β)^k` for a site at distance `k` from the
  outside of the box; `magnetisation_tendsto_zero`: for `tanh β < 1/4` the boundary is forgotten.

With `half_le_magnetisation` of `Ising2D.lean` (low temperature) this is the phase transition of the
two-dimensional Ising model: order for large `β`, no order for small `β`. The critical value
`β_c = log(1+√2)/2` is not proved.
-/

namespace PhysChem.Peierls

open Finset Real Relation Filter Topology

section Graph

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] (u v : ι → V)

theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

/-- Sum of `f` over the configurations with the high-temperature weight `Π_{e ∈ F} (1 + t σ σ')`. -/
noncomputable def hsum (t : ℝ) (B : Finset V) (F : Finset ι) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ σ ∈ configs B, f σ * ∏ e ∈ F, (1 + t * (spin (σ (u e)) * spin (σ (v e))))

/-- A product of spins. -/
def mon (n : V → ℕ) (σ : V → Bool) : ℝ := ∏ x, spin (σ x) ^ n x

theorem mon_add (n m : V → ℕ) (σ : V → Bool) : mon (n + m) σ = mon n σ * mon m σ := by
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]

theorem mon_single (x : V) (σ : V → Bool) : mon (Pi.single x 1) σ = spin (σ x) := by
  rw [mon, prod_eq_single x (fun y _ h => by simp [h]) (by simp)]; simp

theorem mon_zero (σ : V → Bool) : mon 0 σ = 1 := by simp [mon]

variable {u v}

theorem hsum_insert {t : ℝ} {B : Finset V} {F : Finset ι} {e : ι} (he : e ∉ F) (f : (V → Bool) → ℝ) :
    hsum u v t B (insert e F) f =
      hsum u v t B F f + t * hsum u v t B F fun σ => f σ * (spin (σ (u e)) * spin (σ (v e))) := by
  simp only [hsum, prod_insert he]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun σ _ => by ring

/-- **Griffiths' first inequality** with `+` boundary spins. -/
theorem gks_nonneg {t : ℝ} (ht : 0 ≤ t) (B : Finset V) (F : Finset ι) :
    ∀ n : V → ℕ, 0 ≤ hsum u v t B F (mon n) := by
  induction F using Finset.induction_on with
  | empty =>
    intro n
    have e : configs B = Fintype.piFinset fun x => if x ∈ B then {true} else (univ : Finset Bool) := by
      ext σ
      simp only [configs, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun x => ?_
      by_cases h : x ∈ B <;> simp [h]
    simp only [hsum, prod_empty, mul_one, mon]
    rw [e, ← prod_univ_sum (fun x => if x ∈ B then {true} else (univ : Finset Bool)) fun x b => spin b ^ n x]
    refine prod_nonneg fun x _ => ?_
    by_cases h : x ∈ B
    · simp [h, spin]
    · simp only [h, if_false, Fintype.sum_bool, spin, if_true, one_pow]
      rcases neg_one_pow_eq_or ℝ (n x) with h1 | h1 <;> simp [h1]
  | insert e F he ih =>
    intro n
    rw [hsum_insert he]
    have h : (fun σ => mon n σ * (spin (σ (u e)) * spin (σ (v e)))) =
        mon (n + (Pi.single (u e) 1 + Pi.single (v e) 1)) := by
      funext σ; rw [mon_add, mon_add, mon_single, mon_single]
    rw [h]
    exact add_nonneg (ih n) (mul_nonneg ht (ih _))

/-- Mean spin at `x` in the graph with edges `F`. -/
noncomputable def mean (u v : ι → V) (t : ℝ) (B : Finset V) (F : Finset ι) (x : V) : ℝ :=
  hsum u v t B F (fun σ => spin (σ x)) / hsum u v t B F fun _ => 1

theorem factor_nonneg {t : ℝ} (h1 : t < 1) (h0 : 0 ≤ t) (a b : Bool) : 0 < 1 + t * (spin a * spin b) := by
  cases a <;> cases b <;> simp [spin] <;> linarith

theorem part_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (B : Finset V) (F : Finset ι) :
    0 < hsum u v t B F fun _ => 1 :=
  sum_pos (fun σ _ => mul_pos one_pos (prod_pos fun e _ => factor_nonneg h1 h0 _ _))
    ⟨fun _ => true, by simp [configs]⟩

theorem hsum_spin_nonneg {t : ℝ} (h0 : 0 ≤ t) (B : Finset V) (F : Finset ι) (x : V) :
    0 ≤ hsum u v t B F fun σ => spin (σ x) := by
  have := gks_nonneg (u := u) (v := v) h0 B F (Pi.single x 1)
  simpa only [show mon (Pi.single x 1) = fun σ => spin (σ x) from funext (mon_single x)] using this

theorem mean_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (B : Finset V) (F : Finset ι) (x : V) :
    0 ≤ mean u v t B F x := div_nonneg (hsum_spin_nonneg h0 B F x) (part_pos h0 h1 B F).le

theorem mean_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (B : Finset V) (F : Finset ι) (x : V) :
    mean u v t B F x ≤ 1 := by
  rw [mean, div_le_one (part_pos h0 h1 B F)]
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ (prod_pos fun e _ => factor_nonneg h1 h0 _ _).le
  exact (le_abs_self _).trans (abs_spin _).le

/-- Adding one edge at `x` raises the mean spin at `x` by at most `t` times the mean spin at the other end. -/
theorem mean_insert_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (B : Finset V) {F : Finset ι} {e : ι} (he : e ∉ F)
    {x y : V} (hxy : (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)) :
    mean u v t B (insert e F) x ≤ mean u v t B F x + t * mean u v t B F y := by
  have hZ := part_pos (u := u) (v := v) h0 h1 B F
  have e1 : hsum u v t B (insert e F) (fun σ => spin (σ x)) =
      hsum u v t B F (fun σ => spin (σ x)) + t * hsum u v t B F fun σ => spin (σ y) := by
    rw [hsum_insert he]
    congr 3
    funext σ
    rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h', ← mul_assoc, spin_sq, one_mul]
    · rw [h, h', mul_comm (spin (σ y)), ← mul_assoc, spin_sq, one_mul]
  have e2 : hsum u v t B F (fun _ => 1) ≤ hsum u v t B (insert e F) fun _ => 1 := by
    rw [hsum_insert he]
    have h2 := gks_nonneg (u := u) (v := v) h0 B F (Pi.single (u e) 1 + Pi.single (v e) 1)
    have h3 : mon (Pi.single (u e) 1 + Pi.single (v e) 1) = fun σ : V → Bool => 1 * (spin (σ (u e)) * spin (σ (v e))) := by
      funext σ; rw [mon_add, mon_single, mon_single, one_mul]
    rw [h3] at h2
    linarith [mul_nonneg h0 h2]
  rw [mean, e1, mean, mean, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_left (add_nonneg (hsum_spin_nonneg h0 B F x)
    (mul_nonneg h0 (hsum_spin_nonneg h0 B F y))) hZ e2

/-- An isolated free spin has mean zero. -/
theorem mean_isolated (t : ℝ) {B : Finset V} {F : Finset ι} {x : V} (hx : x ∉ B)
    (hF : ∀ e ∈ F, u e ≠ x ∧ v e ≠ x) : mean u v t B F x = 0 := by
  have hc : ∀ σ ∈ configs B, flip {x} σ ∈ configs B := fun σ hσ => by
    simp only [configs, mem_filter, mem_univ, true_and] at hσ ⊢
    intro b hb
    have : b ≠ x := fun h => hx (h ▸ hb)
    simp [flip, this, hσ b hb]
  have h : hsum u v t B F (fun σ => spin (σ x)) = -hsum u v t B F fun σ => spin (σ x) := by
    conv_lhs => rw [hsum]
    rw [hsum, ← sum_neg_distrib]
    refine sum_bij' (fun σ _ => flip {x} σ) (fun σ _ => flip {x} σ) hc hc (fun σ _ => flip_flip _ σ)
      (fun σ _ => flip_flip _ σ) fun σ _ => ?_
    have h1 : spin (flip {x} σ x) = -spin (σ x) := by cases h : σ x <;> simp [flip, spin, h]
    have h2 : ∀ e ∈ F, 1 + t * (spin (flip {x} σ (u e)) * spin (flip {x} σ (v e))) =
        1 + t * (spin (σ (u e)) * spin (σ (v e))) := fun e he => by
      simp [flip, (hF e he).1, (hF e he).2]
    rw [h1, prod_congr rfl h2]; ring
  rw [mean, show hsum u v t B F (fun σ => spin (σ x)) = 0 by linarith, zero_div]

/-- **Decay from the boundary.** `h` is a lower bound for the distance to `B`: it vanishes on `B` and changes by at
most one along an edge. -/
theorem mean_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) {B : Finset V} {h : V → ℕ} (hB : ∀ b ∈ B, h b = 0)
    (hh : ∀ e, h (u e) ≤ h (v e) + 1 ∧ h (v e) ≤ h (u e) + 1) {Δ : ℕ}
    (hΔ : ∀ x, (univ.filter fun e => u e = x ∨ v e = x).card ≤ Δ) :
    ∀ (k : ℕ) (F : Finset ι) (x : V), k ≤ h x → mean u v t B F x ≤ (Δ * t) ^ k := by
  intro k
  induction k with
  | zero => intro F x _; rw [pow_zero]; exact mean_le_one h0 h1 B F x
  | succ k ih =>
    intro F x hx
    have hxB : x ∉ B := fun hb => by have := hB x hb; omega
    let F₀ := F.filter fun e => ¬ (u e = x ∨ v e = x)
    let I₀ := F.filter fun e => u e = x ∨ v e = x
    have key : ∀ I : Finset ι, I ⊆ I₀ → mean u v t B (F₀ ∪ I) x ≤ I.card * (t * (Δ * t) ^ k) := by
      intro I
      induction I using Finset.induction_on with
      | empty =>
        intro _
        rw [union_empty, mean_isolated t hxB fun e he => by
          have := (mem_filter.mp he).2; push Not at this; exact this]
        simp
      | insert e I he ihI =>
        intro hI
        have heI := (mem_filter.mp (hI (mem_insert_self e I))).2
        have hne : e ∉ F₀ ∪ I := by
          rw [mem_union, not_or]
          exact ⟨fun h => (mem_filter.mp h).2 heI, he⟩
        obtain ⟨y, hy, hky⟩ : ∃ y, ((u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)) ∧ k ≤ h y := by
          rcases heI with h | h
          · exact ⟨v e, Or.inl ⟨h, rfl⟩, by have := (hh e).1; rw [h] at this; omega⟩
          · exact ⟨u e, Or.inr ⟨rfl, h⟩, by have := (hh e).2; rw [h] at this; omega⟩
        rw [union_insert, card_insert_of_notMem he]
        refine (mean_insert_le h0 h1 B hne hy).trans ?_
        have h2 := ihI fun a ha => hI (mem_insert_of_mem ha)
        have h3 := mul_le_mul_of_nonneg_left (ih (F₀ ∪ I) y hky) h0
        push_cast; linarith
    have h2 := key I₀ subset_rfl
    have h3 : F₀ ∪ I₀ = F := by
      rw [union_comm]; exact filter_union_filter_not_eq _ _
    rw [h3] at h2
    refine h2.trans ?_
    have h4 : (I₀.card : ℝ) ≤ Δ := by
      exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ F))).trans (hΔ x)
    calc _ ≤ (Δ : ℝ) * (t * (Δ * t) ^ k) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The Boltzmann weight is the high-temperature weight with `t = tanh β`, up to a constant. -/
theorem weight_eq (β : ℝ) (σ : V → Bool) : weight u v β σ =
    cosh β ^ Fintype.card ι * ∏ e, (1 + tanh β * (spin (σ (u e)) * spin (σ (v e)))) := by
  have h : ∀ a b : Bool, exp (β * (spin a * spin b)) = cosh β * (1 + tanh β * (spin a * spin b)) := fun a b => by
    have hc := (cosh_pos β).ne'
    have h1 : cosh β * (1 + tanh β) = exp β := by rw [tanh_eq_sinh_div_cosh]; field_simp; exact cosh_add_sinh β
    have h2 : cosh β * (1 - tanh β) = exp (-β) := by rw [tanh_eq_sinh_div_cosh]; field_simp; exact cosh_sub_sinh β
    cases a <;> cases b <;> simp [spin, h1, h2, ← sub_eq_add_neg]
  rw [weight, mul_sum, exp_sum]
  simp only [h, prod_mul_distrib, prod_const, card_univ]

theorem mean_eq (β : ℝ) (B : Finset V) (x : V) : mean u v (tanh β) B univ x =
    (∑ σ ∈ configs B, spin (σ x) * weight u v β σ) / ∑ σ ∈ configs B, weight u v β σ := by
  have hc : cosh β ^ Fintype.card ι ≠ 0 := (pow_pos (cosh_pos β) _).ne'
  simp only [weight_eq, mean, hsum, one_mul]
  simp only [← mul_sum, mul_left_comm (spin _) (cosh β ^ Fintype.card ι)]
  rw [mul_div_mul_left _ _ hc]

end Graph

/-! ## The square lattice -/

/-- Distance of a site from the outer sites of the box. -/
def depth {n : ℕ} (o : Site n) : ℕ := min (min o.1 (n - o.1)) (min o.2 (n - o.2))

theorem depth_boundary {n : ℕ} : ∀ b ∈ boxB n, depth b = 0 := fun b hb => by
  simp only [boxB, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hb
  simp only [depth]; omega

theorem depth_edge {n : ℕ} (e : BoxEdge n) :
    depth (boxU n e) ≤ depth (boxV n e) + 1 ∧ depth (boxV n e) ≤ depth (boxU n e) + 1 := by
  rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [depth, boxU, boxV, Fin.val_castSucc, Fin.val_succ] <;> omega

theorem box_degree {n : ℕ} (x : Site n) :
    (univ.filter fun e => boxU n e = x ∨ boxV n e = x).card ≤ 4 := by
  have h : (univ.filter fun e => boxU n e = x ∨ boxV n e = x).card ≤ (univ : Finset (Bool × Bool)).card := by
    refine card_le_card_of_injOn (fun e => (e.isLeft, decide (boxU n e = x))) (fun _ _ => mem_univ _) ?_
    intro e he f hf hef
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he hf
    rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases f with ⟨c, d⟩ | ⟨c, d⟩ <;> rcases x with ⟨p, q⟩ <;>
      simp only [boxU, boxV, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Sum.isLeft_inl,
        Sum.isLeft_inr, decide_eq_decide, Sum.inl.injEq, Sum.inr.injEq, Bool.true_eq_false, Bool.false_eq_true,
        false_and, true_and, reduceCtorEq] at he hf hef ⊢ <;> omega
  simpa using h

/-- **High temperature.** The influence of the `+` boundary decays at least like `(4 tanh β)^depth`. -/
theorem magnetisation_high {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (o : Site n) :
    0 ≤ magnetisation n β o ∧ magnetisation n β o ≤ (4 * tanh β) ^ depth o := by
  have h0 : 0 ≤ tanh β := by
    rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr hβ) (cosh_pos β).le
  have h1 : tanh β < 1 := tanh_lt_one β
  rw [magnetisation, ← mean_eq]
  refine ⟨mean_nonneg h0 h1 _ _ _, ?_⟩
  have := mean_le (u := boxU n) (v := boxV n) h0 h1 depth_boundary depth_edge box_degree (depth o) univ o le_rfl
  exact_mod_cast this

/-- The centre of the box `{0,…,2n}²`. -/
def centre (n : ℕ) : Site (2 * n) := (⟨n, by omega⟩, ⟨n, by omega⟩)

theorem magnetisation_tendsto_zero {β : ℝ} (hβ : 0 ≤ β) (h : tanh β < 1 / 4) :
    Tendsto (fun n => magnetisation (2 * n) β (centre n)) atTop (𝓝 0) := by
  have h0 : 0 ≤ tanh β := by
    rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr hβ) (cosh_pos β).le
  refine squeeze_zero (fun n => (magnetisation_high hβ _ _).1) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 4 * tanh β) (by positivity) (by linarith))
  have := (magnetisation_high hβ (2 * n) (centre n)).2
  have e : depth (centre n) = n := by simp only [depth, centre]; omega
  rwa [e] at this

/-- **Phase transition of the two-dimensional Ising model**: with `+` boundary spins, the magnetisation at the
centre stays at least `1/2` for `β ≥ log 512 / 2` and tends to zero for `0 ≤ β ≤ 1/4`. -/
theorem ising_phase_transition :
    (∀ β, log 512 / 2 ≤ β → ∀ n, 1 / 2 ≤ magnetisation (2 * n) β (centre n)) ∧
    ∀ β, 0 ≤ β → β < 1 / 4 → Tendsto (fun n => magnetisation (2 * n) β (centre n)) atTop (𝓝 0) := by
  refine ⟨fun β hβ n => half_le_magnetisation hβ _ _, fun β h0 h1 => magnetisation_tendsto_zero h0 ?_⟩
  refine lt_of_le_of_lt ?_ h1
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos β)]
  have h2 : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx => ?_
    have hx' : 0 < x := by simpa using hx
    have hd : HasDerivAt (fun x => x * cosh x - sinh x) (1 * cosh x + x * sinh x - cosh x) x :=
      ((hasDerivAt_id x).fun_mul (hasDerivAt_cosh x)).fun_sub (hasDerivAt_sinh x)
    rw [hd.deriv]
    have := mul_nonneg hx'.le (sinh_nonneg_iff.mpr hx'.le)
    linarith
  have h3 := h2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h0) h0
  simp only [zero_mul, sinh_zero, sub_zero] at h3
  linarith

end PhysChem.Peierls
