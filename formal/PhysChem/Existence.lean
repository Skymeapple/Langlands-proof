import PhysChem.Stiemke

/-!
# The deficiency zero theorem, with existence

1. `exists_positive_balance`: a weakly reversible graph with positive rates has a positive vector on
   the complexes whose flux balances every complex (Stiemke's lemma and a maximum principle).
2. `DeficiencyZero.exists_complexBalanced`: deficiency zero turns it into concentrations.
3. `birch`: every positive stoichiometric class contains a point `x` with `log (x/c)` orthogonal to
   all reaction vectors (minimise `Σ c_s e^{μ_s} - p_s μ_s`).
-/

namespace PhysChem

open Finset Real

/-- A vector killed by everything that kills all `v r` is a combination of the `v r`. -/
theorem mem_span_of_annihilator {S R : Type*} [Fintype S] [Fintype R] (v : R → S → ℝ) (x : S → ℝ)
    (h : ∀ w : S → ℝ, (∀ r, ∑ s, w s * v r s = 0) → ∑ s, w s * x s = 0) :
    ∃ a : R → ℝ, ∀ s, x s = ∑ r, a r * v r s := by
  classical
  by_cases hx : x ∈ Submodule.span ℝ (Set.range v)
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    exact ⟨a, fun s => by rw [← ha]; simp⟩
  · exfalso
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hx
    have hfs : ∀ y : S → ℝ, f y = ∑ s, f (Pi.single s 1) * y s := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [show (Pi.single s (y s) : S → ℝ) = y s • Pi.single s 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    refine hf ?_
    rw [hfs]
    refine h _ fun r => ?_
    rw [← hfs]
    exact hker (Submodule.subset_span ⟨r, rfl⟩)

/-- On a finite graph where every edge can be undone by a path, positive rates admit a positive
vector whose flux balances every vertex. -/
theorem exists_positive_balance {C R : Type*} [Fintype C] [DecidableEq C] [Fintype R]
    (σ τ : R → C) (k : R → ℝ) (hk : ∀ r, 0 < k r)
    (hw : ∀ r, Relation.ReflTransGen (fun a b => ∃ r, σ r = a ∧ τ r = b) (τ r) (σ r)) :
    ∃ ψ : C → ℝ, (∀ y, 0 < ψ y) ∧
      ∀ y, ∑ r with σ r = y, k r * ψ (σ r) = ∑ r with τ r = y, k r * ψ (σ r) := by
  set E : C → C → Prop := fun a b => ∃ r, σ r = a ∧ τ r = b
  have hsymm : ∀ a b, Relation.ReflTransGen E a b → Relation.ReflTransGen E b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨r, rfl, rfl⟩ := h
      exact (hw r).trans ih
  -- `v y` is the change of complexes caused by a unit of `ψ` at `y`
  let v : C → C → ℝ := fun y z => ∑ r with σ r = y, k r * ((if τ r = z then 1 else 0)
    - (if σ r = z then 1 else 0))
  have hv : ∀ (g : C → ℝ) y, ∑ z, g z * v y z = ∑ r with σ r = y, k r * (g (τ r) - g (σ r)) := by
    intro g y
    simp only [v, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have : ∀ z, g z * (k r * ((if τ r = z then (1 : ℝ) else 0) - (if σ r = z then 1 else 0))) =
        (if τ r = z then k r * g z else 0) - (if σ r = z then k r * g z else 0) := fun z => by
      split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    ring
  obtain ⟨ψ, hψ, hbal⟩ := stiemke v fun g hg y₀ => by
    simp only [hv] at hg ⊢
    classical
    -- a maximum of `g` over everything reachable from `y₀`
    obtain ⟨z, hz, hmax⟩ := exists_max_image (univ.filter fun z => Relation.ReflTransGen E y₀ z) g
      ⟨y₀, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩
    have hz' := (mem_filter.mp hz).2
    have hle : ∀ y, Relation.ReflTransGen E y₀ y → g y ≤ g z := fun y hy =>
      hmax y (mem_filter.mpr ⟨mem_univ _, hy⟩)
    have hall : ∀ y, Relation.ReflTransGen E z y → g y = g z := by
      intro y hy
      induction hy with
      | refl => rfl
      | tail hb h ih =>
        obtain ⟨r, rfl, rfl⟩ := h
        have hreach := hz'.trans hb
        have hterm : ∀ r' ∈ univ.filter (fun r' => σ r' = σ r),
            k r' * (g (τ r') - g (σ r')) ≤ 0 := fun r' hr' => by
          have e := (mem_filter.mp hr').2
          refine mul_nonpos_of_nonneg_of_nonpos (hk r').le ?_
          have := hle (τ r') (hreach.tail ⟨r', e, rfl⟩)
          rw [e, ih]; linarith
        have h0 := (sum_eq_zero_iff_of_nonpos hterm).mp
          (le_antisymm (sum_nonpos hterm) (hg (σ r))) r (mem_filter.mpr ⟨mem_univ _, rfl⟩)
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (hk r).ne'
        · linarith
    have hy₀ : g y₀ = g z := hall y₀ (hsymm _ _ hz')
    refine sum_eq_zero fun r hr => ?_
    have e := (mem_filter.mp hr).2
    rw [e, hy₀, hall (τ r) ((hsymm _ _ hz').tail ⟨r, e, rfl⟩), sub_self, mul_zero]
  refine ⟨ψ, hψ, fun z => ?_⟩
  have h := hbal z
  have e : ∑ y, ψ y * v y z = ∑ r, (k r * ψ (σ r)) * ((if τ r = z then 1 else 0)
      - (if σ r = z then 1 else 0)) := by
    simp only [v, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    split_ifs <;> ring
  rw [e] at h
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter] at h
  linarith

namespace Network

variable {S R : Type*} [Fintype S] [Fintype R] {N : Network S R}

/-- If `log (x/c)` takes equal values on both ends of every reaction, complex balance passes from
`c` to `x`. -/
theorem ComplexBalanced.transfer {c x : S → ℝ} (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s)
    (hx : ∀ s, 0 < x s) (h : N.IsLaw fun s => log (x s) - log (c s)) : N.ComplexBalanced x := by
  classical
  intro y
  set μ := fun s => log (x s) - log (c s)
  have e1 : ∑ r with N.src r = y, N.flux x r = (∑ r with N.src r = y, N.flux c r) * exp (dot μ y) := by
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by rw [flux_eq hc hx, (mem_filter.mp hr).2]
  have e2 : ∑ r with N.tgt r = y, N.flux x r = (∑ r with N.tgt r = y, N.flux c r) * exp (dot μ y) := by
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by rw [flux_eq hc hx, ← h r, (mem_filter.mp hr).2]
  have := hb y
  convert (e1.trans (congrArg (· * exp (dot μ y)) (by convert this))).trans e2.symm

/-- Weak reversibility gives a positive function on complexes with balanced flux. -/
theorem WeaklyReversible.exists_balance (hw : N.WeaklyReversible) (hk : ∀ r, 0 < N.k r) :
    ∃ ψ : (S → ℕ) → ℝ, (∀ y, 0 < ψ y) ∧
      N.BalancesComplexes fun r => N.k r * ψ (N.src r) := by
  classical
  let T : Finset (S → ℕ) := univ.image N.src ∪ univ.image N.tgt
  have hs : ∀ r, N.src r ∈ T := fun r => by simp [T]
  have ht : ∀ r, N.tgt r ∈ T := fun r => by simp [T]
  let σ : R → T := fun r => ⟨N.src r, hs r⟩
  let τ : R → T := fun r => ⟨N.tgt r, ht r⟩
  have lift : ∀ a z, Relation.ReflTransGen N.Step a z → ∀ ha : a ∈ T, ∃ hz : z ∈ T,
      Relation.ReflTransGen (fun a b : T => ∃ r, σ r = a ∧ τ r = b) ⟨a, ha⟩ ⟨z, hz⟩ := by
    intro a z h ha
    induction h with
    | refl => exact ⟨ha, .refl⟩
    | tail _ h ih =>
      obtain ⟨r, rfl, rfl⟩ := h
      obtain ⟨_, h'⟩ := ih
      exact ⟨ht r, h'.tail ⟨r, rfl, rfl⟩⟩
  obtain ⟨ψ, hψ, hb⟩ := exists_positive_balance σ τ N.k hk fun r =>
    (lift _ _ (hw r) (ht r)).2
  let Ψ : (S → ℕ) → ℝ := fun y => if h : y ∈ T then ψ ⟨y, h⟩ else 1
  have hΨ : ∀ r, Ψ (N.src r) = ψ (σ r) := fun r => dif_pos (hs r)
  refine ⟨Ψ, fun y => ?_, fun y => ?_⟩
  · by_cases h : y ∈ T
    · simp only [Ψ, dif_pos h]; exact hψ _
    · simp only [Ψ, dif_neg h]; exact one_pos
  · simp only [hΨ]
    by_cases h : y ∈ T
    · have := hb ⟨y, h⟩
      simp only [σ, τ, Subtype.mk.injEq] at this
      convert this
    · rw [filter_false_of_mem fun r _ e => h (by rw [← e]; exact hs r),
        filter_false_of_mem fun r _ e => h (by rw [← e]; exact ht r)]

/-- **Existence of a complex-balanced point.** -/
theorem DeficiencyZero.exists_complexBalanced (hδ : N.DeficiencyZero) (hw : N.WeaklyReversible)
    (hk : ∀ r, 0 < N.k r) : ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.ComplexBalanced c := by
  classical
  obtain ⟨ψ, hψ, hb⟩ := hw.exists_balance hk
  -- solve `μ · (tgt r - src r) = log ψ (tgt r) - log ψ (src r)` for all `r`
  obtain ⟨μ, hμ⟩ := mem_span_of_annihilator (fun (s : S) (r : R) => (N.tgt r s : ℝ) - N.src r s)
    (fun r => log (ψ (N.tgt r)) - log (ψ (N.src r))) (by
      intro a ha
      have hbal := hδ a ha
      let M : Network S R := ⟨N.src, N.tgt, fun _ => 1, fun _ => zero_le_one⟩
      let T : Finset (S → ℕ) := univ.image N.src ∪ univ.image N.tgt
      let g : (S → ℕ) → ℝ := fun y => log (ψ y)
      have h1 := sum_fiberwise_of_maps_to (s := univ) (t := T) (g := N.src)
        (fun r _ => by simp [T]) (fun r => a r * g (N.src r))
      have h2 := sum_fiberwise_of_maps_to (s := univ) (t := T) (g := N.tgt)
        (fun r _ => by simp [T]) (fun r => a r * g (N.tgt r))
      have : ∑ r, a r * g (N.tgt r) = ∑ r, a r * g (N.src r) := by
        rw [← h1, ← h2]
        refine sum_congr rfl fun y _ => ?_
        have e1 : ∑ r with N.src r = y, a r * g (N.src r) = (∑ r with N.src r = y, a r) * g y := by
          rw [sum_mul]; exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
        have e2 : ∑ r with N.tgt r = y, a r * g (N.tgt r) = (∑ r with N.tgt r = y, a r) * g y := by
          rw [sum_mul]; exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
        rw [e1, e2]
        congr 1
        have := hbal y
        convert this.symm
      simp only [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr this)
  have hμ' : ∀ r, log (ψ (N.tgt r)) - dot μ (N.tgt r) = log (ψ (N.src r)) - dot μ (N.src r) := by
    intro r
    have := hμ r
    simp only [mul_sub, sum_sub_distrib] at this
    simp only [dot]
    linarith
  refine ⟨fun s => exp (μ s), fun s => exp_pos _, fun y => ?_⟩
  have hm : ∀ y : S → ℕ, mono (fun s => exp (μ s)) y =
      ψ y * exp (-(log (ψ y) - dot μ y)) := fun y => by
    have h1 : mono (fun s => exp (μ s)) y = exp (dot μ y) := by
      unfold mono dot
      rw [exp_sum]
      exact prod_congr rfl fun s _ => by rw [mul_comm, exp_natCast_mul]
    rw [h1, neg_sub, exp_sub, exp_log (hψ y), mul_div_cancel₀ _ (hψ y).ne']
  have e1 : ∑ r with N.src r = y, N.flux (fun s => exp (μ s)) r =
      (∑ r with N.src r = y, N.k r * ψ (N.src r)) * exp (-(log (ψ y) - dot μ y)) := by
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by
      rw [flux, hm, (mem_filter.mp hr).2]; ring
  have e2 : ∑ r with N.tgt r = y, N.flux (fun s => exp (μ s)) r =
      (∑ r with N.tgt r = y, N.k r * ψ (N.src r)) * exp (-(log (ψ y) - dot μ y)) := by
    rw [sum_mul]
    exact sum_congr rfl fun r hr => by
      rw [flux, hm, ← hμ' r, (mem_filter.mp hr).2]; ring
  have := hb y
  convert (e1.trans (congrArg (· * exp (-(log (ψ y) - dot μ y))) (by convert this))).trans e2.symm

end Network

theorem coercive_term {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ B, ∀ u : ℝ, p * |u| - B ≤ c * exp u - p * u := by
  set a := log (2 * p / c)
  have ha : c * exp a = 2 * p := by rw [exp_log (by positivity)]; field_simp
  refine ⟨|2 * p * (a - 1)|, fun u => ?_⟩
  rcases le_total u 0 with h | h
  · rw [abs_of_nonpos h]
    have := mul_pos hc (exp_pos u)
    linarith [abs_nonneg (2 * p * (a - 1))]
  · rw [abs_of_nonneg h]
    have h1 := Network.exp_tangent a u
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (exp a * (u - a)) = 2 * p * (u - a) := by rw [← mul_assoc, ha]
    rw [h3, mul_sub c (exp u), ha] at h2
    linarith [le_abs_self (2 * p * (a - 1))]

/-- **Birch's theorem.** For `c, p > 0` and any vectors `v r`, some positive `x` has `x - p` in the
span of the `v r` and `log x - log c` orthogonal to all of them. -/
theorem birch {S R : Type*} [Fintype S] [Fintype R] (v : R → S → ℝ) {c p : S → ℝ}
    (hc : ∀ s, 0 < c s) (hp : ∀ s, 0 < p s) :
    ∃ x : S → ℝ, (∀ s, 0 < x s) ∧ (∃ a : R → ℝ, ∀ s, x s - p s = ∑ r, a r * v r s) ∧
      ∀ r, ∑ s, (log (x s) - log (c s)) * v r s = 0 := by
  let K : Set (S → ℝ) := {μ | ∀ r, ∑ s, μ s * v r s = 0}
  let φ : (S → ℝ) → ℝ := fun μ => ∑ s, (c s * exp (μ s) - p s * μ s)
  have hφ : Continuous φ := by fun_prop
  have hK : IsClosed K := by
    have : K = ⋂ r, {μ : S → ℝ | ∑ s, μ s * v r s = 0} := by ext; simp [K]
    rw [this]
    exact isClosed_iInter fun r => isClosed_eq (by fun_prop) continuous_const
  have h0K : (0 : S → ℝ) ∈ K := fun r => by simp
  choose B hB using fun s => coercive_term (hc s) (hp s)
  set D := φ 0 + ∑ s, B s
  have hbound : ∀ μ, φ μ ≤ φ 0 → ∀ s, p s * |μ s| ≤ D := fun μ hμ s => by
    have h1 : ∑ s, (p s * |μ s| - B s) ≤ φ μ := sum_le_sum fun s _ => hB s (μ s)
    rw [sum_sub_distrib] at h1
    have h2 := single_le_sum (f := fun s => p s * |μ s|)
      (fun s _ => mul_nonneg (hp s).le (abs_nonneg _)) (mem_univ s)
    linarith
  set M := ∑ s, |D| / p s
  have hM : 0 ≤ M := sum_nonneg fun s _ => div_nonneg (abs_nonneg _) (hp s).le
  have hball : ∀ μ, φ μ ≤ φ 0 → μ ∈ Metric.closedBall (0 : S → ℝ) M := fun μ hμ => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
    intro s
    have h1 : |μ s| ≤ |D| / p s := by
      rw [le_div_iff₀ (hp s), mul_comm]
      exact (hbound μ hμ s).trans (le_abs_self D)
    exact h1.trans (single_le_sum (f := fun s => |D| / p s)
      (fun s _ => div_nonneg (abs_nonneg _) (hp s).le) (mem_univ s))
  obtain ⟨μ, ⟨-, hμK⟩, hmin⟩ := ((isCompact_closedBall (0 : S → ℝ) M).inter_right hK).exists_isMinOn
    ⟨0, hball 0 le_rfl, h0K⟩ hφ.continuousOn
  have hglob : ∀ ν ∈ K, φ μ ≤ φ ν := fun ν hν => by
    by_cases h : φ ν ≤ φ 0
    · exact hmin ⟨hball ν h, hν⟩
    · exact (hmin ⟨hball 0 le_rfl, h0K⟩).trans (not_le.mp h).le
  have hcrit : ∀ ν ∈ K, ∑ s, ν s * (c s * exp (μ s) - p s) = 0 := fun ν hν => by
    have hd : HasDerivAt (fun t : ℝ => φ (fun s => μ s + t * ν s))
        (∑ s, (c s * (exp (μ s + 0 * ν s) * ν s) - p s * ν s)) 0 := by
      refine HasDerivAt.fun_sum fun s _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => μ s + t * ν s) (ν s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ν s)).const_add (μ s)
      exact (h1.exp.const_mul (c s)).sub (h1.const_mul (p s))
    have hloc : IsLocalMin (fun t : ℝ => φ (fun s => μ s + t * ν s)) 0 :=
      Filter.Eventually.of_forall fun t => by
        simp only [zero_mul, add_zero]
        refine hglob _ fun r => ?_
        simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hν r, hμK r, mul_zero, add_zero]
    have := hloc.hasDerivAt_eq_zero hd
    rw [← this]
    exact sum_congr rfl fun s _ => by rw [zero_mul, add_zero]; ring
  refine ⟨fun s => c s * exp (μ s), fun s => mul_pos (hc s) (exp_pos _),
    mem_span_of_annihilator v _ hcrit, fun r => ?_⟩
  rw [← hμK r]
  exact sum_congr rfl fun s _ => by
    rw [log_mul (hc s).ne' (exp_pos _).ne', log_exp, add_sub_cancel_left]

namespace Network

variable {S R : Type*} [Fintype S] [Fintype R] {N : Network S R}

/-- **Deficiency zero theorem.** For a weakly reversible network of deficiency zero with any
positive rate constants, every positive state `p` has exactly one positive equilibrium in its
stoichiometric class. -/
theorem DeficiencyZero.existsUnique_equilibrium (hδ : N.DeficiencyZero) (hw : N.WeaklyReversible)
    (hk : ∀ r, 0 < N.k r) {p : S → ℝ} (hp : ∀ s, 0 < p s) :
    ∃! x : S → ℝ, (∀ s, 0 < x s) ∧ N.rhs x = 0 ∧
      ∃ a : R → ℝ, ∀ s, x s - p s = ∑ r, a r * ((N.tgt r s : ℝ) - N.src r s) := by
  obtain ⟨c, hc, hb⟩ := hδ.exists_complexBalanced hw hk
  obtain ⟨x, hx, ⟨a, ha⟩, horth⟩ := birch (fun r s => (N.tgt r s : ℝ) - N.src r s) hc hp
  have hxb : N.ComplexBalanced x := hb.transfer hc hx fun r => by
    have := horth r
    simp only [mul_sub, sum_sub_distrib] at this
    exact sub_eq_zero.mp this
  refine ⟨x, ⟨hx, hxb.rhs_eq_zero, a, ha⟩, ?_⟩
  rintro y ⟨hy, hy0, a', ha'⟩
  refine equilibrium_unique hk hxb hx hy hy0 (fun r => a' r - a r) fun s => ?_
  simp only [sub_mul, sum_sub_distrib]
  rw [← ha, ← ha']
  ring

/-- For deficiency zero, a positive equilibrium exists exactly when the network is weakly
reversible. -/
theorem DeficiencyZero.exists_equilibrium_iff (hδ : N.DeficiencyZero) (hk : ∀ r, 0 < N.k r) :
    (∃ x : S → ℝ, (∀ s, 0 < x s) ∧ N.rhs x = 0) ↔ N.WeaklyReversible := by
  constructor
  · rintro ⟨x, hx, h0⟩
    by_contra hw
    exact hδ.no_equilibrium hk hw x hx h0
  · intro hw
    obtain ⟨c, hc, hb⟩ := hδ.exists_complexBalanced hw hk
    exact ⟨c, hc, hb.rhs_eq_zero⟩

end Network
end PhysChem
