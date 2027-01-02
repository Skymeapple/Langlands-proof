import Mathlib

/-!
# Mass-action reaction networks and the Horn–Jackson theorem

A network has finitely many species `S` and reactions `R`; reaction `r` turns the complex
`src r : S → ℕ` into `tgt r : S → ℕ` with rate constant `k r ≥ 0`.
-/

namespace PhysChem

open Finset Real

structure Network (S R : Type*) where
  src : R → S → ℕ
  tgt : R → S → ℕ
  k : R → ℝ
  k_nonneg : ∀ r, 0 ≤ k r

namespace Network

variable {S R : Type*} [Fintype S] [Fintype R] (N : Network S R)

/-- The monomial `x^y = ∏ x_s^{y_s}`. -/
def mono (x : S → ℝ) (y : S → ℕ) : ℝ := ∏ s, x s ^ y s

/-- Mass-action flux of reaction `r` at concentrations `x`. -/
def flux (x : S → ℝ) (r : R) : ℝ := N.k r * mono x (N.src r)

/-- Right-hand side of the mass-action rate equation `dx_s/dt = Σ_r k_r x^{src r} (tgt - src)`. -/
def rhs (x : S → ℝ) (s : S) : ℝ := ∑ r, N.flux x r * ((N.tgt r s : ℝ) - N.src r s)

open Classical in
/-- At `c`, for every complex, total flux out equals total flux in. -/
def ComplexBalanced (c : S → ℝ) : Prop :=
  ∀ y : S → ℕ, ∑ r with N.src r = y, N.flux c r = ∑ r with N.tgt r = y, N.flux c r

/-- A trajectory for times `t ≥ 0` with positive concentrations. -/
structure IsSolution (x : ℝ → S → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s
  deriv : ∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun τ => x τ s) (N.rhs (x t) s) t

/-- The pseudo-Helmholtz free energy relative to `c`. -/
noncomputable def freeEnergy (c x : S → ℝ) : ℝ :=
  ∑ s, (x s * (log (x s) - log (c s)) - x s + c s)

variable {N}

theorem ComplexBalanced.sum_eq {c : S → ℝ} (h : N.ComplexBalanced c) (g : (S → ℕ) → ℝ) :
    ∑ r, N.flux c r * g (N.tgt r) = ∑ r, N.flux c r * g (N.src r) := by
  classical
  let T : Finset (S → ℕ) := univ.image N.src ∪ univ.image N.tgt
  have h1 := sum_fiberwise_of_maps_to (s := univ) (t := T) (g := N.src)
    (fun r _ => by simp [T]) (fun r => N.flux c r * g (N.src r))
  have h2 := sum_fiberwise_of_maps_to (s := univ) (t := T) (g := N.tgt)
    (fun r _ => by simp [T]) (fun r => N.flux c r * g (N.tgt r))
  rw [← h1, ← h2]
  refine sum_congr rfl fun y _ => ?_
  have e1 : ∑ r with N.src r = y, N.flux c r * g (N.src r) =
      (∑ r with N.src r = y, N.flux c r) * g y := by
    rw [sum_mul]; exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
  have e2 : ∑ r with N.tgt r = y, N.flux c r * g (N.tgt r) =
      (∑ r with N.tgt r = y, N.flux c r) * g y := by
    rw [sum_mul]; exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
  have hy := h y
  rw [e1, e2]
  congr 1
  convert hy.symm

/-- A complex-balanced point is an equilibrium. -/
theorem ComplexBalanced.rhs_eq_zero {c : S → ℝ} (h : N.ComplexBalanced c) : N.rhs c = 0 := by
  funext s
  have := h.sum_eq (fun y => (y s : ℝ))
  simp only [rhs, mul_sub, sum_sub_distrib, Pi.zero_apply]
  linarith

/-- Linear functional of a complex. -/
def dot (μ : S → ℝ) (y : S → ℕ) : ℝ := ∑ s, μ s * y s

theorem mono_eq {c x : S → ℝ} (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) (y : S → ℕ) :
    mono x y = mono c y * exp (dot (fun s => log (x s) - log (c s)) y) := by
  unfold mono dot
  rw [exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  rw [mul_comm (log (x s) - log (c s)), exp_nat_mul, exp_sub, exp_log (hx s), exp_log (hc s),
    ← mul_pow, mul_div_cancel₀ _ (hc s).ne']

theorem sum_mul_rhs (μ x : S → ℝ) :
    ∑ s, μ s * N.rhs x s = ∑ r, N.flux x r * (dot μ (N.tgt r) - dot μ (N.src r)) := by
  simp only [rhs, dot, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

theorem exp_tangent (u v : ℝ) : exp u * (v - u) ≤ exp v - exp u := by
  have h := add_one_le_exp (v - u)
  have : exp v = exp u * exp (v - u) := by rw [← exp_add]; ring_nf
  rw [this]; nlinarith [exp_pos u]

theorem exp_tangent_lt {u v : ℝ} (h : v ≠ u) : exp u * (v - u) < exp v - exp u := by
  have h := add_one_lt_exp (sub_ne_zero.mpr h)
  have : exp v = exp u * exp (v - u) := by rw [← exp_add]; ring_nf
  rw [this]; nlinarith [exp_pos u]

theorem flux_nonneg {c : S → ℝ} (hc : ∀ s, 0 < c s) (r : R) : 0 ≤ N.flux c r :=
  mul_nonneg (N.k_nonneg r) (prod_nonneg fun s _ => (pow_pos (hc s) _).le)

theorem flux_eq {c x : S → ℝ} (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) (r : R) :
    N.flux x r = N.flux c r * exp (dot (fun s => log (x s) - log (c s)) (N.src r)) := by
  unfold flux; rw [mono_eq hc hx]; ring

/-- **Horn–Jackson dissipation inequality.** -/
theorem dissipation_nonpos {c x : S → ℝ} (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s)
    (hx : ∀ s, 0 < x s) : ∑ s, (log (x s) - log (c s)) * N.rhs x s ≤ 0 := by
  rw [sum_mul_rhs (N := N) (fun s => log (x s) - log (c s)) x]
  set μ := fun s => log (x s) - log (c s)
  have key := hb.sum_eq (fun y => exp (dot μ y))
  calc _ ≤ ∑ r, N.flux c r * (exp (dot μ (N.tgt r)) - exp (dot μ (N.src r))) := by
        refine sum_le_sum fun r _ => ?_
        rw [flux_eq hc hx, mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_tangent _ _) (flux_nonneg hc r)
    _ = 0 := by simp only [mul_sub, sum_sub_distrib]; linarith

/-- If there is no dissipation, `log (x/c)` is orthogonal to every reaction vector. -/
theorem dot_eq_of_dissipation_zero {c x : S → ℝ} (hk : ∀ r, 0 < N.k r)
    (hb : N.ComplexBalanced c) (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s)
    (h0 : ∑ s, (log (x s) - log (c s)) * N.rhs x s = 0) (r : R) :
    dot (fun s => log (x s) - log (c s)) (N.tgt r) =
      dot (fun s => log (x s) - log (c s)) (N.src r) := by
  rw [sum_mul_rhs (N := N) (fun s => log (x s) - log (c s)) x] at h0
  set μ := fun s => log (x s) - log (c s)
  have key := hb.sum_eq (fun y => exp (dot μ y))
  by_contra hne
  have hpos : 0 < N.flux c r := mul_pos (hk r) (prod_pos fun s _ => pow_pos (hc s) _)
  have : ∑ r, N.flux x r * (dot μ (N.tgt r) - dot μ (N.src r)) <
      ∑ r, N.flux c r * (exp (dot μ (N.tgt r)) - exp (dot μ (N.src r))) := by
    refine sum_lt_sum (fun r _ => ?_) ⟨r, mem_univ r, ?_⟩
    · rw [flux_eq hc hx, mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_tangent _ _) (flux_nonneg hc r)
    · rw [flux_eq hc hx, mul_assoc]
      exact mul_lt_mul_of_pos_left (exp_tangent_lt hne) hpos
  simp only [mul_sub, sum_sub_distrib] at this h0
  linarith

theorem sub_mul_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (log a - log b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [log_le_log ha h])
  · exact mul_nonneg (by linarith) (by linarith [log_le_log hb h])

/-- **Uniqueness of equilibrium.** If one positive equilibrium `c` is complex balanced, any
positive equilibrium in the same stoichiometric class (`x - c` in the span of the reaction
vectors) equals `c`. -/
theorem equilibrium_unique {c x : S → ℝ} (hk : ∀ r, 0 < N.k r) (hb : N.ComplexBalanced c)
    (hc : ∀ s, 0 < c s) (hx : ∀ s, 0 < x s) (hx0 : N.rhs x = 0) (a : R → ℝ)
    (hS : ∀ s, x s - c s = ∑ r, a r * ((N.tgt r s : ℝ) - N.src r s)) : x = c := by
  have h1 := dot_eq_of_dissipation_zero hk hb hc hx (by simp [hx0])
  have h2 : ∑ s, (x s - c s) * (log (x s) - log (c s)) = 0 := by
    have : ∀ r, ∑ s, a r * ((N.tgt r s : ℝ) - N.src r s) * (log (x s) - log (c s)) = 0 := by
      intro r
      have := h1 r
      simp only [dot] at this
      have e : ∑ s, a r * ((N.tgt r s : ℝ) - N.src r s) * (log (x s) - log (c s)) =
          a r * (∑ s, (log (x s) - log (c s)) * N.tgt r s -
            ∑ s, (log (x s) - log (c s)) * N.src r s) := by
        rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun s _ => by ring
      rw [e, this]; ring
    simp only [hS, sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun r _ => this r
  have h3 := (sum_eq_zero_iff_of_nonneg
    (fun s _ => sub_mul_log_nonneg (hx s) (hc s))).mp h2
  funext s
  rcases mul_eq_zero.mp (h3 s (mem_univ s)) with h | h
  · linarith
  · exact log_injOn_pos (hx s) (hc s) (by linarith)

/-- **Horn–Jackson theorem.** The free energy never increases along a positive trajectory. -/
theorem freeEnergy_antitone {c : S → ℝ} {x : ℝ → S → ℝ} (hb : N.ComplexBalanced c)
    (hc : ∀ s, 0 < c s) (hx : N.IsSolution x) :
    AntitoneOn (fun t => freeEnergy c (x t)) (Set.Ici 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => freeEnergy c (x t))
      (∑ s, (log (x t s) - log (c s)) * N.rhs (x t) s) t := by
    intro t ht
    unfold freeEnergy
    refine HasDerivAt.fun_sum fun s _ => ?_
    have h := hx.deriv t ht s
    have hp := (hx.pos t ht s).ne'
    convert ((h.mul ((h.log hp).sub_const (log (c s)))).sub h).add_const (c s) using 1
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  have ht' : 0 ≤ t := interior_subset ht
  rw [(hd t ht').deriv]
  exact dissipation_nonpos hb hc (hx.pos t ht')

/-- **Conservation laws.** A weight unchanged by every reaction is constant in time. -/
theorem conserved {x : ℝ → S → ℝ} (hx : N.IsSolution x) (w : S → ℝ)
    (hw : ∀ r, dot w (N.tgt r) = dot w (N.src r)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ s, w s * x t s = ∑ s, w s * x 0 s := by
  have hd : ∀ τ, 0 ≤ τ → HasDerivAt (fun τ => ∑ s, w s * x τ s) 0 τ := by
    intro τ hτ
    have h : HasDerivAt (fun τ => ∑ s, w s * x τ s) (∑ s, w s * N.rhs (x τ) s) τ :=
      HasDerivAt.fun_sum fun s _ => (hx.deriv τ hτ s).const_mul (w s)
    rw [sum_mul_rhs] at h
    simpa [hw] using h
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun τ hτ => (hd τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ hτ.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

end Network
end PhysChem
