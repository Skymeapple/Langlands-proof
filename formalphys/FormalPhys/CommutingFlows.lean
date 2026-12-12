import FormalPhys.PoissonBracket

/-!
# Commuting vector fields have commuting flows

Let `X, Y` be Lipschitz vector fields on a real normed space with derivatives `DX, DY`, and let
`Φ`, `Ψ` be their flows.  Assume the regularity of `Φ` in the initial point that
`SmoothDependenceND.lean` provides (Fréchet derivative `DΦ_t` solving the variational equation
`d/dt DΦ_t = DX(Φ_t) DΦ_t`, `DΦ₀ = 1`) with `‖DX‖ ≤ L` (`Flow`).

* `ode_unique`: global uniqueness for `u' = v(t, u)` with `v(t, ·)` uniformly Lipschitz;
* `pushforward`: if `[X, Y] = 0` then `DΦ_t(y) Y(y) = Y(Φ_t y)`: the flow of `X` carries `Y`
  to itself;
* `flows_commute`: **if `[X, Y] = 0` then `Φ_t ∘ Ψ_s = Ψ_s ∘ Φ_t`**;
* `hamiltonian_flows_commute`: in particular the Hamiltonian flows of two `C²` integrals in
  involution commute (with `PoissonBracket.involution_commute`): the `ℝ²`-action of the
  Arnold–Liouville theorem, for every Poisson structure and every pair of integrals.
-/

noncomputable section

open Set Filter Topology FormalPhys.PoissonBracket FormalPhys.DifferentialForms

namespace FormalPhys.CommutingFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global uniqueness of solutions of `u' = v(t, u)`. -/
theorem ode_unique {v : ℝ → E → E} {K : NNReal} (hv : ∀ t, LipschitzWith K (v t))
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (v t (f t)) t) (hg : ∀ t, HasDerivAt g (v t (g t)) t)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have ht : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) := ⟨by linarith [abs_nonneg t], by
    linarith [abs_nonneg t]⟩
  have hmem : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := by
    constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
  exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
    (fun t => (hv t).lipschitzOnWith) ht (fun t _ => ⟨hf t, trivial⟩)
    (fun t _ => ⟨hg t, trivial⟩) h0 hmem

/-- A flow of `X` that is differentiable in the initial point, with the variational equation. -/
structure Flow (X : E → E) (DX : E → E →L[ℝ] E) where
  Φ : ℝ → E → E
  DΦ : ℝ → E → E →L[ℝ] E
  time : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t
  init : ∀ x, Φ 0 x = x
  space : ∀ t x, HasFDerivAt (Φ t) (DΦ t x) x
  var : ∀ x u t, HasDerivAt (fun s => DΦ s x u) (DX (Φ t x) (DΦ t x u)) t
  var_init : ∀ x u, DΦ 0 x u = u

variable {X Y : E → E} {DX DY : E → E →L[ℝ] E}

/-- If `[X, Y] = 0`, the flow of `X` preserves `Y`: `DΦ_t(y) Y(y) = Y(Φ_t y)`. -/
theorem pushforward (S : Flow X DX) {L : NNReal} (hL : ∀ x, ‖DX x‖₊ ≤ L)
    (hY : ∀ x, HasFDerivAt Y (DY x) x) (hbr : ∀ x, DY x (X x) = DX x (Y x)) (y : E) (t : ℝ) :
    S.DΦ t y (Y y) = Y (S.Φ t y) := by
  refine ode_unique (v := fun s u => DX (S.Φ s y) u) (K := L) (g := fun s => Y (S.Φ s y))
    (fun s => (DX (S.Φ s y)).lipschitz.weaken (hL _)) (fun s => S.var y (Y y) s) ?_ ?_ t
  · intro s
    have h := (hY (S.Φ s y)).comp_hasDerivAt s (S.time s y)
    simpa [hbr] using h
  · show S.DΦ 0 y (Y y) = Y (S.Φ 0 y)
    rw [S.var_init, S.init]

/-- **Commuting vector fields have commuting flows.** -/
theorem flows_commute (S : Flow X DX) {L : NNReal} (hL : ∀ x, ‖DX x‖₊ ≤ L)
    (hY : ∀ x, HasFDerivAt Y (DY x) x) {KY : NNReal} (hYl : LipschitzWith KY Y)
    (hbr : ∀ x, DY x (X x) = DX x (Y x)) {Ψ : ℝ → E → E}
    (hΨ : ∀ s x, HasDerivAt (fun r => Ψ r x) (Y (Ψ s x)) s) (hΨ0 : ∀ x, Ψ 0 x = x)
    (t s : ℝ) (x : E) : S.Φ t (Ψ s x) = Ψ s (S.Φ t x) := by
  refine ode_unique (v := fun _ u => Y u) (K := KY) (fun _ => hYl)
    (f := fun r => S.Φ t (Ψ r x)) (g := fun r => Ψ r (S.Φ t x)) ?_ (fun r => hΨ r _) ?_ s
  · intro r
    have h := (S.space t (Ψ r x)).comp_hasDerivAt r (hΨ r x)
    rw [pushforward S hL hY hbr] at h
    exact h
  · simp [hΨ0]

/-- **Hamiltonian flows of integrals in involution commute.** -/
theorem hamiltonian_flows_commute {P : (E →L[ℝ] ℝ) →L[ℝ] E} (hP : Poisson P) {F G : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hinv : ∀ x, pb P F G x = 0)
    (S : Flow (PoissonBracket.X P F) (fun x => P.comp (H F x))) {L : NNReal}
    (hL : ∀ x, ‖P.comp (H F x)‖₊ ≤ L) {KG : NNReal} (hGl : LipschitzWith KG (PoissonBracket.X P G))
    {Ψ : ℝ → E → E} (hΨ : ∀ s x, HasDerivAt (fun r => Ψ r x) (PoissonBracket.X P G (Ψ s x)) s)
    (hΨ0 : ∀ x, Ψ 0 x = x) (t s : ℝ) (x : E) :
    S.Φ t (Ψ s x) = Ψ s (S.Φ t x) := by
  have hbr : ∀ x, (P.comp (H G x)) (PoissonBracket.X P F x) = (P.comp (H F x)) (PoissonBracket.X P G x) := by
    intro x
    have h := involution_commute hP hF hG hinv x
    unfold lie at h
    rw [(hasFDerivAt_X hG x).fderiv, (hasFDerivAt_X hF x).fderiv, sub_eq_zero] at h
    exact h
  exact flows_commute S hL (fun x => hasFDerivAt_X hG x) hGl hbr hΨ hΨ0 t s x

end FormalPhys.CommutingFlows
