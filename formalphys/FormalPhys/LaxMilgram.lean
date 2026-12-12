import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Weak solutions by Lax–Milgram, with Galerkin and Céa estimates

The abstract form of every linear elliptic boundary-value problem: on a real Hilbert
space `V` (in applications a Sobolev space such as `H¹₀`), a bounded bilinear form `B`
that is coercive, `C ‖u‖² ≤ B u u`, and a load `f` (represented by Riesz as a vector).
A *weak solution* is a `u` with `B u v = ⟪f, v⟫` for every test vector `v`.

* `exists_unique_weak`: the weak problem has exactly one solution (Lax–Milgram).
* `stability`: the a-priori estimate `C ‖u‖ ≤ ‖f‖`.
* `galerkin_orthogonality`: a Galerkin solution on a subspace `S` has error
  `B`-orthogonal to `S`.
* `cea`: Céa's lemma, `C ‖u - u_S‖ ≤ ‖B‖ ‖u - w‖` for every `w ∈ S`: the Galerkin
  approximation is quasi-optimal.
* `energy_identity`, `energy_minimum`: for symmetric `B` the weak solution minimizes the
  energy `J v = ½ B v v - ⟪f, v⟫`, with `J v - J u = ½ B (v-u) (v-u)` (Dirichlet's
  principle).
-/

noncomputable section

open RealInnerProductSpace

namespace FormalPhys.LaxMilgram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The Lax–Milgram theorem: a coercive bounded bilinear form has, for every load `f`,
exactly one weak solution. -/
theorem exists_unique_weak [CompleteSpace V] (hB : IsCoercive B) (f : V) :
    ∃! u : V, ∀ v, B u v = ⟪f, v⟫ := by
  refine ⟨hB.continuousLinearEquivOfBilin.symm f, ?_, ?_⟩
  · intro v
    rw [← hB.continuousLinearEquivOfBilin_apply]
    simp
  · intro u hu
    have h : ∀ w, ⟪f, w⟫ = B u w := fun w => (hu w).symm
    have := hB.unique_continuousLinearEquivOfBilin h
    rw [this]; simp

/-- The a-priori (stability) estimate for a weak solution: `C ‖u‖ ≤ ‖f‖`. -/
theorem stability {C : ℝ} (hcoer : ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u)
    {f u : V} (hu : ∀ v, B u v = ⟪f, v⟫) : C * ‖u‖ ≤ ‖f‖ := by
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]; simp [norm_nonneg]
  · have h1 : C * ‖u‖ * ‖u‖ ≤ ‖f‖ * ‖u‖ :=
      (hcoer u).trans ((hu u).symm ▸ real_inner_le_norm f u)
    exact le_of_mul_le_mul_right h1 hpos

/-- Galerkin orthogonality: if `u` solves the weak problem and `uS ∈ S` solves it against
test vectors in `S`, the error is `B`-orthogonal to `S`. -/
theorem galerkin_orthogonality (S : Submodule ℝ V) {f u uS : V}
    (hu : ∀ v, B u v = ⟪f, v⟫) (huS : ∀ v ∈ S, B uS v = ⟪f, v⟫) :
    ∀ v ∈ S, B (u - uS) v = 0 := by
  intro v hv
  rw [map_sub, ContinuousLinearMap.sub_apply, hu v, huS v hv, sub_self]

/-- Céa's lemma: the Galerkin approximation is quasi-optimal,
`C ‖u - uS‖ ≤ ‖B‖ ‖u - w‖` for every `w ∈ S`. -/
theorem cea (S : Submodule ℝ V) {C : ℝ}
    (hcoer : ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u) {f u uS : V}
    (hu : ∀ v, B u v = ⟪f, v⟫) (huS_mem : uS ∈ S) (huS : ∀ v ∈ S, B uS v = ⟪f, v⟫)
    {w : V} (hw : w ∈ S) : C * ‖u - uS‖ ≤ ‖B‖ * ‖u - w‖ := by
  set e := u - uS with he
  have horth := galerkin_orthogonality S hu huS (w - uS) (S.sub_mem hw huS_mem)
  have hsplit : B e e = B e (u - w) := by
    have : e = (u - w) + (w - uS) := by rw [he]; abel
    calc B e e = B e ((u - w) + (w - uS)) := by rw [← this]
      _ = B e (u - w) + B e (w - uS) := by rw [map_add]
      _ = B e (u - w) := by rw [horth, add_zero]
  have hbound : B e (u - w) ≤ ‖B‖ * ‖e‖ * ‖u - w‖ := by
    calc B e (u - w) ≤ |B e (u - w)| := le_abs_self _
      _ = ‖B e (u - w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B e‖ * ‖u - w‖ := (B e).le_opNorm _
      _ ≤ ‖B‖ * ‖e‖ * ‖u - w‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm e) (norm_nonneg _)
  rcases (norm_nonneg e).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · have h1 : C * ‖e‖ * ‖e‖ ≤ ‖B‖ * ‖u - w‖ * ‖e‖ := by
      have := (hcoer e).trans (hsplit ▸ hbound)
      linarith
    exact le_of_mul_le_mul_right h1 hpos

/-- The energy functional of the variational problem. -/
def J (B : V →L[ℝ] V →L[ℝ] ℝ) (f v : V) : ℝ := B v v / 2 - ⟪f, v⟫

/-- For symmetric `B`, the energy excess over the weak solution is half the
`B`-energy of the difference. -/
theorem energy_identity (hsymm : ∀ x y, B x y = B y x) {f u : V}
    (hu : ∀ v, B u v = ⟪f, v⟫) (v : V) :
    J B f v - J B f u = B (v - u) (v - u) / 2 := by
  have e1 : B (v - u) (v - u) = B v v - B v u - B u v + B u u := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]; ring
  have e2 : ⟪f, v⟫ - ⟪f, u⟫ = B u v - B u u := by rw [hu v, hu u]
  unfold J
  rw [e1, hsymm v u]
  linarith

/-- Dirichlet's principle: for symmetric coercive `B`, the weak solution is the unique
minimizer of the energy. -/
theorem energy_minimum (hsymm : ∀ x y, B x y = B y x) {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ u, C * ‖u‖ * ‖u‖ ≤ B u u) {f u : V}
    (hu : ∀ v, B u v = ⟪f, v⟫) (v : V) :
    J B f u ≤ J B f v ∧ (J B f v = J B f u → v = u) := by
  have hid := energy_identity hsymm hu v
  have hpos : C * ‖v - u‖ * ‖v - u‖ ≤ B (v - u) (v - u) := hcoer _
  have hnn : 0 ≤ C * ‖v - u‖ * ‖v - u‖ := by positivity
  refine ⟨by linarith, fun heq => ?_⟩
  have h0 : C * ‖v - u‖ * ‖v - u‖ = 0 := by linarith
  have : ‖v - u‖ = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hC.ne'
      · exact h'
    · exact h
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end FormalPhys.LaxMilgram
