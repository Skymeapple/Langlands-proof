import FormalPhys.Stone

/-!
# The converse of Stone's theorem for norm-differentiable unitary groups

`Stone.lean` proves that a bounded self-adjoint `H` generates the unitary group
`U(t) = exp(−itH)`. Here is the converse, in the same setting (any complete normed
`*`-algebra over `ℂ`, e.g. `B(ℋ)` for any Hilbert space `ℋ`): let `V : ℝ → 𝔸` be a one-parameter
group of unitaries, `V(s+t) = V(s)V(t)`, differentiable at `0` with `V'(0) = B`.

* `deriv_everywhere`: `V'(t) = V(t)B` for every `t`;
* `commutes`: `B` commutes with every `V(t)`;
* `generator_skew`: `B* = −B`, so `H = iB` is **self-adjoint** (`generator_selfAdjoint`) and
  `B = −iH`;
* `stone_converse`: `V(t) = exp(−itH)` for all `t`.

So in the bounded case every norm-differentiable unitary group comes from a unique bounded
self-adjoint Hamiltonian. (For strongly continuous groups the generator is unbounded; that
case needs the unbounded spectral theorem and remains open here.)
-/

open NormedSpace Complex

set_option linter.unusedSectionVars false

noncomputable section

namespace FormalPhys.StoneConverse

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
  [ContinuousStar 𝔸] [StarModule ℂ 𝔸]

variable (V : ℝ → 𝔸) (B : 𝔸) (hadd : ∀ s t, V (s + t) = V s * V t) (hV0 : V 0 = 1)
  (hunit : ∀ t, V t ∈ unitary 𝔸) (hd : HasDerivAt V B 0)

include hadd hd in
/-- `V'(t) = V(t) B`. -/
theorem deriv_everywhere (t : ℝ) : HasDerivAt V (V t * B) t := by
  have h1 : HasDerivAt (fun s => V t * V s) (V t * B) 0 := hd.const_mul (V t)
  have h2 : HasDerivAt (fun x : ℝ => x - t) 1 t := (hasDerivAt_id t).sub_const t
  have h1' : HasDerivAt (fun s => V t * V s) (V t * B) (t - t) := by rwa [sub_self]
  have h3 := HasDerivAt.scomp (h := fun x : ℝ => x - t) t h1' h2
  rw [one_smul] at h3
  convert h3 using 1
  funext x
  simp only [Function.comp, ← hadd]
  ring_nf

include hadd hd in
/-- `B` commutes with the whole group. -/
theorem commutes (t : ℝ) : V t * B = B * V t := by
  have h1 : HasDerivAt (fun s => V t * V s) (V t * B) 0 := hd.const_mul (V t)
  have h2 : HasDerivAt (fun s => V s * V t) (B * V t) 0 := hd.mul_const (V t)
  have heq : (fun s => V t * V s) = fun s => V s * V t := by
    funext s; rw [← hadd, ← hadd, add_comm]
  rw [heq] at h1
  exact h1.unique h2

include hV0 hunit hd in
/-- The generator is skew-adjoint: `B* = −B`. -/
theorem generator_skew : star B = -B := by
  have h1 : HasDerivAt (fun t => star (V t) * V t) (star B * V 0 + star (V 0) * B) 0 :=
    hd.star.mul hd
  have hconst : (fun t => star (V t) * V t) = fun _ => (1 : 𝔸) := by
    funext t; exact unitary.star_mul_self_of_mem (hunit t)
  rw [hconst, hV0, star_one, mul_one, one_mul] at h1
  have := h1.unique (hasDerivAt_const 0 (1 : 𝔸))
  exact eq_neg_of_add_eq_zero_left this

/-- The Hamiltonian `H = iB`. -/
def H : 𝔸 := I • B

include hV0 hunit hd in
theorem generator_selfAdjoint : IsSelfAdjoint (H B) := by
  rw [IsSelfAdjoint, H, star_smul, generator_skew V B hV0 hunit hd]
  simp [smul_neg, Complex.ext_iff]

theorem B_eq : B = (-I) • H B := by
  simp only [H, smul_smul]; simp

include hadd hV0 hunit hd in
/-- **Stone's converse (bounded case):** `V(t) = exp(−itH)`. -/
theorem stone_converse (t : ℝ) : V t = Stone.U (H B) t := by
  have hH := generator_selfAdjoint V B hV0 hunit hd
  have hB : B = (-I) • H B := B_eq B
  set Hh := H B
  set U := Stone.U Hh
  -- `W(s) = U(s)* V(s)` has zero derivative
  have hW : ∀ s, HasDerivAt (fun s => star (U s) * V s) 0 s := by
    intro s
    have hU := Stone.schrodinger Hh s
    have h := hU.star.mul (deriv_everywhere V B hadd hd s)
    convert h using 1
    have hc : V s * B = B * V s := commutes V B hadd hd s
    have hcV : V s * Hh = Hh * V s := by
      rw [hB, mul_smul_comm, smul_mul_assoc] at hc
      exact smul_right_injective 𝔸 (by simp : (-I : ℂ) ≠ 0) hc
    rw [star_smul, star_mul, hH.star_eq, hB, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc, mul_assoc (star (U s)) (V s) Hh, hcV, ← mul_assoc]
    rw [show star (-I) = I by simp [Complex.ext_iff], ← add_smul]
    simp
  have hconst := is_const_of_deriv_eq_zero (fun s => (hW s).differentiableAt)
    (fun s => (hW s).deriv) t 0
  simp only [hV0, Stone.U_zero, U, star_one, mul_one] at hconst
  have hu := Stone.unitary_evolution Hh hH t
  calc V t = (U t * star (U t)) * V t := by rw [unitary.mul_star_self_of_mem hu, one_mul]
    _ = U t * (star (U t) * V t) := by rw [mul_assoc]
    _ = U t := by rw [hconst, mul_one]

end FormalPhys.StoneConverse
