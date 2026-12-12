import Mathlib

/-!
# The geodesic equation from the free-particle Lagrangian, for any metric

In **any** dimension `n` and for **any** metric, the Euler–Lagrange equations of
`L = ½ g_ij(q) vⁱ vʲ` read, at each instant,

  `Σⱼ (Σₖ ∂ₖg_ij vᵏ vʲ + g_ij aʲ) = ½ Σⱼₖ ∂ᵢg_jk vʲ vᵏ`   (for every `i`).

Given the inverse metric, these are equivalent to the **geodesic equation**

  `aᵃ = −Σ_bc Γᵃ_bc vᵇ vᶜ`,  with `Γᵃ_bc = ½ gᵃᵈ(∂_b g_dc + ∂_c g_db − ∂_d g_bc)`.

So free fall in general relativity — the motion of every test body — is exactly the
geodesic motion of the Christoffel symbols computed in `Einstein.lean`.
-/

open BigOperators Finset

noncomputable section

namespace FormalPhys.GeodesicEq

variable {n : ℕ} (g gi : Fin n → Fin n → ℝ) (dg : Fin n → Fin n → Fin n → ℝ)
  (v acc : Fin n → ℝ)

def Γ (a b c : Fin n) : ℝ := 1 / 2 * ∑ d, gi a d * (dg b d c + dg c d b - dg d b c)

/-- Euler–Lagrange residual of the free-particle Lagrangian, component `i`. -/
def EL (i : Fin n) : ℝ :=
  ∑ j, (∑ k, dg k i j * v k * v j + g i j * acc j) - 1 / 2 * ∑ j, ∑ k, dg i j k * v j * v k

/-- The symmetrized velocity term equals `Σ_d g_ad`-lowered Christoffel contraction. -/
theorem key (d : Fin n) :
    ∑ j, ∑ k, dg k d j * v k * v j - 1 / 2 * ∑ j, ∑ k, dg d j k * v j * v k =
      ∑ b, ∑ c, 1 / 2 * (dg b d c + dg c d b - dg d b c) * v b * v c := by
  have h1 : ∑ j, ∑ k, dg k d j * v k * v j = ∑ b, ∑ c, dg b d c * v b * v c := by
    rw [Finset.sum_comm]
  have h2 : ∑ j, ∑ k, dg k d j * v k * v j = ∑ b, ∑ c, dg c d b * v b * v c := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_; ring
  have h3 : ∑ j, ∑ k, dg d j k * v j * v k = ∑ b, ∑ c, dg d b c * v b * v c := rfl
  calc _ = 1 / 2 * (∑ b, ∑ c, dg b d c * v b * v c) + 1 / 2 * (∑ b, ∑ c, dg c d b * v b * v c)
        - 1 / 2 * ∑ b, ∑ c, dg d b c * v b * v c := by rw [← h1, ← h2, h3]; ring
    _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; ring

/-- **Euler–Lagrange ⇒ geodesic equation.** -/
theorem geodesic_of_EL
    (hinv : ∀ a j, ∑ d, gi a d * g d j = if a = j then 1 else 0)
    (hEL : ∀ i, EL g dg v acc i = 0) (a : Fin n) :
    acc a = -∑ b, ∑ c, Γ gi dg a b c * v b * v c := by
  have hlow : ∀ d, ∑ j, g d j * acc j = -∑ b, ∑ c, 1 / 2 * (dg b d c + dg c d b - dg d b c) * v b * v c := by
    intro d
    have := hEL d
    simp only [EL, Finset.sum_add_distrib] at this
    rw [← key dg v d]; linarith
  have : ∑ d, gi a d * ∑ j, g d j * acc j = acc a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hinv, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← this]
  simp only [hlow, Γ, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

end FormalPhys.GeodesicEq
