import FormalPhys.FockSpace

/-!
# Smeared quantum fields on the Fock space

A quantum field is an operator-valued distribution: only its smearings `φ(f)` against test
functions are operators. On the concrete Fock space of `FockSpace.lean`, a test function
supported on a finite set of modes `S` is a coefficient function `f : ℕ → ℂ`, and

  `a(f) = Σ_{k∈S} conj(f k) a_k`,  `a†(f) = Σ_{k∈S} f k a_k†`,  `φ(f) = a(f) + a†(f)`.

* `cre_comm`: creators commute, `[a_j†, a_k†] = 0`.
* `ann_sum`, `cre_sum`: the mode operators are linear.
* `smeared_ccr`: `[a(f), a†(g)] = ⟨f, g⟩`, with `⟨f, g⟩ = Σ_{k∈S} conj(f k) g k`;
  the field algebra is the CCR algebra over the one-particle space of test functions.
* `smeared_ann_comm`, `smeared_cre_comm`: `[a(f), a(g)] = 0 = [a†(f), a†(g)]`.
* `field_commutator`: `[φ(f), φ(g)] = ⟨f, g⟩ − ⟨g, f⟩ = 2i Im ⟨f, g⟩`.
* `locality`: fields smeared with test functions of disjoint support commute, the Fock-space
  form of microcausality.
-/

open Finsupp Finset

namespace FormalPhys.SmearedFields

open FormalPhys.FockSpace

/-- **Creators commute.** -/
theorem cre_comm (j k : ℕ) (ψ : Occ → ℂ) (n : Occ) :
    cre j (cre k ψ) n = cre k (cre j ψ) n := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · have hkj : ¬k = j := Ne.symm hjk
    have e1 : (n - single j 1 : Occ) k = n k := by simp [single_apply, hjk]
    have e2 : (n - single k 1 : Occ) j = n j := by simp [single_apply, hkj]
    have e3 : n - single j 1 - single k 1 = n - single k 1 - single j 1 := by
      ext i
      simp only [coe_tsub, Pi.sub_apply, single_apply]
      split_ifs <;> omega
    simp only [cre, e1, e2, e3]
    split_ifs <;> ring

/-- `a_k` is linear. -/
theorem ann_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → Occ → ℂ) (k : ℕ) (n : Occ) :
    ann k (fun m => ∑ i ∈ s, c i * φ i m) n = ∑ i ∈ s, c i * ann k (φ i) n := by
  simp only [ann, Finset.mul_sum]
  congr 1; funext i; ring

/-- `a_k†` is linear. -/
theorem cre_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (φ : ι → Occ → ℂ) (k : ℕ) (n : Occ) :
    cre k (fun m => ∑ i ∈ s, c i * φ i m) n = ∑ i ∈ s, c i * cre k (φ i) n := by
  simp only [cre]
  split_ifs
  · simp
  · rw [Finset.mul_sum]; congr 1; funext i; ring

variable (S : Finset ℕ)

/-- The smeared annihilation operator `a(f)`. -/
noncomputable def annF (f : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) : ℂ :=
  ∑ k ∈ S, star (f k) * ann k ψ n

/-- The smeared creation operator `a†(f)`. -/
noncomputable def creF (f : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) : ℂ :=
  ∑ k ∈ S, f k * cre k ψ n

/-- The one-particle inner product of test functions. -/
noncomputable def inner (f g : ℕ → ℂ) : ℂ := ∑ k ∈ S, star (f k) * g k

/-- The smeared field `φ(f) = a(f) + a†(f)`. -/
noncomputable def field (f : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) : ℂ :=
  annF S f ψ n + creF S f ψ n

/-- **Smeared canonical commutation relations** `[a(f), a†(g)] = ⟨f, g⟩`. -/
theorem smeared_ccr (f g : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) :
    annF S f (creF S g ψ) n - creF S g (annF S f ψ) n = inner S f g * ψ n := by
  unfold annF creF inner
  simp only [ann_sum, cre_sum]
  calc (∑ k ∈ S, star (f k) * ∑ l ∈ S, g l * ann k (cre l ψ) n) -
        ∑ l ∈ S, g l * ∑ k ∈ S, star (f k) * cre l (ann k ψ) n
      = ∑ k ∈ S, ∑ l ∈ S, star (f k) * g l * (ann k (cre l ψ) n - cre l (ann k ψ) n) := by
        simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (s := S) (t := S)
          (f := fun l k => g l * (star (f k) * cre l (ann k ψ) n))]
        congr 1 <;>
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k ∈ S, ∑ l ∈ S, star (f k) * g l * (if k = l then ψ n else 0) := by
        simp only [ccr]
    _ = (∑ k ∈ S, star (f k) * g k) * ψ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq S k]
        simp [hk]

/-- Smeared annihilators commute. -/
theorem smeared_ann_comm (f g : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) :
    annF S f (annF S g ψ) n = annF S g (annF S f ψ) n := by
  unfold annF
  simp only [ann_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [ann_comm]; ring

/-- Smeared creators commute. -/
theorem smeared_cre_comm (f g : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) :
    creF S f (creF S g ψ) n = creF S g (creF S f ψ) n := by
  unfold creF
  simp only [cre_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cre_comm]; ring

/-- The field operators are additive in the state. -/
lemma annF_add (f : ℕ → ℂ) (φ ψ : Occ → ℂ) (n : Occ) :
    annF S f (fun m => φ m + ψ m) n = annF S f φ n + annF S f ψ n := by
  unfold annF ann; rw [← Finset.sum_add_distrib]; congr 1; funext k; ring

lemma creF_add (f : ℕ → ℂ) (φ ψ : Occ → ℂ) (n : Occ) :
    creF S f (fun m => φ m + ψ m) n = creF S f φ n + creF S f ψ n := by
  unfold creF cre; rw [← Finset.sum_add_distrib]; congr 1; funext k; split_ifs <;> ring

/-- **The field commutator** `[φ(f), φ(g)] = ⟨f, g⟩ − ⟨g, f⟩`, a c-number. -/
theorem field_commutator (f g : ℕ → ℂ) (ψ : Occ → ℂ) (n : Occ) :
    field S f (field S g ψ) n - field S g (field S f ψ) n =
      (inner S f g - inner S g f) * ψ n := by
  unfold field
  rw [annF_add, creF_add, annF_add, creF_add]
  have h1 := smeared_ccr S f g ψ n
  have h2 := smeared_ccr S g f ψ n
  have h3 := smeared_ann_comm S f g ψ n
  have h4 := smeared_cre_comm S f g ψ n
  linear_combination h1 - h2 + h3 + h4

/-- `⟨f, g⟩ − ⟨g, f⟩ = 2i Im⟨f, g⟩`. -/
theorem commutator_imaginary (f g : ℕ → ℂ) :
    inner S f g - inner S g f = 2 * Complex.I * (inner S f g).im := by
  have : inner S g f = star (inner S f g) := by
    unfold inner; rw [star_sum]; congr 1; funext k; simp [mul_comm]
  rw [this]
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring

/-- **Locality:** fields smeared with test functions of disjoint support commute. -/
theorem locality (f g : ℕ → ℂ) (hdisj : ∀ k, f k = 0 ∨ g k = 0) (ψ : Occ → ℂ) (n : Occ) :
    field S f (field S g ψ) n = field S g (field S f ψ) n := by
  have h0 : ∀ a b : ℕ → ℂ, (∀ k, a k = 0 ∨ b k = 0) → inner S a b = 0 := fun a b h => by
    unfold inner
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases h k with h | h <;> simp [h]
  have := field_commutator S f g ψ n
  rw [h0 f g hdisj, h0 g f (fun k => (hdisj k).symm), sub_zero, zero_mul] at this
  exact sub_eq_zero.1 this

end FormalPhys.SmearedFields
