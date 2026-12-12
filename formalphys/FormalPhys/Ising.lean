import Mathlib

/-!
# The Ising model on an arbitrary finite graph

Spins `σ : Fin n → Bool` with values `s(σ i) = ±1`, couplings `J i j` (any graph, any
signs: ferromagnetic, antiferromagnetic or frustrated), external field `B`:

`E_B(σ) = −Σᵢ Σⱼ J i j s(σ i) s(σ j) − B Σᵢ s(σ i)`,
`Z = Σ_σ e^{−β E(σ)}`, thermal magnetization `Σ_σ s(σ k) e^{−β E(σ)} / Z`.

* the global spin flip is a symmetry of the zero-field energy;
* hence **no spontaneous magnetization in finite volume**: at `B = 0` every site has
  zero thermal magnetization, at every temperature and for every coupling graph
  (a phase transition needs the infinite-volume limit);
* the magnetization is an odd function of the field;
* the partition function is positive.
-/

open BigOperators

noncomputable section

namespace FormalPhys.Ising

variable {n : ℕ}

def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

def energy (J : Fin n → Fin n → ℝ) (B : ℝ) (σ : Fin n → Bool) : ℝ :=
  -(∑ i, ∑ j, J i j * spin (σ i) * spin (σ j)) - B * ∑ i, spin (σ i)

def flip (σ : Fin n → Bool) : Fin n → Bool := fun i => !(σ i)

theorem flip_flip (σ : Fin n → Bool) : flip (flip σ) = σ := by
  funext i; simp [flip]

/-- Global spin flip as a permutation of configurations. -/
def flipEquiv : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨flip, flip, flip_flip, flip_flip⟩

/-- Flipping all spins maps the energy in field `B` to the energy in field `−B`. -/
theorem energy_flip (J : Fin n → Fin n → ℝ) (B : ℝ) (σ : Fin n → Bool) :
    energy J B (flip σ) = energy J (-B) σ := by
  simp [energy, flip, Finset.sum_neg_distrib]

/-- At zero field the global flip is a symmetry of the energy. -/
theorem energy_flip_zero (J : Fin n → Fin n → ℝ) (σ : Fin n → Bool) :
    energy J 0 (flip σ) = energy J 0 σ := by
  rw [energy_flip, neg_zero]

def Z (J : Fin n → Fin n → ℝ) (B β : ℝ) : ℝ := ∑ σ, Real.exp (-β * energy J B σ)

/-- Unnormalized magnetization at site `k`. -/
def mag (J : Fin n → Fin n → ℝ) (B β : ℝ) (k : Fin n) : ℝ :=
  ∑ σ, spin (σ k) * Real.exp (-β * energy J B σ)

theorem Z_pos (J : Fin n → Fin n → ℝ) (B β : ℝ) : 0 < Z J B β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The magnetization is odd in the field: `m(−B) = −m(B)`. -/
theorem mag_odd (J : Fin n → Fin n → ℝ) (B β : ℝ) (k : Fin n) :
    mag J (-B) β k = -mag J B β k := by
  unfold mag
  rw [← Equiv.sum_comp flipEquiv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  show spin (flip σ k) * Real.exp (-β * energy J (-B) (flip σ)) = _
  rw [energy_flip, neg_neg]
  simp [flip]

/-- **No spontaneous magnetization in finite volume**: at zero field, every site has
zero thermal magnetization, for every temperature and every coupling graph. -/
theorem no_spontaneous_magnetization (J : Fin n → Fin n → ℝ) (β : ℝ) (k : Fin n) :
    mag J 0 β k / Z J 0 β = 0 := by
  have h := mag_odd J 0 β k
  rw [neg_zero] at h
  have : mag J 0 β k = 0 := by linarith
  rw [this, zero_div]

/-- The partition function is even in the field. -/
theorem Z_even (J : Fin n → Fin n → ℝ) (B β : ℝ) : Z J (-B) β = Z J B β := by
  unfold Z
  rw [← Equiv.sum_comp flipEquiv]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  show Real.exp (-β * energy J (-B) (flip σ)) = _
  rw [energy_flip, neg_neg]

end FormalPhys.Ising
