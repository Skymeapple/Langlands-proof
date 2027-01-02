import PhysChem.Collision

/-!
# One collision preserves phase-space volume

A system of hard spheres is a point of a Euclidean space `H` (all positions) moving freely outside obstacles
`{x | ‖L x‖ < ε}`, where `L x = xᵢ - xⱼ` for a pair of spheres of diameter `ε`. Here one obstacle is treated, for any
linear `L : H → E` with `L L* = 2`.

* `hitTime`, `hit_norm`, `before_hit`: the time at which a free trajectory enters the obstacle.
* `scatter`: replaces the incoming free trajectory by the outgoing one; `scatter_hit`, `after_hit`, `scatter_energy`.
* `scatter_reverse`: reversing velocities and scattering again undoes it.
* `scatter_measurePreserving`: `scatter` preserves the volume of phase space. Its derivative preserves the symplectic
  form, so its determinant is `±1`.
* `pairL`, `scatter_pair`: for two of `N` spheres this is the collision law `collide`.

Dynamics with several collisions is not constructed here.
-/

namespace PhysChem.Kinetic

open MeasureTheory Filter Topology Module Set
open scoped InnerProductSpace

/-! ## Maps preserving a nondegenerate form -/

theorem det_sq_of_preserves {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (T : V →ₗ[ℝ] V) (h : ∀ x y, B (T x) (T y) = B x y) :
    |LinearMap.det T| = 1 := by
  classical
  let b := finBasis ℝ V
  have h1 : B.comp T T = B := LinearMap.ext₂ h
  have h2 := LinearMap.BilinForm.toMatrix_comp b b B T T
  rw [h1] at h2
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at h3
  have h4 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have h5 : LinearMap.det T ^ 2 = 1 := by
    have : LinearMap.det T ^ 2 * (LinearMap.BilinForm.toMatrix b B).det = 1 * (LinearMap.BilinForm.toMatrix b B).det := by
      linear_combination -h3
    exact mul_right_cancel₀ h4 this
  rw [← sq_abs] at h5
  nlinarith [abs_nonneg (LinearMap.det T)]

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The symplectic form of phase space. -/
noncomputable def symp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : LinearMap.BilinForm ℝ (H × H) :=
  LinearMap.mk₂ ℝ (fun p q => ⟪p.1, q.2⟫_ℝ - ⟪p.2, q.1⟫_ℝ)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul]; ring)

theorem symp_apply (p q : H × H) : symp H p q = ⟪p.1, q.2⟫_ℝ - ⟪p.2, q.1⟫_ℝ := rfl

theorem symp_nondegenerate : (symp H).Nondegenerate := by
  constructor
  · intro p hp
    have h1 := hp (-p.2, p.1)
    rw [symp_apply, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have a : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have b : ‖p.2‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact Prod.ext (norm_eq_zero.mp a) (norm_eq_zero.mp b)
  · intro p hp
    have h1 := hp (p.2, -p.1)
    rw [symp_apply, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have a : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have b : ‖p.2‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact Prod.ext (norm_eq_zero.mp a) (norm_eq_zero.mp b)

/-! ## The free trajectory and the obstacle -/

/-- Discriminant of `‖y + t u‖² = ε²`. -/
noncomputable def disc (ε : ℝ) (y u : E) : ℝ := ⟪y, u⟫_ℝ ^ 2 - ‖u‖ ^ 2 * (‖y‖ ^ 2 - ε ^ 2)

/-- States whose free trajectory, followed in both time directions, crosses the obstacle. -/
def Hits (L : H →L[ℝ] E) (ε : ℝ) : Set (H × H) := {z | 0 < disc ε (L z.1) (L z.2)}

/-- The time of entry, negative if it lies in the past. -/
noncomputable def hitTime (L : H →L[ℝ] E) (ε : ℝ) (z : H × H) : ℝ :=
  (-⟪L z.1, L z.2⟫_ℝ - √(disc ε (L z.1) (L z.2))) / ‖L z.2‖ ^ 2

/-- The contact direction at entry. -/
noncomputable def hitDir (L : H →L[ℝ] E) (ε : ℝ) (z : H × H) : E := ε⁻¹ • (L z.1 + hitTime L ε z • L z.2)

/-- **The scattering map**: the outgoing free trajectory, extended back to time zero. -/
noncomputable def scatter (L : H →L[ℝ] E) (ε : ℝ) (z : H × H) : H × H :=
  (z.1 + (ε - ⟪L z.1, hitDir L ε z⟫_ℝ) • L.adjoint (hitDir L ε z),
   z.2 - ⟪L z.2, hitDir L ε z⟫_ℝ • L.adjoint (hitDir L ε z))

section Geometry

variable {L : H →L[ℝ] E} {ε : ℝ} {z : H × H}

theorem hits_ne (h : z ∈ Hits L ε) : ‖L z.2‖ ≠ 0 := fun h0 => by
  have h1 : L z.2 = 0 := norm_eq_zero.mp h0
  simp [Hits, disc, h1] at h

theorem norm_line (y u : E) (t : ℝ) : ‖y + t • u‖ ^ 2 = ‖y‖ ^ 2 + 2 * t * ⟪y, u⟫_ℝ + t ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem hitTime_eq (h : z ∈ Hits L ε) :
    hitTime L ε z * ‖L z.2‖ ^ 2 = -⟪L z.1, L z.2⟫_ℝ - √(disc ε (L z.1) (L z.2)) := by
  rw [hitTime, div_mul_cancel₀ _ (pow_ne_zero 2 (hits_ne h))]

theorem line_sub (h : z ∈ Hits L ε) (t : ℝ) : ‖L z.2‖ ^ 2 * (‖L z.1 + t • L z.2‖ ^ 2 - ε ^ 2) =
    (t - hitTime L ε z) * ‖L z.2‖ ^ 2 * ((t - hitTime L ε z) * ‖L z.2‖ ^ 2 - 2 * √(disc ε (L z.1) (L z.2))) := by
  have h1 := hitTime_eq h
  have h2 : √(disc ε (L z.1) (L z.2)) ^ 2 = disc ε (L z.1) (L z.2) := Real.sq_sqrt (le_of_lt h)
  have h4 : disc ε (L z.1) (L z.2) = ⟪L z.1, L z.2⟫_ℝ ^ 2 - ‖L z.2‖ ^ 2 * (‖L z.1‖ ^ 2 - ε ^ 2) := rfl
  rw [norm_line]
  have h3 : (t - hitTime L ε z) * ‖L z.2‖ ^ 2 = t * ‖L z.2‖ ^ 2 + ⟪L z.1, L z.2⟫_ℝ + √(disc ε (L z.1) (L z.2)) := by
    rw [sub_mul, h1]; ring
  rw [h3]
  linear_combination h2 + h4

/-- At the time of entry the distance is `ε`. -/
theorem hit_norm (hε : 0 < ε) (h : z ∈ Hits L ε) : ‖L z.1 + hitTime L ε z • L z.2‖ = ε := by
  have h1 := line_sub h (hitTime L ε z)
  rw [sub_self, zero_mul, zero_mul] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hits_ne h))
  exact (sq_eq_sq₀ (norm_nonneg _) hε.le).mp (sub_eq_zero.mp h2)

/-- Before the time of entry the trajectory is outside the obstacle. -/
theorem before_hit (hε : 0 < ε) (h : z ∈ Hits L ε) {t : ℝ} (ht : t < hitTime L ε z) : ε < ‖L z.1 + t • L z.2‖ := by
  have hu : 0 < ‖L z.2‖ ^ 2 := by have := hits_ne h; positivity
  have h1 := line_sub h t
  have h2 : (t - hitTime L ε z) * ‖L z.2‖ ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) hu
  have h3 := mul_pos_of_neg_of_neg h2 (by linarith [Real.sqrt_nonneg (disc ε (L z.1) (L z.2))] :
    (t - hitTime L ε z) * ‖L z.2‖ ^ 2 - 2 * √(disc ε (L z.1) (L z.2)) < 0)
  rw [← h1] at h3
  have h4 := (mul_pos_iff_of_pos_left hu).mp h3
  exact (sq_lt_sq₀ hε.le (norm_nonneg _)).mp (by linarith)

theorem smul_hitDir (hε : 0 < ε) : ε • hitDir L ε z = L z.1 + hitTime L ε z • L z.2 := by
  rw [hitDir, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

theorem hitDir_norm (hε : 0 < ε) (h : z ∈ Hits L ε) : ‖hitDir L ε z‖ = 1 := by
  rw [hitDir, norm_smul, hit_norm hε h, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_cancel₀ hε.ne']

/-- The trajectory enters: the normal velocity is negative. -/
theorem inner_hitDir (hε : 0 < ε) (h : z ∈ Hits L ε) :
    ε * ⟪L z.2, hitDir L ε z⟫_ℝ = -√(disc ε (L z.1) (L z.2)) := by
  rw [← real_inner_smul_right, smul_hitDir hε, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hitTime_eq h, real_inner_comm]
  ring

theorem inner_hitDir_neg (hε : 0 < ε) (h : z ∈ Hits L ε) : ⟪L z.2, hitDir L ε z⟫_ℝ < 0 := by
  have h1 := inner_hitDir hε h
  have h2 : 0 < √(disc ε (L z.1) (L z.2)) := Real.sqrt_pos.mpr h
  by_contra h3
  push Not at h3
  linarith [mul_nonneg hε.le h3]

/-- The displacement is the time of entry times the normal velocity. -/
theorem shift_eq (hε : 0 < ε) (h : z ∈ Hits L ε) :
    ε - ⟪L z.1, hitDir L ε z⟫_ℝ = hitTime L ε z * ⟪L z.2, hitDir L ε z⟫_ℝ := by
  have h1 : ⟪ε • hitDir L ε z, hitDir L ε z⟫_ℝ = ε := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hitDir_norm hε h]; ring
  rw [smul_hitDir hε, inner_add_left, real_inner_smul_left] at h1
  linarith

/-- The incoming and outgoing trajectories meet at the time of entry. -/
theorem scatter_hit (hε : 0 < ε) (h : z ∈ Hits L ε) :
    (scatter L ε z).1 + hitTime L ε z • (scatter L ε z).2 = z.1 + hitTime L ε z • z.2 := by
  simp only [scatter]
  rw [shift_eq hε h, smul_sub, smul_smul]; abel

variable (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p)
include hL

/-- Kinetic energy is conserved. -/
theorem scatter_energy (hε : 0 < ε) (h : z ∈ Hits L ε) : ‖(scatter L ε z).2‖ = ‖z.2‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [scatter]
  rw [norm_sub_sq_real, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq (L.adjoint _), ContinuousLinearMap.adjoint_inner_left, hL,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hitDir_norm hε h]
  ring

theorem L_scatter_snd : L (scatter L ε z).2 = L z.2 - (2 * ⟪L z.2, hitDir L ε z⟫_ℝ) • hitDir L ε z := by
  simp only [scatter, map_sub, map_smul, hL, smul_smul]; rw [mul_comm]

/-- The outgoing trajectory as seen from the contact point. -/
theorem L_scatter_line (hε : 0 < ε) (h : z ∈ Hits L ε) (t : ℝ) : L (scatter L ε z).1 + t • L (scatter L ε z).2 =
    ε • hitDir L ε z + (t - hitTime L ε z) • L (scatter L ε z).2 := by
  have h1 := congrArg L (scatter_hit hε h)
  simp only [map_add, map_smul] at h1
  rw [smul_hitDir hε, ← h1, sub_smul]; abel

theorem inner_scatter (hε : 0 < ε) (h : z ∈ Hits L ε) :
    ⟪L (scatter L ε z).2, hitDir L ε z⟫_ℝ = -⟪L z.2, hitDir L ε z⟫_ℝ := by
  rw [L_scatter_snd hL, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hitDir_norm hε h]; ring

theorem norm_L_scatter (hε : 0 < ε) (h : z ∈ Hits L ε) : ‖L (scatter L ε z).2‖ = ‖L z.2‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [L_scatter_snd hL, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    hitDir_norm hε h]
  ring

/-- After the collision the trajectory stays outside the obstacle. -/
theorem after_hit (hε : 0 < ε) (h : z ∈ Hits L ε) {t : ℝ} (ht : hitTime L ε z < t) :
    ε < ‖L (scatter L ε z).1 + t • L (scatter L ε z).2‖ := by
  refine (sq_lt_sq₀ hε.le (norm_nonneg _)).mp ?_
  rw [L_scatter_line hL hε h, norm_line, norm_smul, hitDir_norm hε h, real_inner_smul_left, real_inner_comm,
    inner_scatter hL hε h, Real.norm_of_nonneg hε.le]
  have h1 := inner_hitDir_neg hε h
  have h2 : 0 < t - hitTime L ε z := by linarith
  nlinarith [mul_pos (mul_pos h2 hε) (neg_pos.mpr h1), mul_nonneg (sq_nonneg (t - hitTime L ε z))
    (sq_nonneg ‖L (scatter L ε z).2‖)]

/-! ## Reversal -/

/-- Reverse the velocities. -/
def rev (z : H × H) : H × H := (z.1, -z.2)

/-- The reversed outgoing trajectory enters the obstacle at the same point, at the opposite time. -/
theorem reverse_data (hε : 0 < ε) (h : z ∈ Hits L ε) : rev (scatter L ε z) ∈ Hits L ε ∧
    hitTime L ε (rev (scatter L ε z)) = -hitTime L ε z ∧ hitDir L ε (rev (scatter L ε z)) = hitDir L ε z := by
  set ω := hitDir L ε z with hω
  set τ := hitTime L ε z with hτ
  set u' := L (scatter L ε z).2 with hu'
  have e1 : L (rev (scatter L ε z)).1 = ε • ω - τ • u' := by
    have := L_scatter_line hL hε h 0
    rw [zero_smul, add_zero, zero_sub, neg_smul, ← sub_eq_add_neg] at this
    exact this
  have e2 : L (rev (scatter L ε z)).2 = -u' := by simp [rev, hu']
  have i1 : ⟪ω, u'⟫_ℝ = -⟪L z.2, ω⟫_ℝ := by rw [real_inner_comm]; exact inner_scatter hL hε h
  have i2 : ‖ω‖ = 1 := hitDir_norm hε h
  have i3 : ‖u'‖ = ‖L z.2‖ := norm_L_scatter hL hε h
  have i4 := inner_hitDir hε h
  have hs : 0 < √(disc ε (L z.1) (L z.2)) := Real.sqrt_pos.mpr h
  have d : disc ε (ε • ω - τ • u') (-u') = (ε * ⟪L z.2, ω⟫_ℝ) ^ 2 := by
    rw [disc, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      i1, norm_neg, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, i1, norm_smul, norm_smul, i2,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have d' : √(disc ε (ε • ω - τ • u') (-u')) = -(ε * ⟪L z.2, ω⟫_ℝ) := by
    rw [d, Real.sqrt_sq_eq_abs, abs_of_neg (by rw [i4]; linarith)]
  have m : rev (scatter L ε z) ∈ Hits L ε := by
    change 0 < disc ε _ _
    rw [e1, e2, d, i4, neg_sq]; exact pow_pos hs 2
  have t : hitTime L ε (rev (scatter L ε z)) = -τ := by
    have hu : ‖u'‖ ^ 2 ≠ 0 := by rw [i3]; exact pow_ne_zero 2 (hits_ne h)
    rw [hitTime, e1, e2, d', inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, i1, norm_neg, div_eq_iff hu]
    ring
  refine ⟨m, t, ?_⟩
  rw [hitDir, t, e1, e2, smul_neg, neg_smul, neg_neg, sub_add_cancel, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

/-- **Reversibility.** -/
theorem scatter_reverse (hε : 0 < ε) (h : z ∈ Hits L ε) : rev (scatter L ε (rev (scatter L ε z))) = z := by
  obtain ⟨-, -, h3⟩ := reverse_data hL hε h
  have hn := hitDir_norm hε h
  have a1 : L (rev (scatter L ε z)).1 = L z.1 + (2 * (ε - ⟪L z.1, hitDir L ε z⟫_ℝ)) • hitDir L ε z := by
    simp only [rev, scatter, map_add, map_smul, hL, smul_smul]; rw [mul_comm]
  have a2 : L (rev (scatter L ε z)).2 = -(L z.2 - (2 * ⟪L z.2, hitDir L ε z⟫_ℝ) • hitDir L ε z) := by
    rw [← L_scatter_snd hL]; simp [rev]
  have b1 : ε - ⟪L (rev (scatter L ε z)).1, hitDir L ε z⟫_ℝ = -(ε - ⟪L z.1, hitDir L ε z⟫_ℝ) := by
    rw [a1, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
  have b2 : ⟪L (rev (scatter L ε z)).2, hitDir L ε z⟫_ℝ = ⟪L z.2, hitDir L ε z⟫_ℝ := by
    rw [a2, inner_neg_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
  have c1 : (scatter L ε (rev (scatter L ε z))).1 = z.1 := by
    change (rev (scatter L ε z)).1 + (ε - ⟪L (rev (scatter L ε z)).1, hitDir L ε (rev (scatter L ε z))⟫_ℝ) •
      L.adjoint (hitDir L ε (rev (scatter L ε z))) = z.1
    rw [h3, b1]; simp only [rev, scatter]; rw [neg_smul, add_neg_cancel_right]
  have c2 : (scatter L ε (rev (scatter L ε z))).2 = -z.2 := by
    change (rev (scatter L ε z)).2 - ⟪L (rev (scatter L ε z)).2, hitDir L ε (rev (scatter L ε z))⟫_ℝ •
      L.adjoint (hitDir L ε (rev (scatter L ε z))) = -z.2
    rw [h3, b2]; simp only [rev, scatter]; abel
  exact Prod.ext c1 (by change -(scatter L ε (rev (scatter L ε z))).2 = z.2; rw [c2, neg_neg])

omit hL in
theorem rev_hits (h : z ∈ Hits L ε) : rev z ∈ Hits L ε := by
  have : disc ε (L (rev z).1) (L (rev z).2) = disc ε (L z.1) (L z.2) := by
    simp only [disc, rev, map_neg, inner_neg_right, norm_neg]; ring
  change 0 < disc ε _ _
  rw [this]; exact h

omit hL [FiniteDimensional ℝ H] in
theorem rev_rev (z : H × H) : rev (rev z) = z := by simp [rev]

theorem scatter_mem (hε : 0 < ε) (h : z ∈ Hits L ε) : scatter L ε z ∈ Hits L ε := by
  have := rev_hits (reverse_data hL hε h).1
  rwa [rev_rev] at this

theorem scatter_injOn (hε : 0 < ε) : InjOn (scatter L ε) (Hits L ε) := fun z hz z' hz' h => by
  rw [← scatter_reverse hL hε hz, h, scatter_reverse hL hε hz']

theorem scatter_image (hε : 0 < ε) : scatter L ε '' Hits L ε = Hits L ε := by
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact scatter_mem (z := z) hL hε hz) fun z hz => ?_
  have h1 : rev z ∈ Hits L ε := rev_hits hz
  have h2 := scatter_reverse (z := rev z) hL hε h1
  have h4 := (reverse_data (z := rev z) hL hε h1).1
  generalize rev (scatter L ε (rev z)) = y at h2 h4
  refine ⟨y, h4, ?_⟩
  have h3 := congrArg rev h2
  rwa [rev_rev, rev_rev] at h3

end Geometry

/-! ## The derivative is symplectic -/

section Derivative

variable {L : H →L[ℝ] E} {ε : ℝ} {z : H × H}

theorem hits_isOpen : IsOpen (Hits L ε) := by
  refine isOpen_lt continuous_const ?_
  unfold disc; fun_prop

theorem hitTime_differentiableAt (h : z ∈ Hits L ε) : DifferentiableAt ℝ (hitTime L ε) z := by
  have h1 : disc ε (L z.1) (L z.2) ≠ 0 := ne_of_gt h
  have h2 : ‖L z.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hits_ne h)
  have a1 : DifferentiableAt ℝ (fun z : H × H => L z.1) z := by fun_prop
  have a2 : DifferentiableAt ℝ (fun z : H × H => L z.2) z := by fun_prop
  have a3 := a1.inner ℝ a2
  have a4 : DifferentiableAt ℝ (fun z : H × H => disc ε (L z.1) (L z.2)) z := by
    unfold disc
    exact (a3.pow 2).sub ((a2.norm_sq ℝ).mul ((a1.norm_sq ℝ).sub_const _))
  have a5 : DifferentiableAt ℝ (fun z : H × H => ‖L z.2‖ ^ 2) z := a2.norm_sq ℝ
  have a6 : DifferentiableAt ℝ (fun z : H × H => -⟪L z.1, L z.2⟫_ℝ - √(disc ε (L z.1) (L z.2))) z :=
    a3.neg.sub (a4.sqrt h1)
  have a7 := a6.mul (a5.inv h2)
  refine a7.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  rw [hitTime, div_eq_mul_inv]; rfl

theorem hitDir_differentiableAt (h : z ∈ Hits L ε) : DifferentiableAt ℝ (hitDir L ε) z := by
  have a1 : DifferentiableAt ℝ (fun z : H × H => L z.1) z := by fun_prop
  have a2 : DifferentiableAt ℝ (fun z : H × H => L z.2) z := by fun_prop
  exact (a1.add ((hitTime_differentiableAt h).smul a2)).const_smul ε⁻¹

theorem scatter_differentiableAt (h : z ∈ Hits L ε) : DifferentiableAt ℝ (scatter L ε) z := by
  have a1 : DifferentiableAt ℝ (fun z : H × H => L z.1) z := by fun_prop
  have a2 : DifferentiableAt ℝ (fun z : H × H => L z.2) z := by fun_prop
  have a3 := hitDir_differentiableAt h
  have a4 : DifferentiableAt ℝ (fun z => L.adjoint (hitDir L ε z)) z := L.adjoint.differentiableAt.comp z a3
  exact (differentiableAt_fst.add (((differentiableAt_const ε).sub (a1.inner ℝ a3)).smul a4)).prodMk
    (differentiableAt_snd.sub ((a2.inner ℝ a3).smul a4))

omit [FiniteDimensional ℝ H] in
theorem deriv_along {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : H × H → G} {z : H × H}
    (hf : DifferentiableAt ℝ f z) (d : H × H) : HasDerivAt (fun r : ℝ => f (z + r • d)) (fderiv ℝ f z d) 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • d) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hl

/-- The derivative in a direction `(a, b)`, through the changes `w` of the contact direction and `s` of the time. -/
theorem scatter_deriv (hε : 0 < ε) (h : z ∈ Hits L ε) (d : H × H) : ∃ (w : E) (s : ℝ), ⟪hitDir L ε z, w⟫_ℝ = 0 ∧
    L d.1 = ε • w - hitTime L ε z • L d.2 - s • L z.2 ∧
    fderiv ℝ (scatter L ε) z d =
      (d.1 + ((-(⟪L d.1, hitDir L ε z⟫_ℝ + ⟪L z.1, w⟫_ℝ)) • L.adjoint (hitDir L ε z) +
          (ε - ⟪L z.1, hitDir L ε z⟫_ℝ) • L.adjoint w),
       d.2 - ((⟪L d.2, hitDir L ε z⟫_ℝ + ⟪L z.2, w⟫_ℝ) • L.adjoint (hitDir L ε z) +
          ⟪L z.2, hitDir L ε z⟫_ℝ • L.adjoint w)) := by
  -- everything along the line `z + r d`
  have hl : HasDerivAt (fun r : ℝ => z + r • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have e0 : z + (0 : ℝ) • d = z := by simp
  have dω := deriv_along (hitDir_differentiableAt h) d
  have dτ := deriv_along (hitTime_differentiableAt h) d
  have dK := deriv_along (scatter_differentiableAt h) d
  set w := fderiv ℝ (hitDir L ε) z d
  set s := fderiv ℝ (hitTime L ε) z d
  have d1 : HasDerivAt (fun r : ℝ => (z + r • d).1) d.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d.1).const_add z.1
  have d2 : HasDerivAt (fun r : ℝ => (z + r • d).2) d.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d.2).const_add z.2
  have y1 : HasDerivAt (fun r : ℝ => L (z + r • d).1) (L d.1) 0 := L.hasFDerivAt.comp_hasDerivAt 0 d1
  have y2 : HasDerivAt (fun r : ℝ => L (z + r • d).2) (L d.2) 0 := L.hasFDerivAt.comp_hasDerivAt 0 d2
  have y3 : HasDerivAt (fun r : ℝ => L.adjoint (hitDir L ε (z + r • d))) (L.adjoint w) 0 :=
    L.adjoint.hasFDerivAt.comp_hasDerivAt 0 dω
  refine ⟨w, s, ?_, ?_, ?_⟩
  · have n1 := dω.inner ℝ dω
    have n2 : (fun r : ℝ => ⟪hitDir L ε (z + r • d), hitDir L ε (z + r • d)⟫_ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
      have : ∀ᶠ r : ℝ in 𝓝 0, z + r • d ∈ Hits L ε :=
        hl.continuousAt.eventually_mem (by rw [e0]; exact hits_isOpen.mem_nhds h)
      filter_upwards [this] with r hr
      rw [real_inner_self_eq_norm_sq, hitDir_norm hε hr]; norm_num
    have n3 := (n1.congr_of_eventuallyEq n2.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    rw [e0] at n3
    have := real_inner_comm w (hitDir L ε z)
    linarith
  · have n1 := dω.const_smul ε
    have n2 := y1.add (dτ.smul y2)
    have n3 : (fun r : ℝ => ε • hitDir L ε (z + r • d)) =
        (fun r : ℝ => L (z + r • d).1) + ((fun r => hitTime L ε (z + r • d)) • fun r : ℝ => L (z + r • d).2) :=
      funext fun r => by
        rw [smul_hitDir (L := L) (z := z + r • d) hε, Pi.add_apply, Pi.smul_apply']
    have n4 := n1.unique (n3 ▸ n2)
    rw [e0] at n4
    rw [n4]; abel
  · have n1 := ((y1.inner ℝ dω).const_sub ε).smul y3
    have n2 := (y2.inner ℝ dω).smul y3
    have n3 := (d1.add n1).prodMk (d2.sub n2)
    have n4 := dK.unique n3
    rw [n4, e0]
    refine Prod.ext ?_ ?_
    · simp only; rw [add_comm (_ • L.adjoint w), add_comm ⟪L z.1, w⟫_ℝ]
    · simp only; rw [add_comm (_ • L.adjoint w), add_comm ⟪L z.2, w⟫_ℝ]

theorem scatter_symplectic (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p) (hε : 0 < ε) (h : z ∈ Hits L ε)
    (d d' : H × H) : symp H (fderiv ℝ (scatter L ε) z d) (fderiv ℝ (scatter L ε) z d') = symp H d d' := by
  obtain ⟨w, s, h1, h2, h3⟩ := scatter_deriv hε h d
  obtain ⟨w', s', h1', h2', h3'⟩ := scatter_deriv hε h d'
  have hn := hitDir_norm hε h
  have hsh := shift_eq hε h
  have hy : ∀ p : E, ⟪hitDir L ε z, p⟫_ℝ = 0 → ⟪L z.1, p⟫_ℝ = -(hitTime L ε z * ⟪L z.2, p⟫_ℝ) := fun p hp => by
    have := congrArg (fun q => ⟪q, p⟫_ℝ) (smul_hitDir (L := L) (z := z) hε)
    simp only [inner_add_left, real_inner_smul_left, hp] at this
    linarith
  rw [h3, h3', hsh, hy w h1, hy w' h1', symp_apply, symp_apply]
  have aa : ∀ p q : E, ⟪L.adjoint p, L.adjoint q⟫_ℝ = 2 * ⟪p, q⟫_ℝ := fun p q => by
    rw [ContinuousLinearMap.adjoint_inner_left, hL, real_inner_smul_right]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, aa, real_inner_self_eq_norm_sq, hn]
  simp only [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  set ω := hitDir L ε z
  set τ := hitTime L ε z
  set u := L z.2
  have c1 : ⟪w, ω⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
  have c2 : ⟪w', ω⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1'
  simp only [h2, h2', inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, h1, h1', c1, c2, real_inner_comm u ω, real_inner_comm u w, real_inner_comm u w',
    real_inner_comm (L d.2) ω, real_inner_comm (L d'.2) ω, real_inner_comm (L d.2) w, real_inner_comm (L d'.2) w,
    real_inner_comm (L d.2) w', real_inner_comm (L d'.2) w', real_inner_comm w' w]
  ring

end Derivative

/-! ## Volume -/

section Volume

variable [MeasurableSpace H] [BorelSpace H] {L : H →L[ℝ] E} {ε : ℝ}

omit [FiniteDimensional ℝ H] in
theorem hitDir_measurable [FiniteDimensional ℝ H] [MeasurableSpace E] [BorelSpace E] : Measurable (hitDir L ε) := by
  have h1 : Measurable fun z : H × H => L z.1 := (by fun_prop : Continuous fun z : H × H => L z.1).measurable
  have h2 : Measurable fun z : H × H => L z.2 := (by fun_prop : Continuous fun z : H × H => L z.2).measurable
  have h3 : Measurable (hitTime L ε) := by
    unfold hitTime disc
    exact ((h1.inner h2).neg.sub (((h1.inner h2).pow_const 2).sub ((h2.norm.pow_const 2).mul
      ((h1.norm.pow_const 2).sub_const _))).sqrt).div (h2.norm.pow_const 2)
  exact (h1.add (h3.smul h2)).const_smul _

theorem scatter_measurable : Measurable (scatter L ε) := by
  borelize E
  have h1 : Measurable fun z : H × H => L z.1 := (by fun_prop : Continuous fun z : H × H => L z.1).measurable
  have h2 : Measurable fun z : H × H => L z.2 := (by fun_prop : Continuous fun z : H × H => L z.2).measurable
  have h3 : Measurable (hitDir L ε) := hitDir_measurable
  have h4 := L.adjoint.continuous.measurable.comp h3
  exact (measurable_fst.add ((measurable_const.sub (h1.inner h3)).smul h4)).prodMk
    (measurable_snd.sub ((h2.inner h3).smul h4))

/-- **A collision preserves the volume of phase space.** -/
theorem scatter_measurePreserving (hL : ∀ p : E, L (L.adjoint p) = (2 : ℝ) • p) (hε : 0 < ε) :
    MeasurePreserving (scatter L ε) ((volume : Measure (H × H)).restrict (Hits L ε))
      ((volume : Measure (H × H)).restrict (Hits L ε)) := by
  have hHaar : (volume : Measure (H × H)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hU : MeasurableSet (Hits L ε) := hits_isOpen.measurableSet
  have hc : ContinuousOn (scatter L ε) (Hits L ε) := fun z hz => (scatter_differentiableAt hz).continuousAt.continuousWithinAt
  have hm : AEMeasurable (scatter L ε) ((volume : Measure (H × H)).restrict (Hits L ε)) := hc.aemeasurable hU
  have himg : ∀ s ⊆ Hits L ε, MeasurableSet s → volume (scatter L ε '' s) = volume s := fun s hs hsm => by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hsm
      (fun z hz => (scatter_differentiableAt (hs hz)).hasFDerivAt.hasFDerivWithinAt) ((scatter_injOn hL hε).mono hs)]
    rw [← setLIntegral_one]
    refine setLIntegral_congr_fun hsm fun z hz => ?_
    have := det_sq_of_preserves (symp H) symp_nondegenerate (fderiv ℝ (scatter L ε) z : H × H →ₗ[ℝ] H × H)
      fun p q => scatter_symplectic hL hε (hs hz) p q
    simp only [ContinuousLinearMap.det, this, ENNReal.ofReal_one]
  refine ⟨scatter_measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply scatter_measurable hs, Measure.restrict_apply (scatter_measurable hs), Measure.restrict_apply hs,
    ← himg _ inter_subset_right ((scatter_measurable hs).inter hU), image_preimage_inter, scatter_image hL hε]

end Volume

/-! ## Two spheres among `N` -/

section Pair

variable {N : ℕ}

/-- Positions or velocities of `N` particles. -/
abbrev Conf (E : Type*) (N : ℕ) := PiLp 2 fun _ : Fin N => E

/-- `x ↦ xᵢ - xⱼ`. -/
noncomputable def pairL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (i j : Fin N) : Conf E N →L[ℝ] E :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => E) i : Conf E N →L[ℝ] E) - PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => E) j

omit [FiniteDimensional ℝ E] in
theorem pairL_apply (i j : Fin N) (x : Conf E N) : pairL E i j x = x i - x j := rfl

theorem pairL_adjoint (i j : Fin N) (p : E) (k : Fin N) :
    (pairL E i j).adjoint p k = (if k = i then p else 0) - if k = j then p else 0 := by
  have h : (pairL E i j).adjoint p = WithLp.toLp 2 fun k => (if k = i then p else 0) - if k = j then p else 0 := by
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, pairL_apply, PiLp.inner_apply]
    simp only [inner_sub_left, Finset.sum_sub_distrib, inner_sub_right]
    have e : ∀ m : Fin N, ∑ k, ⟪if k = m then p else 0, x k⟫_ℝ = ⟪p, x m⟫_ℝ := fun m => by
      rw [Finset.sum_eq_single m (fun k _ hk => by rw [if_neg hk, inner_zero_left]) (by simp), if_pos rfl]
    rw [e, e]
  rw [h]

theorem pairL_pairL_adjoint {i j : Fin N} (hij : i ≠ j) (p : E) :
    pairL E i j ((pairL E i j).adjoint p) = (2 : ℝ) • p := by
  rw [pairL_apply, pairL_adjoint, pairL_adjoint]
  simp [hij, hij.symm, two_smul]

/-- The scattering map of a pair is the collision law of that pair; the other velocities do not change. -/
theorem scatter_pair {i j : Fin N} (hij : i ≠ j) (ε : ℝ) (z : Conf E N × Conf E N) :
    ((scatter (pairL E i j) ε z).2 i, (scatter (pairL E i j) ε z).2 j) =
      collide (hitDir (pairL E i j) ε z) (z.2 i, z.2 j) ∧
    ∀ k, k ≠ i → k ≠ j → (scatter (pairL E i j) ε z).2 k = z.2 k := by
  have h : ∀ k, (scatter (pairL E i j) ε z).2 k = z.2 k - ⟪z.2 i - z.2 j, hitDir (pairL E i j) ε z⟫_ℝ •
      ((if k = i then hitDir (pairL E i j) ε z else 0) - if k = j then hitDir (pairL E i j) ε z else 0) := fun k => by
    rw [← pairL_adjoint]; rfl
  refine ⟨?_, fun k hi hj => by rw [h]; simp [hi, hj]⟩
  rw [h, h]; simp [collide, hij, hij.symm]

end Pair

end PhysChem.Kinetic
