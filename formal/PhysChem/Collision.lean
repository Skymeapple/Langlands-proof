import Mathlib

/-!
# Elastic collisions of two equal hard spheres

`collide ω (v, w)` are the velocities after a collision with unit contact direction `ω`.

* `collide_iff`: the collision law follows from the conservation laws: velocities with the same total momentum
  and energy are the old ones or the outcome of a collision.
* `collide_collide`, `collide_approach`, `collide_measurePreserving`: the map is an involution, reverses the
  approach speed, and preserves phase-space volume.
* `collision_invariant`: in dimension at least two, a continuous `φ` with `φ(v) + φ(w)` unchanged by every
  collision is `a + ⟨b, v⟩ + c |v|²` (Boltzmann, Gronwall). `invariant_dim_one`: in dimension one
  this fails.
-/

namespace PhysChem.Kinetic

open MeasureTheory Filter Topology Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Velocities after the collision. -/
def collide (ω : E) (p : E × E) : E × E := (p.1 - ⟪p.1 - p.2, ω⟫_ℝ • ω, p.2 + ⟪p.1 - p.2, ω⟫_ℝ • ω)

theorem collide_momentum (ω : E) (p : E × E) : (collide ω p).1 + (collide ω p).2 = p.1 + p.2 := by
  simp only [collide]; abel

theorem collide_energy {ω : E} (hω : ‖ω‖ = 1) (p : E × E) :
    ‖(collide ω p).1‖ ^ 2 + ‖(collide ω p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [collide]
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, hω, real_inner_smul_right, real_inner_smul_right,
    mul_one, Real.norm_eq_abs, sq_abs, inner_sub_left]
  ring

theorem collide_approach {ω : E} (hω : ‖ω‖ = 1) (p : E × E) :
    ⟪(collide ω p).1 - (collide ω p).2, ω⟫_ℝ = -⟪p.1 - p.2, ω⟫_ℝ := by
  simp only [collide]
  rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω,
    inner_sub_left]
  ring

theorem collide_collide {ω : E} (hω : ‖ω‖ = 1) (p : E × E) : collide ω (collide ω p) = p := by
  have h := collide_approach hω p
  rw [collide, h]
  ext <;> simp [collide]

theorem collide_swap (ω : E) (p : E × E) : collide ω p.swap = (collide ω p).swap := by
  have h : ⟪p.2 - p.1, ω⟫_ℝ = -⟪p.1 - p.2, ω⟫_ℝ := by rw [← neg_sub, inner_neg_left]
  simp only [collide, Prod.fst_swap, Prod.snd_swap, h, Prod.swap_prod_mk]
  simp [sub_eq_add_neg]

theorem collide_neg (ω : E) (p : E × E) : collide (-ω) p = collide ω p := by simp [collide]

/-- **The collision law follows from the conservation laws.** -/
theorem collide_iff (p p' : E × E) :
    (p'.1 + p'.2 = p.1 + p.2 ∧ ‖p'.1‖ ^ 2 + ‖p'.2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ↔
      p' = p ∨ ∃ ω : E, ‖ω‖ = 1 ∧ p' = collide ω p := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, w⟩ := p
    obtain ⟨v', w'⟩ := p'
    simp only at h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, v' = v - d := ⟨v - v', by abel⟩
    obtain rfl : w' = w + d := by
      have : w' = v + w - (v - d) := by rw [← h1]; abel
      rw [this]; abel
    have h3 : ⟪v - w, d⟫_ℝ = ‖d‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real] at h2
      rw [inner_sub_left]; linarith
    by_cases h0 : d = 0
    · left; simp [h0]
    · right
      have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      refine ⟨‖d‖⁻¹ • d, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
      have h4 : ⟪v - w, ‖d‖⁻¹ • d⟫_ℝ • ‖d‖⁻¹ • d = d := by
        rw [real_inner_smul_right, h3, smul_smul, show ‖d‖⁻¹ * ‖d‖ ^ 2 * ‖d‖⁻¹ = 1 by field_simp, one_smul]
      simp only [collide, h4]
  · rintro (rfl | ⟨ω, hω, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨collide_momentum ω p, collide_energy hω p⟩

/-- The collision as a linear map. -/
def collideL (ω : E) : E × E →ₗ[ℝ] E × E where
  toFun := collide ω
  map_add' p q := by
    simp only [collide, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_sub_add_comm, inner_add_left, add_smul]
    ext <;> simp only <;> abel
  map_smul' c p := by
    simp only [collide, Prod.smul_fst, Prod.smul_snd, ← smul_sub, real_inner_smul_left, RingHom.id_apply,
      Prod.smul_mk, smul_add, mul_smul]

theorem collide_continuous : Continuous fun q : E × E × E => collide q.1 q.2 := by
  unfold collide; fun_prop

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Collisions preserve the volume of velocity space. -/
theorem collide_measurePreserving {ω : E} (hω : ‖ω‖ = 1) :
    MeasurePreserving (collide ω) (volume : Measure (E × E)) volume := by
  have h1 : LinearMap.det (collideL ω) * LinearMap.det (collideL ω) = 1 := by
    rw [← LinearMap.det_comp, ← LinearMap.det_id (A := ℝ) (M := E × E)]
    congr 1
    exact LinearMap.ext fun p => collide_collide hω p
  have h2 : |(LinearMap.det (collideL ω))⁻¹| = 1 := by
    have h : |LinearMap.det (collideL ω)| = 1 := by
      have h' : |LinearMap.det (collideL ω)| ^ 2 = 1 := by rw [sq_abs, sq, h1]
      nlinarith [abs_nonneg (LinearMap.det (collideL ω))]
    rw [abs_inv, h, inv_one]
  have : (volume : Measure (E × E)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E × E))
    (f := collideL ω) (left_ne_zero_of_mul_eq_one h1)
  rw [h2, ENNReal.ofReal_one, one_smul] at h3
  exact ⟨(collide_continuous.comp (by fun_prop : Continuous fun p : E × E => (ω, p))).measurable, h3⟩

end Measure

/-! ## Collision invariants -/

/-- `φ(v) + φ(w)` is not changed by any collision. -/
def IsInvariant (φ : E → ℝ) : Prop :=
  ∀ ω : E, ‖ω‖ = 1 → ∀ p : E × E, φ (collide ω p).1 + φ (collide ω p).2 = φ p.1 + φ p.2

theorem isInvariant_quadratic (a : ℝ) (b : E) (c : ℝ) : IsInvariant fun v => a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2 :=
  fun ω hω p => by
    have h1 := congrArg (fun x => ⟪b, x⟫_ℝ) (collide_momentum ω p)
    have h2 := collide_energy hω p
    simp only [inner_add_right] at h1
    linear_combination h1 + c * h2

theorem IsInvariant.eq_of_conserved {φ : E → ℝ} (h : IsInvariant φ) {v w v' w' : E} (h1 : v' + w' = v + w)
    (h2 : ‖v'‖ ^ 2 + ‖w'‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2) : φ v' + φ w' = φ v + φ w := by
  rcases (collide_iff (v, w) (v', w')).mp ⟨h1, h2⟩ with h3 | ⟨ω, hω, h3⟩
  · rw [(Prod.mk.inj h3).1, (Prod.mk.inj h3).2]
  · have := h ω hω (v, w)
    rwa [← h3] at this

/-- Additive on orthogonal vectors, once the value at `0` is removed. -/
theorem IsInvariant.orth {φ : E → ℝ} (h : IsInvariant φ) {x y : E} (hxy : ⟪x, y⟫_ℝ = 0) :
    φ (x + y) + φ 0 = φ x + φ y :=
  h.eq_of_conserved (add_zero _) (by rw [norm_add_sq_real, hxy, norm_zero]; ring)

/-- A continuous additive function on `[0, ∞)` is linear. -/
theorem linear_of_additive {h : ℝ → ℝ} (hc : Continuous h) (ha : ∀ s t, 0 ≤ s → 0 ≤ t → h (s + t) = h s + h t)
    {s : ℝ} (hs : 0 ≤ s) : h s = s * h 1 := by
  have h0 : h 0 = 0 := by have := ha 0 0 le_rfl le_rfl; rw [add_zero] at this; linarith
  let G : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => h (max s 0) - h (max (-s) 0)) fun s t => by
    have e : max (s + t) 0 + (max (-s) 0 + max (-t) 0) = max (-(s + t)) 0 + (max s 0 + max t 0) := by
      have h1 : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
        rcases le_total r 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      linarith [h1 (s + t), h1 s, h1 t]
    have e1 := congrArg h e
    have p : ∀ r : ℝ, 0 ≤ max r 0 := fun r => le_max_right _ _
    rw [ha _ _ (p _) (add_nonneg (p _) (p _)), ha _ _ (p _) (p _), ha _ _ (p _) (add_nonneg (p _) (p _)),
      ha _ _ (p _) (p _)] at e1
    linarith
  have hG : Continuous G := by
    change Continuous fun s => h (max s 0) - h (max (-s) 0)
    fun_prop
  have h1 := map_real_smul G hG s 1
  have g : ∀ r, 0 ≤ r → G r = h r := fun r hr => by
    change h (max r 0) - h (max (-r) 0) = h r
    rw [max_eq_left hr, max_eq_right (by linarith), h0, sub_zero]
  rwa [smul_eq_mul, mul_one, smul_eq_mul, g s hs, g 1 zero_le_one] at h1

/-- **Collision invariants.** In dimension at least two the continuous ones are combinations of mass, momentum and
energy. -/
theorem collision_invariant [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E) {φ : E → ℝ} (hc : Continuous φ)
    (h : IsInvariant φ) : ∃ (a : ℝ) (b : E) (c : ℝ), ∀ v, φ v = a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2 := by
  -- a vector of length `r` orthogonal to `x`
  have perp : ∀ (x : E) (r : ℝ), 0 ≤ r → ∃ y : E, ⟪x, y⟫_ℝ = 0 ∧ ‖y‖ = r := fun x r hr => by
    have h1 : 0 < finrank ℝ (ℝ ∙ x)ᗮ := by
      have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
      have h3 := finrank_span_le_card (R := ℝ) ({x} : Set E)
      simp at h3
      omega
    have := finrank_pos_iff.mp h1
    obtain ⟨⟨y, hy⟩, hy0⟩ := exists_ne (0 : (ℝ ∙ x)ᗮ)
    have hy1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hy0 (Subtype.ext h)
    refine ⟨(r / ‖y‖) • y, ?_, ?_⟩
    · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy, mul_zero]
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  let ψo : E → ℝ := fun v => (φ v - φ (-v)) / 2
  let ψe : E → ℝ := fun v => (φ v + φ (-v)) / 2 - φ 0
  have co : Continuous ψo := by fun_prop
  have ce : Continuous ψe := by fun_prop
  have orth' : ∀ {x y : E}, ⟪x, y⟫_ℝ = 0 → φ (-(x + y)) + φ 0 = φ (-x) + φ (-y) := fun hxy => by
    rw [neg_add]; exact h.orth (by rw [inner_neg_neg, hxy])
  have oo : ∀ {x y : E}, ⟪x, y⟫_ℝ = 0 → ψo (x + y) = ψo x + ψo y := fun hxy => by
    simp only [ψo]; linarith [h.orth hxy, orth' hxy]
  have oe : ∀ {x y : E}, ⟪x, y⟫_ℝ = 0 → ψe (x + y) = ψe x + ψe y := fun hxy => by
    simp only [ψe]; linarith [h.orth hxy, orth' hxy]
  have no : ∀ x, ψo (-x) = -ψo x := fun x => by simp only [ψo, neg_neg]; ring
  have ne : ∀ x, ψe (-x) = ψe x := fun x => by simp only [ψe, neg_neg]; ring
  -- the odd part is additive
  have add1 : ∀ (x : E) (s t : ℝ), 0 ≤ s → 0 ≤ t → ψo (s • x + t • x) = ψo (s • x) + ψo (t • x) := fun x s t hs ht => by
    obtain ⟨y, hy, hn⟩ := perp x (√(s * t) * ‖x‖) (by positivity)
    have e : s • x + t • x = (s • x + y) + (t • x + -y) := by abel
    have i1 : ⟪s • x + y, t • x + -y⟫_ℝ = 0 := by
      have hy' : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy
      simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right, hy, hy',
        real_inner_self_eq_norm_sq, hn, mul_pow, Real.sq_sqrt (mul_nonneg hs ht)]
      ring
    rw [e, oo i1, oo (by rw [real_inner_smul_left, hy, mul_zero]),
      oo (by rw [inner_neg_right, real_inner_smul_left, hy, mul_zero, neg_zero]), no]
    ring
  have add2 : ∀ (x : E) (s : ℝ), ψo (x + s • x) = ψo x + ψo (s • x) := fun x s => by
    rcases le_total 0 s with hs | hs
    · simpa using add1 x 1 s zero_le_one hs
    · rcases le_total 0 (1 + s) with h1 | h1
      · have h2 := add1 x (1 + s) (-s) h1 (by linarith)
        rw [← add_smul, show 1 + s + -s = 1 by ring, one_smul, neg_smul, no, add_smul, one_smul] at h2
        linarith
      · have h2 := add1 x (-(1 + s)) 1 (by linarith) zero_le_one
        rw [← add_smul, show -(1 + s) + 1 = -s by ring, one_smul, neg_smul, neg_smul, no, no, add_smul, one_smul] at h2
        linarith
  have add3 : ∀ x y : E, ψo (x + y) = ψo x + ψo y := fun x y => by
    by_cases hx : x = 0
    · have : ψo 0 = 0 := by simp [ψo]
      rw [hx, zero_add, this, zero_add]
    · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      set s := ⟪x, y⟫_ℝ / ‖x‖ ^ 2
      set z := y - s • x with hz
      have hxz : ⟪x, z⟫_ℝ = 0 := by
        rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hx'), sub_self]
      have hsz : ∀ r : ℝ, ⟪r • x, z⟫_ℝ = 0 := fun r => by rw [real_inner_smul_left, hxz, mul_zero]
      have e1 : y = s • x + z := by rw [hz]; abel
      have e2 : x + y = (x + s • x) + z := by rw [hz]; abel
      rw [e2, oo (by rw [inner_add_left, hxz, hsz, add_zero]), add2, add_assoc, ← oo (hsz s), ← e1]
  let L : E →L[ℝ] ℝ := (AddMonoidHom.mk' ψo add3).toRealLinearMap co
  -- the even part is radial
  have rad : ∀ x y : E, ‖x‖ = ‖y‖ → ψe x = ψe y := fun x y hxy => by
    set p := (2 : ℝ)⁻¹ • (x + y)
    set q := (2 : ℝ)⁻¹ • (x - y)
    have hpq : ⟪p, q⟫_ℝ = 0 := by
      simp only [p, q, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        real_inner_self_eq_norm_sq, hxy, real_inner_comm x y]
      ring
    have e1 : x = p + q := by simp only [p, q]; module
    have e2 : y = p + -q := by simp only [p, q]; module
    rw [e1, oe hpq, e2, oe (by rw [inner_neg_right, hpq, neg_zero]), ne]
  obtain ⟨e, -, he⟩ := perp 0 1 zero_le_one
  have key : ∀ s, 0 ≤ s → ψe (√s • e) = s * ψe (√1 • e) := fun s hs =>
    linear_of_additive (h := fun s => ψe (√s • e)) (by fun_prop) (fun s t hs ht => by
      obtain ⟨y, hy, hn⟩ := perp e √t (Real.sqrt_nonneg t)
      have hy' : ⟪√s • e, y⟫_ℝ = 0 := by rw [real_inner_smul_left, hy, mul_zero]
      rw [rad (√(s + t) • e) (√s • e + y), oe hy', rad y (√t • e)]
      · rw [hn, norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
      · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_add_sq_real, hy', hn, norm_smul, norm_smul, he, mul_one, mul_one, Real.norm_of_nonneg
          (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs, Real.sq_sqrt ht,
          Real.sq_sqrt (add_nonneg hs ht)]
        ring) hs
  refine ⟨φ 0, (InnerProductSpace.toDual ℝ E).symm L, ψe (√1 • e), fun v => ?_⟩
  have h1 : ψe v = ‖v‖ ^ 2 * ψe (√1 • e) := by
    rw [← key _ (sq_nonneg _)]
    exact rad _ _ (by rw [norm_smul, he, mul_one, Real.sqrt_sq (norm_nonneg v), norm_norm])
  have h2 : ⟪(InnerProductSpace.toDual ℝ E).symm L, v⟫_ℝ = ψo v := InnerProductSpace.toDual_symm_apply
  have h3 : φ v = φ 0 + ψo v + ψe v := by simp only [ψo, ψe]; ring
  rw [h3, h1, h2]; ring

/-- In dimension one a collision only exchanges the velocities, so every function is a collision invariant. -/
theorem invariant_dim_one (φ : ℝ → ℝ) : IsInvariant φ := fun ω hω p => by
  have h : ω * ω = 1 := by
    have := congrArg (· ^ 2) hω
    simpa [sq] using this
  have h1 : (collide ω p).1 = p.2 := by
    simp only [collide, smul_eq_mul, RCLike.inner_apply, conj_trivial]; linear_combination (p.2 - p.1) * h
  have h2 : (collide ω p).2 = p.1 := by
    simp only [collide, smul_eq_mul, RCLike.inner_apply, conj_trivial]; linear_combination (p.1 - p.2) * h
  rw [h1, h2, add_comm]

end PhysChem.Kinetic
