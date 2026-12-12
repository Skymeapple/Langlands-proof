import FormalPhys.PeierlsCount
import FormalPhys.PeierlsEnergy

/-!
# Peierls' theorem for the 2-D Ising model, fully assembled

Configurations in the box `Λ = [−(R−2), R−2]²` with `+` boundary condition are the sets `S ⊆ Λ`
of minus spins; the energy is `H(S) = 2|∂S|` (twice the number of dual boundary edges, up to a
constant). This module discharges every hypothesis of `PeierlsEnergy.peierls_assembled`:

* `band_of_bd`, `inside_band`: boundary contours stay in a band around `Λ`, and their parity
  interiors stay in `Λ`;
* `energy_drop`: flipping inside a contour `γ ⊆ ∂S` lowers the energy by exactly `2|γ|`;
* `flip_injective`: the flip is injective;
* `covered`: **if the origin carries a minus spin, some contour `γ ⊆ ∂S` of length `L` passes
  through a point `(k, 0)` with `0 ≤ k < L/2` and is recorded by a non-backtracking step code**;
* `count`: the number of such codes of length `L` is at most `L · 3^L`;
* `peierls_ising`: **for every box and every `β` with `e^{−2β} ≤ 1/12`,
  `P(σ₀ = −) < ½`**: spontaneous magnetization at low temperature, uniformly in the volume.
-/

namespace FormalPhys.PeierlsIsingBound

open SimpleGraph FormalPhys.GridCycles FormalPhys.PeierlsContours FormalPhys.PeierlsFlip
  FormalPhys.PeierlsIsing FormalPhys.PeierlsCount FormalPhys.PeierlsSurround
  FormalPhys.PeierlsEnergy Real

/-- The band containing all boundary contours of a configuration in `[−(R−2), R−2]²`. -/
def InBand (R : ℤ) (v : ℤ × ℤ) : Prop := -(R - 1) ≤ v.1 ∧ v.1 ≤ R - 2 ∧ -(R - 1) ≤ v.2 ∧ v.2 ≤ R - 2

theorem band_of_bd {S : Finset (ℤ × ℤ)} {R : ℤ} (hS : PeierlsContours.Inside S R) {p q : ℤ × ℤ}
    (h : bd S p q) : InBand R p := by
  have key : ∀ a b : ℤ × ℤ, (a ∈ S ↔ b ∉ S) → a ∈ S ∨ b ∈ S := by
    intro a b hab; by_cases ha : a ∈ S
    · exact Or.inl ha
    · exact Or.inr (by by_contra hb; exact ha (hab.2 hb))
  unfold InBand
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
  rcases key _ _ h with h' | h' <;> have := hS _ h' <;> simp only at this <;> omega

/-- The parity interior of a contour in the band lies in the box `[−(R−2), R−2]²`. -/
theorem inside_band {o : ℤ × ℤ} (γ : grid.Walk o o) {R : ℤ} (hγ : ∀ v ∈ γ.support, InBand R v)
    {y : ℤ × ℤ} (hy : PeierlsInterior.Inside γ y) : y ∈ box (R - 2) := by
  obtain ⟨v, hv, hlt⟩ := FormalPhys.PeierlsDistance.exists_left y γ hy
  have hpos : 0 < γ.edges.countP (FormalPhys.PeierlsDistance.rayS y) := by
    rcases hy with ⟨k, hk⟩; omega
  obtain ⟨e, he, hr⟩ := (List.countP_pos _).mp hpos
  induction e using Sym2.ind with
  | h a b =>
    have ha := hγ a (γ.fst_mem_support_of_mem_edges he)
    have hb := hγ b (γ.snd_mem_support_of_mem_edges he)
    have hv' := hγ v hv
    unfold InBand at ha hb hv'
    simp only [FormalPhys.PeierlsDistance.rayS, Sym2.lift_mk, FormalPhys.PeierlsDistance.rayE,
      decide_eq_true_eq] at hr
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    omega

theorem band_of_mem_bdEdges {S : Finset (ℤ × ℤ)} {R : ℤ} (hS : PeierlsContours.Inside S R)
    {e : Sym2 (ℤ × ℤ)} (he : e ∈ bdEdges S R) {v : ℤ × ℤ} (hv : v ∈ e) : InBand R v := by
  induction e using Sym2.ind with
  | h p q =>
    have h := ((mem_bdEdges S R p q).1 he).2.2
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact band_of_bd hS h
    · exact band_of_bd hS (bd_symm S h)

/-- Every vertex of a walk of positive length lies on one of its edges. -/
theorem exists_edge_of_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b), 0 < w.length → ∀ v ∈ w.support, ∃ e ∈ w.edges, v ∈ e
  | _, _, Walk.nil, h, _, _ => absurd h (by simp)
  | a, _, Walk.cons (v := c) hac p, _, v, hv => by
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨s(v, c), by simp, Sym2.mem_mk_left _ _⟩
    · cases p with
      | nil =>
        rw [Walk.support_nil, List.mem_singleton] at hv
        subst hv
        exact ⟨s(a, v), by simp, Sym2.mem_mk_right _ _⟩
      | cons h' q =>
        obtain ⟨e, he, hve⟩ := exists_edge_of_mem_support (Walk.cons h' q) (by simp) v hv
        exact ⟨e, by simp only [Walk.edges_cons, List.mem_cons] at he ⊢; exact Or.inr he, hve⟩

/-! ### Configurations, energy and the flip -/

/-- Configurations: sets of minus spins in `[−(R−2), R−2]²`. -/
abbrev Ω (R : ℤ) := ↥(box (R - 2)).powerset

instance (R : ℤ) : Nonempty (Ω R) := ⟨⟨∅, Finset.empty_mem_powerset _⟩⟩

theorem inside_of (R : ℤ) (S : Ω R) : PeierlsContours.Inside S.1 R := by
  intro s hs
  have := Finset.mem_powerset.1 S.2 hs
  simp only [box, Finset.mem_product, Finset.mem_Icc] at this
  omega

/-- The Ising energy: twice the number of boundary edges. -/
noncomputable def H (R : ℤ) (S : Ω R) : ℝ := 2 * (bdEdges S.1 R).card

/-- Inside status from an edge set: odd number of ray crossings. -/
def insideE (E : Finset (Sym2 (ℤ × ℤ))) (y : ℤ × ℤ) : Prop :=
  Odd (E.filter (fun e => FormalPhys.PeierlsDistance.rayS y e = true)).card

theorem inside_iff {o : ℤ × ℤ} (γ : grid.Walk o o) (hγ : γ.IsTrail) (y : ℤ × ℤ) :
    PeierlsInterior.Inside γ y ↔ insideE γ.edges.toFinset y := by
  unfold PeierlsInterior.Inside insideE
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hγ.edges_nodup.filter _)]
  rw [List.toFinset_filter]

open Classical in
/-- Flip every site of the box inside the edge set `E`. -/
noncomputable def flipE (R : ℤ) (E : Finset (Sym2 (ℤ × ℤ))) (S : Finset (ℤ × ℤ)) :
    Finset (ℤ × ℤ) :=
  symmDiff S ((box (R - 2)).filter (insideE E))

theorem flipE_mem (R : ℤ) (E : Finset (Sym2 (ℤ × ℤ))) (S : Ω R) :
    flipE R E S.1 ∈ (box (R - 2)).powerset := by
  rw [Finset.mem_powerset]
  intro y hy
  simp only [flipE, Finset.mem_symmDiff, Finset.mem_filter] at hy
  rcases hy with ⟨h, _⟩ | ⟨⟨h, _⟩, _⟩
  · exact Finset.mem_powerset.1 S.2 h
  · exact h

/-- Contour indices: a length and an edge set. -/
abbrev ι := ℕ × Finset (Sym2 (ℤ × ℤ))

/-- The flip attached to a contour index. -/
noncomputable def T (R : ℤ) (i : ι) (S : Ω R) : Ω R := ⟨flipE R i.2 S.1, flipE_mem R i.2 S⟩

theorem flip_injective (R : ℤ) (i : ι) : Function.Injective (T R i) := by
  intro S S' h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  simp only [T, flipE] at h'
  ext y
  have := congrArg (y ∈ ·) h'
  simp only [Finset.mem_symmDiff, eq_iff_iff] at this
  tauto

open Classical in
/-- The event that `γ` (length `i.1`, edges `i.2`) is a contour of `S`. -/
noncomputable def A (R : ℤ) (i : ι) : Finset (Ω R) :=
  Finset.univ.filter fun S => ∃ o, ∃ γ : grid.Walk o o, γ.IsTrail ∧ γ.length = i.1 ∧
    γ.edges.toFinset = i.2 ∧ (∀ v ∈ γ.support, InBand R v) ∧ ∀ e ∈ γ.edges, e ∈ bdEdges S.1 R

/-- **Energy drop:** flipping inside a contour `γ ⊆ ∂S` lowers `H` by `2|γ|`. -/
theorem energy_drop (R : ℤ) (i : ι) (S : Ω R) (hS : S ∈ A R i) :
    H R (T R i S) = H R S - 2 * i.1 := by
  classical
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨o, γ, htr, hlen, hE, hband, hsub⟩ := hS
  have hS' : ∀ y, y ∈ flipE R i.2 S.1 ↔ (y ∈ S.1 ↔ ¬ PeierlsInterior.Inside γ y) := by
    intro y
    have hb := @inside_band _ γ R hband y
    rw [inside_iff γ htr, hE] at hb ⊢
    simp only [flipE, Finset.mem_symmDiff, Finset.mem_filter]
    tauto
  have hsub' : ∀ p q, s(p, q) ∈ γ.edges → bd S.1 p q := fun p q h =>
    ((mem_bdEdges S.1 R p q).1 (hsub _ h)).2.2
  have hset : bdEdges (flipE R i.2 S.1) R = bdEdges S.1 R \ γ.edges.toFinset := by
    ext e
    induction e using Sym2.ind with
    | h p q =>
      rw [Finset.mem_sdiff, mem_bdEdges, mem_bdEdges, List.mem_toFinset]
      constructor
      · rintro ⟨hp, hq, h⟩
        have := (flip_removes γ htr S.1 _ hS' hsub' (adj_of_bd h)).1 h
        exact ⟨⟨hp, hq, this.1⟩, this.2⟩
      · rintro ⟨⟨hp, hq, h⟩, hm⟩
        exact ⟨hp, hq, (flip_removes γ htr S.1 _ hS' hsub' (adj_of_bd h)).2 ⟨h, hm⟩⟩
  have hcard : ((bdEdges (flipE R i.2 S.1) R).card : ℝ) = (bdEdges S.1 R).card - γ.length := by
    rw [hset, Finset.card_sdiff (fun e he => hsub e (List.mem_toFinset.1 he)),
      List.toFinset_card_of_nodup htr.edges_nodup, Walk.length_edges]
    have : γ.length ≤ (bdEdges S.1 R).card := by
      rw [← Walk.length_edges, ← List.toFinset_card_of_nodup htr.edges_nodup]
      exact Finset.card_le_card (fun e he => hsub e (List.mem_toFinset.1 he))
    rw [Nat.cast_sub this]
  simp only [H, T]
  rw [hcard, hlen]
  ring

/-! ### Counting contour codes -/

/-- Codes of contours of length `L` through `(k, 0)` with `k < L/2`. -/
def code (L : ℕ) : Finset ι :=
  ((Finset.range (L / 2)) ×ˢ NB L).image fun kd => (L, (dec ((kd.1 : ℤ), 0) kd.2).toFinset)

/-- All codes of length `< M`. -/
def Γ (M : ℕ) : Finset ι := (Finset.range M).biUnion code

/-- **At most `L · 3^L` contour codes of length `L`.** -/
theorem count (M L : ℕ) : (((Γ M).filter (fun i => i.1 = L)).card : ℝ) ≤ L * 3 ^ L := by
  have hsub : (Γ M).filter (fun i => i.1 = L) ⊆ code L := by
    intro i hi
    simp only [Finset.mem_filter, Γ, Finset.mem_biUnion] at hi
    obtain ⟨⟨L', _, hL'⟩, hL⟩ := hi
    simp only [code, Finset.mem_image] at hL' ⊢
    obtain ⟨kd, hkd, rfl⟩ := hL'
    simp only at hL
    subst hL
    exact ⟨kd, hkd, rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (code L).card ≤ L / 2 * (NB L).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  have h3 : L / 2 * (NB L).card ≤ L * 3 ^ L := by
    rcases L with _ | n
    · simp
    · have := card_NB n
      calc (n + 1) / 2 * (NB (n + 1)).card ≤ (n + 1) / 2 * (4 * 3 ^ n) :=
            Nat.mul_le_mul_left _ this
        _ ≤ (n + 1) * 3 ^ (n + 1) := by
          rw [pow_succ]
          have : (n + 1) / 2 * 4 ≤ (n + 1) * 3 := by omega
          nlinarith [pow_pos (show 0 < 3 by norm_num) n]
  exact_mod_cast h1.trans (h2.trans h3)

/-! ### Covering the event `σ₀ = −` -/

/-- All dual edges of the box. -/
def allE (R : ℤ) : Finset (Sym2 (ℤ × ℤ)) := (box R ×ˢ box R).image fun pq => s(pq.1, pq.2)

theorem bdEdges_sub (S : Finset (ℤ × ℤ)) (R : ℤ) : bdEdges S R ⊆ allE R := by
  classical
  unfold bdEdges allE
  convert Finset.image_subset_image (Finset.filter_subset _ _)

/-- A length bound for all contours in the box. -/
def M (R : ℤ) : ℕ := (allE R).card + 1

/-- Ray crossings of a boundary edge are exactly the crossing edges of `PeierlsSurround`. -/
theorem ray_iff {S : Finset (ℤ × ℤ)} {R : ℤ} (hin : PeierlsContours.Inside S R) (x : ℤ × ℤ)
    {p q : ℤ × ℤ} (h : bd S p q) :
    FormalPhys.PeierlsDistance.rayS x s(p, q) = true ↔ s(p, q) ∈ rayEdges S x (R - x.1).toNat := by
  have hp := band_of_bd hin h
  have hq := band_of_bd hin (bd_symm S h)
  unfold InBand at hp hq
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨x1, x2⟩ := x
  simp only [FormalPhys.PeierlsDistance.rayS, Sym2.lift_mk, FormalPhys.PeierlsDistance.rayE,
    decide_eq_true_eq, rayEdges, Finset.mem_image, crossings, Finset.mem_filter,
    Finset.mem_range] at hp hq ⊢
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hk : (((p1 - x1).toNat : ℕ) : ℤ) = p1 - x1 := Int.toNat_of_nonneg (by omega)
    have hN : (((R - x1).toNat : ℕ) : ℤ) = R - x1 := Int.toNat_of_nonneg (by omega)
    refine ⟨(p1 - x1).toNat, ⟨by omega, ?_⟩, ?_⟩
    · simp only [row, ne_eq, decide_eq_decide]
      push_cast
      rw [hk, show x1 + (p1 - x1) = p1 by ring, show x1 + (p1 - x1 + 1) = p1 + 1 by ring]
      by_cases hc : p2 = x2
      · have hq' : (q1, q2) = (p1, p2 - 1) := by
          rw [Prod.mk.injEq]; constructor <;> omega
        rw [hq', bd_down] at h
        subst hc
        tauto
      · have hq' : (q1, q2) = (p1, p2 + 1) := by
          rw [Prod.mk.injEq]; constructor <;> omega
        rw [hq', bd_up] at h
        rw [show x2 = p2 + 1 by omega]
        tauto
    · rw [Sym2.eq_iff]; simp only [Prod.mk.injEq]; omega
  · rintro ⟨k, ⟨hk, _⟩, heq⟩
    rw [Sym2.eq_iff] at heq
    simp only [Prod.mk.injEq] at heq
    omega

/-- **Covering:** a minus spin at the origin forces a contour with a recorded code. -/
theorem covered (R : ℤ) :
    (Finset.univ.filter fun S : Ω R => ((0 : ℤ), (0 : ℤ)) ∈ S.1) ⊆ (Γ (M R)).biUnion (A R) := by
  classical
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hin := inside_of R S
  obtain ⟨cs, hcyc, -, -, c, hc, hodd⟩ := surrounding_contour hin hS
  let φ : boundary S.1 R →g grid := ⟨Subtype.val, fun {a b} h => adj_of_bd h⟩
  set γ0 := c.2.map φ with hγ0
  have htr0 : γ0.IsTrail :=
    (Walk.map_isTrail_iff_of_injective (f := φ) Subtype.val_injective).2 (hcyc c hc).isTrail
  have hmap : (Sym2.map φ : Sym2 (box R) → Sym2 (ℤ × ℤ)) = Sym2.map Subtype.val := rfl
  have hedge0 : ∀ e ∈ γ0.edges, e ∈ bdEdges S.1 R := by
    intro e he
    rw [hγ0, Walk.edges_map, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    induction e0 using Sym2.ind with
    | h a b =>
      have hadj : bd S.1 a.1 b.1 := c.2.adj_of_mem_edges he0
      rw [Sym2.map_pair_eq]
      exact (mem_bdEdges S.1 R a.1 b.1).2 ⟨a.2, b.2, hadj⟩
  have hodd0 : Odd (γ0.edges.countP (FormalPhys.PeierlsDistance.rayS ((0 : ℤ), (0 : ℤ)))) := by
    have : γ0.edges.countP (FormalPhys.PeierlsDistance.rayS ((0 : ℤ), (0 : ℤ))) =
        cross (R := R) S.1 ((0 : ℤ), (0 : ℤ)) (R - ((0 : ℤ), (0 : ℤ)).1).toNat c.2.edges := by
      unfold cross
      rw [List.countP_eq_length_filter, hγ0, Walk.edges_map, hmap]
      congr 1
      apply List.filter_congr
      intro e he
      rw [List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      induction e0 using Sym2.ind with
      | h a b =>
        have hadj : bd S.1 a.1 b.1 := c.2.adj_of_mem_edges he0
        rw [Sym2.map_pair_eq, Bool.eq_iff_iff, decide_eq_true_iff]
        exact ray_iff hin _ hadj
    rw [this]; exact hodd
  have hpos : 0 < γ0.edges.countP (FormalPhys.PeierlsDistance.rayS ((0 : ℤ), (0 : ℤ))) := by
    rcases hodd0 with ⟨k, hk⟩; omega
  obtain ⟨e, he, hr⟩ := (List.countP_pos _).mp hpos
  obtain ⟨k, hv⟩ : ∃ k : ℕ, ((k : ℤ), (0 : ℤ)) ∈ γ0.support := by
    induction e using Sym2.ind with
    | h a b =>
      simp only [FormalPhys.PeierlsDistance.rayS, Sym2.lift_mk, FormalPhys.PeierlsDistance.rayE,
        decide_eq_true_eq] at hr
      have hk : ((a.1.toNat : ℕ) : ℤ) = a.1 := Int.toNat_of_nonneg (by omega)
      refine ⟨a.1.toNat, ?_⟩
      by_cases ha : a.2 = 0
      · convert γ0.fst_mem_support_of_mem_edges he using 1
        rw [Prod.ext_iff]; exact ⟨hk, ha.symm⟩
      · convert γ0.snd_mem_support_of_mem_edges he using 1
        rw [Prod.ext_iff]; constructor <;> omega
  have hdist := FormalPhys.PeierlsDistance.crossing_distance ((0 : ℤ), (0 : ℤ)) γ0 hodd0
    (k := (k : ℤ)) (by positivity) (by simpa using hv)
  set γ := γ0.rotate hv
  have htr : γ.IsTrail := htr0.rotate hv
  have hperm : γ.edges.Perm γ0.edges := (γ0.rotate_edges hv).perm
  have hlen : γ.length = γ0.length := by
    rw [← Walk.length_edges, ← Walk.length_edges, hperm.length_eq]
  have hsubγ : ∀ e ∈ γ.edges, e ∈ bdEdges S.1 R := fun e he => hedge0 e (hperm.subset he)
  have hband : ∀ v ∈ γ.support, InBand R v := by
    intro v hv'
    obtain ⟨e, he, hve⟩ := exists_edge_of_mem_support γ (by omega) v hv'
    exact band_of_mem_bdEdges hin (hsubγ e he) hve
  have hcardE : γ.length ≤ (allE R).card := by
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup htr.edges_nodup]
    exact Finset.card_le_card fun e he =>
      bdEdges_sub S.1 R (hsubγ e (List.mem_toFinset.1 he))
  refine Finset.mem_biUnion.2 ⟨(γ.length, γ.edges.toFinset), ?_, ?_⟩
  · refine Finset.mem_biUnion.2 ⟨γ.length, Finset.mem_range.2 (by unfold M; omega), ?_⟩
    refine Finset.mem_image.2 ⟨(k, dirs γ), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_range]; omega
    · exact (mem_NB _ _).2 ⟨length_dirs γ, dirs_nb γ htr⟩
    · simp only [dec_dirs]
  · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, γ, htr, rfl, rfl, hband, hsubγ⟩

/-! ### The theorem -/

/-- **Peierls' theorem for the 2-D Ising model.** In every box, with `+` boundary condition, the
probability of a minus spin at the origin is below `½` once `e^{−2β} ≤ 1/12`. -/
theorem peierls_ising (R : ℤ) (β : ℝ) (hβ : exp (-2 * β) ≤ 1 / 12) :
    prob β (H R) (Finset.univ.filter fun S : Ω R => ((0 : ℤ), (0 : ℤ)) ∈ S.1) < 1 / 2 :=
  peierls_assembled β hβ (H R) (Γ (M R)) Prod.fst (A R) (T R)
    (fun i _ _ _ _ _ h => flip_injective R i h) (fun i _ S hS => energy_drop R i S hS) _
    (covered R) (count (M R))

/-- In particular for all `β ≥ ln 12 / 2`. -/
theorem peierls_ising_of_ge (R : ℤ) (β : ℝ) (hβ : Real.log 12 / 2 ≤ β) :
    prob β (H R) (Finset.univ.filter fun S : Ω R => ((0 : ℤ), (0 : ℤ)) ∈ S.1) < 1 / 2 :=
  peierls_ising R β (FormalPhys.Peierls.threshold β hβ)

end FormalPhys.PeierlsIsingBound
