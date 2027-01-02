import PhysChem.Peierls

/-!
# Counting contours on a square-lattice box

On the box `{0,…,n}²` with its outer sites as boundary, at most `m * 64 ^ m` contour sets around a
given site have a cut of `m` edges, whatever `n` is.

* `cut_unsplittable`: the cut of a contour set cannot be divided into two parts with no common
  plaquette. A part would be a closed mod-2 form, hence the coboundary of some `f`; `f` is constant
  on `A` and zero outside, so the part is empty or everything.
* `exists_cover`: such a set of `m` edges is traced by a walk of `2 (m - 1)` steps, each with 8 choices.
* `exists_start`: the walk can start at one of the first `m` edges to the right of `o`.
-/

namespace PhysChem.Peierls

open Finset Relation

/-! ## Unsplittable sets are traced by short walks -/

section Cover

variable {E K : Type*} [DecidableEq E] (nb : E → K → E)

/-- Points visited by the walk from `e` with the given step codes. -/
def cover : E → List K → Finset E
  | e, [] => {e}
  | e, i :: c => insert e (cover (nb e i) c)

variable {nb}

theorem mem_cover_self (e : E) (c : List K) : e ∈ cover nb e c := by
  cases c <;> simp [cover]

/-- A walk through `t` can make a detour to a neighbour `s` and back. -/
theorem cover_detour {t s : E} {i j : K} (hi : nb t i = s) (hj : nb s j = t) (c : List K) :
    ∀ e, t ∈ cover nb e c →
      ∃ c' : List K, c'.length = c.length + 2 ∧ cover nb e c' = insert s (cover nb e c) := by
  have start : ∀ c : List K, ∃ c' : List K, c'.length = c.length + 2 ∧
      cover nb t c' = insert s (cover nb t c) := fun c =>
    ⟨i :: j :: c, rfl, by
      simp only [cover, hi, hj]
      rw [Finset.insert_comm, insert_eq_of_mem (mem_cover_self t c)]⟩
  induction c with
  | nil =>
    intro e h
    obtain rfl : t = e := by simpa [cover] using h
    exact start []
  | cons k c ih =>
    intro e h
    by_cases hte : t = e
    · subst hte; exact start _
    · obtain ⟨c', h1, h2⟩ := ih (nb e k) ((mem_insert.mp h).resolve_left hte)
      exact ⟨k :: c', by simp [h1], by simp only [cover, h2]; exact Finset.insert_comm _ _ _⟩

theorem exists_cover {S : Finset E} {e : E} (he : e ∈ S)
    (hS : ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ t ∈ T, ∃ s ∈ S, s ∉ T ∧ ∃ i j, nb t i = s ∧ nb s j = t) :
    ∃ c : List K, c.length = 2 * (S.card - 1) ∧ cover nb e c = S := by
  have grow : ∀ k, k + 1 ≤ S.card →
      ∃ c : List K, c.length = 2 * k ∧ cover nb e c ⊆ S ∧ (cover nb e c).card = k + 1 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], rfl, by simpa [cover] using he, by simp [cover]⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t, ht, s, hs, hst, i, j, hi, hj⟩ :=
        hS _ h2 ⟨e, mem_cover_self e c⟩ (fun h => by rw [h] at h3; omega)
      obtain ⟨c', h4, h5⟩ := cover_detour hi hj c e ht
      exact ⟨c', by omega, by rw [h5]; exact insert_subset hs h2,
        by rw [h5, card_insert_of_notMem hst, h3]⟩
  have hpos : 0 < S.card := card_pos.mpr ⟨e, he⟩
  obtain ⟨c, h1, h2, h3⟩ := grow (S.card - 1) (by omega)
  exact ⟨c, h1, eq_of_subset_of_card_le h2 (by omega)⟩

end Cover

/-! ## Edges and plaquettes of the quadrant `ℕ × ℕ` -/

/-- `(x, y, false)` joins `(x, y)` to `(x+1, y)`; `(x, y, true)` joins `(x, y)` to `(x, y+1)`. -/
abbrev Edge := ℕ × ℕ × Bool

/-- The four edges of the unit square with lower left corner `p`. -/
def plaq (p : ℕ × ℕ) : Fin 4 → Edge :=
  ![(p.1, p.2, false), (p.1, p.2 + 1, false), (p.1, p.2, true), (p.1 + 1, p.2, true)]

/-- The two unit squares at an edge (the same one twice at the rim of the quadrant). -/
def side : Edge → Bool → ℕ × ℕ
  | (x, y, _), true => (x, y)
  | (x, y, false), false => (x, y - 1)
  | (x, y, true), false => (x - 1, y)

/-- The edges sharing a unit square with `e`, by 8 codes. -/
def nb (e : Edge) (k : Bool × Fin 4) : Edge := plaq (side e k.1) k.2

theorem exists_nb (p : ℕ × ℕ) (i j : Fin 4) : ∃ k, nb (plaq p i) k = plaq p j := by
  have : ∃ s, side (plaq p i) s = p := by
    fin_cases i
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨s, hs⟩ := this
  exact ⟨(s, j), by simp only [nb, hs]⟩

/-- Whether the edge separates the region `a` from its complement. -/
def dA (a : ℕ → ℕ → Bool) : Edge → Bool
  | (x, y, false) => a x y ^^ a (x + 1) y
  | (x, y, true) => a x y ^^ a x (y + 1)

/-- Potential of a mod-2 form `g`, integrated up the columns. -/
def pot (g : Edge → Bool) (x : ℕ) : ℕ → Bool
  | 0 => false
  | y + 1 => pot g x y ^^ g (x, y, true)

private theorem square_aux : ∀ a b c d p q r s f f' : Bool,
    (p → (a ^^ b)) → (q → (c ^^ d)) → (r → (a ^^ c)) → (s → (b ^^ d)) →
    (p → (c ^^ d) → q) → (p → (a ^^ c) → r) → (p → (b ^^ d) → s) →
    (q → (a ^^ b) → p) → (q → (a ^^ c) → r) → (q → (b ^^ d) → s) →
    (r → (a ^^ b) → p) → (r → (c ^^ d) → q) → (r → (b ^^ d) → s) →
    (s → (a ^^ b) → p) → (s → (c ^^ d) → q) → (s → (a ^^ c) → r) →
    p = (f ^^ f') → q = ((f ^^ r) ^^ (f' ^^ s)) := by
  intro a b c d p q r s f f'
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> cases r <;> cases s <;>
    simp

/-- A part `g` of the cut closed under sharing a unit square is exact. -/
theorem horizontal_eq {a : ℕ → ℕ → Bool} {g : Edge → Bool} (h0 : ∀ x, a x 0 = false)
    (hg : ∀ e, g e → dA a e)
    (hp : ∀ p i j, g (plaq p i) → dA a (plaq p j) → g (plaq p j)) (x y : ℕ) :
    g (x, y, false) = (pot g x y ^^ pot g (x + 1) y) := by
  induction y with
  | zero =>
    have := hg (x, 0, false)
    simp only [dA, h0] at this
    simpa [pot] using this
  | succ y ih =>
    have H := hp (x, y)
    exact square_aux (a x y) (a (x + 1) y) (a x (y + 1)) (a (x + 1) (y + 1)) _ _ _ _ _ _
      (hg (x, y, false)) (hg (x, y + 1, false)) (hg (x, y, true)) (hg (x + 1, y, true))
      (H 0 1) (H 0 2) (H 0 3) (H 1 0) (H 1 2) (H 1 3) (H 2 0) (H 2 1) (H 2 3) (H 3 0) (H 3 1)
      (H 3 2) ih

/-! ## The box -/

/-- Sites of the box `{0,…,n}²`. -/
abbrev Site (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- Nearest-neighbour edges of the box: horizontal ones, then vertical ones. -/
abbrev BoxEdge (n : ℕ) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)

def boxU (n : ℕ) : BoxEdge n → Site n
  | .inl e => (e.1.castSucc, e.2)
  | .inr e => (e.1, e.2.castSucc)

def boxV (n : ℕ) : BoxEdge n → Site n
  | .inl e => (e.1.succ, e.2)
  | .inr e => (e.1, e.2.succ)

/-- The outer sites of the box. -/
def boxB (n : ℕ) : Finset (Site n) :=
  univ.filter fun p => p.1 = 0 ∨ p.1 = Fin.last n ∨ p.2 = 0 ∨ p.2 = Fin.last n

def toEdge {n : ℕ} : BoxEdge n → Edge
  | .inl e => (e.1, e.2, false)
  | .inr e => (e.1, e.2, true)

theorem toEdge_injective {n : ℕ} : Function.Injective (toEdge (n := n)) := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp_all [toEdge, Fin.ext_iff]

/-- Indicator of `A` on `ℕ × ℕ`. -/
def ind {n : ℕ} (A : Finset (Site n)) (x y : ℕ) : Bool :=
  decide (∃ (hx : x < n + 1) (hy : y < n + 1), ((⟨x, hx⟩, ⟨y, hy⟩) : Site n) ∈ A)

theorem ind_iff {n : ℕ} {A : Finset (Site n)} (p : Site n) : ind A p.1 p.2 = true ↔ p ∈ A := by
  simp [ind, p.1.is_le, p.2.is_le]

/-- The cut, as edges of the quadrant. -/
def cutE {n : ℕ} (A : Finset (Site n)) : Finset Edge :=
  (cut (boxU n) (boxV n) A).map ⟨toEdge, toEdge_injective⟩

theorem card_cutE {n : ℕ} (A : Finset (Site n)) :
    (cutE A).card = (cut (boxU n) (boxV n) A).card := card_map _

section Box

variable {n : ℕ} {o : Site n} {A : Finset (Site n)}

theorem ind_eq_false (hA : ∀ b ∈ boxB n, b ∉ A) {x y : ℕ}
    (h : x = 0 ∨ n ≤ x ∨ y = 0 ∨ n ≤ y) : ind A x y = false := by
  simp only [ind, decide_eq_false_iff_not]
  rintro ⟨hx, hy, hm⟩
  refine hA _ ?_ hm
  simp only [boxB, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

theorem mem_cutE (hA : ∀ b ∈ boxB n, b ∉ A) (e : Edge) : e ∈ cutE A ↔ dA (ind A) e = true := by
  have hxor : ∀ p q : Bool, (p ^^ q) = true ↔ ¬ (p = true ↔ q = true) := by decide
  constructor
  · intro h
    obtain ⟨e', h', rfl⟩ := mem_map.mp h
    have h' := (mem_filter.mp h').2
    rcases e' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [← ind_iff, ← ind_iff] at h' <;>
      exact (hxor _ _).mpr h'
  · intro h
    obtain ⟨x, y, b⟩ := e
    cases b
    · by_cases hb : x < n ∧ y < n + 1
      · refine mem_map.mpr ⟨.inl (⟨x, hb.1⟩, ⟨y, hb.2⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rw [← ind_iff, ← ind_iff]; exact (hxor _ _).mp h
      · simp only [dA] at h
        rw [ind_eq_false hA (by omega), ind_eq_false hA (by omega)] at h
        cases h
    · by_cases hb : x < n + 1 ∧ y < n
      · refine mem_map.mpr ⟨.inr (⟨x, hb.1⟩, ⟨y, hb.2⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rw [← ind_iff, ← ind_iff]; exact (hxor _ _).mp h
      · simp only [dA] at h
        rw [ind_eq_false hA (by omega), ind_eq_false hA (by omega)] at h
        cases h

/-- The cut of a contour set has no proper part that is closed under sharing a unit square. -/
theorem cut_unsplittable (h : IsContourSet (boxU n) (boxV n) (boxB n) o A) (T : Finset Edge)
    (hT : T ⊆ cutE A) (hne : T.Nonempty) (hTS : T ≠ cutE A) :
    ∃ t ∈ T, ∃ s ∈ cutE A, s ∉ T ∧ ∃ i j, nb t i = s ∧ nb s j = t := by
  by_contra hcon
  have hA := h.disj
  let g : Edge → Bool := fun e => decide (e ∈ T)
  have hgT : ∀ e, g e = true ↔ e ∈ T := fun e => by simp [g]
  have hg : ∀ e, g e → dA (ind A) e := fun e he => (mem_cutE hA e).mp (hT ((hgT e).mp he))
  have hp : ∀ p i j, g (plaq p i) → dA (ind A) (plaq p j) → g (plaq p j) := by
    intro p i j h1 h2
    by_contra h3
    obtain ⟨k, hk⟩ := exists_nb p i j
    obtain ⟨l, hl⟩ := exists_nb p j i
    exact hcon ⟨_, (hgT _).mp h1, _, (mem_cutE hA _).mpr h2, fun h4 => h3 ((hgT _).mpr h4),
      k, l, hk, hl⟩
  have hH := horizontal_eq (fun x => ind_eq_false hA (by omega)) hg hp
  have hV : ∀ x y, g (x, y, true) = (pot g x y ^^ pot g x (y + 1)) := fun x y => by simp [pot]
  -- the potential does not change along an edge outside the cut
  have hstep : ∀ p q : Site n, Adj (boxU n) (boxV n) p q → (p ∈ A ↔ q ∈ A) →
      pot g p.1 p.2 = pot g q.1 q.2 := by
    have key : ∀ e : BoxEdge n, (boxU n e ∈ A ↔ boxV n e ∈ A) →
        pot g (boxU n e).1 (boxU n e).2 = pot g (boxV n e).1 (boxV n e).2 := by
      intro e he
      have h0 : g (toEdge e) = false := by
        by_contra h1
        obtain ⟨e', h2, h3⟩ := mem_map.mp (hT ((hgT _).mp (by simpa using h1)))
        obtain rfl := toEdge_injective h3
        exact (mem_filter.mp h2).2 he
      rcases e with ⟨a, b⟩ | ⟨a, b⟩
      · have := hH a b
        rw [show g (a, b, false) = false from h0] at this
        simpa [boxU, boxV] using this.symm
      · have := hV a b
        rw [show g (a, b, true) = false from h0] at this
        simpa [boxU, boxV] using this.symm
    rintro p q ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hpq
    · exact key e hpq
    · exact (key e hpq.symm).symm
  have hoff : ∀ e, dA (ind A) e = false → g e = false := fun e he => by
    by_contra h1
    have := hg e (by simpa using h1)
    rw [he] at this; cases this
  have hcol : ∀ x, x = 0 ∨ n ≤ x → ∀ y, pot g x y = false := by
    intro x hx y
    induction y with
    | zero => rfl
    | succ y ih =>
      have : g (x, y, true) = false := hoff _ (by
        simp only [dA]; rw [ind_eq_false hA (by omega), ind_eq_false hA (by omega)]; rfl)
      simp [pot, ih, this]
  have htop : ∀ x, pot g x n = false := by
    intro x
    induction x with
    | zero => exact hcol 0 (.inl rfl) n
    | succ x ih =>
      have h1 : g (x, n, false) = false := hoff _ (by
        simp only [dA]; rw [ind_eq_false hA (by omega), ind_eq_false hA (by omega)]; rfl)
      have := hH x n
      rw [h1, ih] at this
      simpa using this.symm
  have hB : ∀ b ∈ boxB n, pot g b.1 b.2 = false := by
    intro b hb
    rcases (mem_filter.mp hb).2 with h1 | h1 | h1 | h1
    · exact hcol _ (.inl (by simp [h1])) _
    · exact hcol _ (.inr (by simp [h1])) _
    · rw [h1]; rfl
    · rw [h1]; exact htop _
  have hout : ∀ p, p ∉ A → pot g p.1 p.2 = false := by
    intro p hpA
    obtain ⟨b, hb, path⟩ := h.compl p hpA
    induction path using ReflTransGen.head_induction_on with
    | refl => exact hB b hb
    | head h1 _ ih => rw [hstep _ _ h1.1 (iff_of_false hpA h1.2)]; exact ih h1.2
  have hin : ∀ p, p ∈ A → pot g p.1 p.2 = pot g o.1 o.2 := by
    intro p hpA
    have path := h.conn p hpA
    induction path using ReflTransGen.head_induction_on with
    | refl => rfl
    | head h1 _ ih => rw [hstep _ _ h1.1 (iff_of_true hpA h1.2)]; exact ih h1.2
  -- hence `g` is the same on all edges of the cut
  have hall : ∀ e ∈ cutE A, g e = pot g o.1 o.2 := by
    intro e he
    obtain ⟨e', h', rfl⟩ := mem_map.mp he
    have h' := (mem_filter.mp h').2
    have hval : g (toEdge e') = (pot g (boxU n e').1 (boxU n e').2 ^^
        pot g (boxV n e').1 (boxV n e').2) := by
      rcases e' with ⟨a, b⟩ | ⟨a, b⟩
      · exact hH a b
      · exact hV a b
    change g (toEdge e') = _
    rw [hval]
    by_cases h1 : boxU n e' ∈ A
    · have h2 : boxV n e' ∉ A := fun h2 => h' (iff_of_true h1 h2)
      rw [hin _ h1, hout _ h2, Bool.xor_false]
    · have h2 : boxV n e' ∈ A := by by_contra h2; exact h' (iff_of_false h1 h2)
      rw [hin _ h2, hout _ h1, Bool.false_xor]
  obtain ⟨t, ht⟩ := hne
  have ho : pot g o.1 o.2 = true := by rw [← hall t (hT ht)]; exact (hgT t).mpr ht
  exact hTS (hT.antisymm fun e he => (hgT e).mp ((hall e he).trans ho))

/-- A region that meets a segment and then not has an edge of its cut there. -/
theorem exists_change (f : ℕ → Bool) (x : ℕ) : ∀ d, f x = true → f (x + d) = false →
    ∃ k < d, (∀ i ≤ k, f (x + i) = true) ∧ f (x + k + 1) = false := by
  intro d
  induction d with
  | zero => intro h1 h2; simp [h1] at h2
  | succ d ih =>
    intro h1 h2
    by_cases h : ∀ i ≤ d, f (x + i) = true
    · exact ⟨d, by omega, h, h2⟩
    · push Not at h
      classical
      have hex : ∃ i, f (x + i) = false := by obtain ⟨i, _, hi⟩ := h; exact ⟨i, by simpa using hi⟩
      have h3 := Nat.find_spec hex
      obtain ⟨i, hi, hi'⟩ := h
      have h4 : Nat.find hex ≤ i := Nat.find_min' hex (by simpa using hi')
      have h5 : Nat.find hex ≠ 0 := fun h0 => by rw [h0] at h3; simp [h1] at h3
      refine ⟨Nat.find hex - 1, by omega, fun j hj => ?_, ?_⟩
      · simpa using Nat.find_min hex (show j < Nat.find hex by omega)
      · rw [show x + (Nat.find hex - 1) + 1 = x + Nat.find hex by omega]; exact h3

/-- One of the first `|∂A|` edges to the right of `o` is in the cut. -/
theorem exists_start (h : IsContourSet (boxU n) (boxV n) (boxB n) o A) :
    ∃ k < (cutE A).card, ((o.1 : ℕ) + k, (o.2 : ℕ), false) ∈ cutE A := by
  have hA := h.disj
  obtain ⟨k, -, h1, h2⟩ := exists_change (fun x => ind A x o.2) o.1 n ((ind_iff o).mpr h.mem)
    (ind_eq_false hA (by omega))
  refine ⟨k, ?_, (mem_cutE hA _).mpr (by simp only [dA]; rw [h1 k le_rfl, h2]; rfl)⟩
  -- each of the `k + 1` columns contains a vertical edge of the cut
  have hcol : ∀ i : ℕ, ∃ y, i ≤ k → ((o.1 : ℕ) + i, y, true) ∈ cutE A := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨j, -, h3, h4⟩ := exists_change (fun y => ind A (o.1 + i) y) o.2 n (h1 i hi)
        (ind_eq_false hA (by omega))
      exact ⟨o.2 + j, fun _ => (mem_cutE hA _).mpr (by
        simp only [dA]; rw [h3 j le_rfl, h4]; rfl)⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using hcol
  have := card_le_card_of_injOn (s := range (k + 1)) (t := cutE A)
    (fun i => ((o.1 : ℕ) + i, y i, true)) (fun i hi => hy i (by simpa [Nat.lt_succ_iff] using hi))
    (fun i _ j _ hij => by simpa using congrArg Prod.fst hij)
  simpa using this

/-- A set avoiding the bottom row is determined by its cut. -/
theorem cutE_injOn {A' : Finset (Site n)} (hA : ∀ b ∈ boxB n, b ∉ A) (hA' : ∀ b ∈ boxB n, b ∉ A')
    (h : cutE A = cutE A') : A = A' := by
  have key : ∀ x y, ind A x y = ind A' x y := by
    intro x y
    induction y with
    | zero => rw [ind_eq_false hA (by omega), ind_eq_false hA' (by omega)]
    | succ y ih =>
      have h1 : dA (ind A) (x, y, true) = dA (ind A') (x, y, true) := by
        rw [Bool.eq_iff_iff, ← mem_cutE hA, ← mem_cutE hA', h]
      simpa [dA, ih] using h1
  ext p
  rw [← ind_iff, ← ind_iff, key]

end Box

open Classical in
/-- **Contour counting.** The bound does not depend on the size `n` of the box. -/
theorem card_contourSets_le (n m : ℕ) (o : Site n) :
    (univ.filter fun A : Finset (Site n) => IsContourSet (boxU n) (boxV n) (boxB n) o A ∧
      (cut (boxU n) (boxV n) A).card = m).card ≤ m * 64 ^ m := by
  let F : ℕ × List.Vector (Bool × Fin 4) (2 * (m - 1)) → Finset Edge := fun q =>
    cover nb ((o.1 : ℕ) + q.1, (o.2 : ℕ), false) q.2.toList
  calc _ ≤ ((range m ×ˢ univ).image F).card := by
        refine card_le_card_of_injOn cutE ?_ ?_
        · intro A hA
          obtain ⟨hc, hm⟩ := (mem_filter.mp hA).2
          rw [← card_cutE] at hm
          obtain ⟨k, hk, hs⟩ := exists_start hc
          obtain ⟨c, h1, h2⟩ := exists_cover hs (cut_unsplittable hc)
          rw [hm] at hk h1
          exact mem_image.mpr ⟨(k, ⟨c, h1⟩), mem_product.mpr ⟨mem_range.mpr hk, mem_univ _⟩, h2⟩
        · intro A hA A' hA' h
          exact cutE_injOn (mem_filter.mp hA).2.1.disj (mem_filter.mp hA').2.1.disj h
    _ ≤ (range m ×ˢ (univ : Finset (List.Vector (Bool × Fin 4) (2 * (m - 1))))).card :=
        card_image_le
    _ = m * 64 ^ (m - 1) := by
        rw [card_product, card_range, card_univ, card_vector]
        simp [pow_mul]
    _ ≤ m * 64 ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

end PhysChem.Peierls
