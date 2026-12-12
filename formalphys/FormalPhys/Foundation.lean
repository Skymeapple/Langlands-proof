import Mathlib
import FormalPhys.Integrators
import FormalPhys.Heat

/-!
# A unified foundation: physical theories as dynamical systems

Every theory in FormalPhys has the same shape:

* a **state space** `S`,
* a **time** monoid `T` (`ℕ` for simulators and discrete schemes, `ℝ` for continuous laws),
* a **flow** `φ : T → S → S` with `φ 0 = id` and `φ (t + u) = φ t ∘ φ u`.

On top of this one structure we prove, once and for all:

* conservation laws, and that one-step invariance suffices for discrete theories;
* symmetries, and that symmetries map conserved quantities to conserved quantities;
* dissipation (Lyapunov functions);
* coupling of two theories (product), with additivity of conserved quantities;
* morphisms between theories (refinement / exact simulation), which pull conserved
  quantities back and compose.

The domains elsewhere in the library are then instances: symplectic integration,
periodic heat diffusion, numerical decay, free motion with Galilean symmetry,
and quantum phase evolution with probability conservation.
-/

namespace FormalPhys.Foundation

/-- A physical theory: states, time, and a flow satisfying the composition law. -/
structure Theory (T : Type) [AddMonoid T] where
  S : Type
  flow : T → S → S
  flow_zero : ∀ s, flow 0 s = s
  flow_add : ∀ t u s, flow (t + u) s = flow t (flow u s)

namespace Theory

variable {T : Type} [AddMonoid T]

/-! ## Conservation laws -/

/-- `Q` is conserved: constant along every trajectory. -/
def Conserved (P : Theory T) {α : Type} (Q : P.S → α) : Prop :=
  ∀ t s, Q (P.flow t s) = Q s

theorem conserved_comp (P : Theory T) {α β : Type} {Q : P.S → α} (h : P.Conserved Q)
    (f : α → β) : P.Conserved (f ∘ Q) := fun t s => by simp [h t s]

theorem conserved_pair (P : Theory T) {α β : Type} {Q : P.S → α} {R : P.S → β}
    (hQ : P.Conserved Q) (hR : P.Conserved R) : P.Conserved (fun s => (Q s, R s)) :=
  fun t s => by simp [hQ t s, hR t s]

/-- Sums of conserved quantities are conserved. -/
theorem conserved_add (P : Theory T) {α : Type} [Add α] {Q R : P.S → α}
    (hQ : P.Conserved Q) (hR : P.Conserved R) : P.Conserved (fun s => Q s + R s) :=
  fun t s => by simp [hQ t s, hR t s]

/-! ## Symmetries -/

/-- `g` is a symmetry: it commutes with the flow. -/
def Symmetry (P : Theory T) (g : P.S → P.S) : Prop := ∀ t s, P.flow t (g s) = g (P.flow t s)

theorem symmetry_comp (P : Theory T) {g h : P.S → P.S} (hg : P.Symmetry g)
    (hh : P.Symmetry h) : P.Symmetry (g ∘ h) := fun t s => by simp [hh t s, hg t]

/-- The flow at any time is itself a symmetry when time is commutative. -/
theorem flow_symmetry {T : Type} [AddCommMonoid T] (P : Theory T) (u : T) :
    P.Symmetry (P.flow u) := fun t s => by rw [← P.flow_add, ← P.flow_add, add_comm]

/-- A symmetry transports conserved quantities: if `Q` is conserved and `g` is a
symmetry, `Q ∘ g` is conserved. -/
theorem conserved_of_symmetry (P : Theory T) {α : Type} {Q : P.S → α} {g : P.S → P.S}
    (hQ : P.Conserved Q) (hg : P.Symmetry g) : P.Conserved (Q ∘ g) :=
  fun t s => by
    show Q (g (P.flow t s)) = Q (g s)
    rw [← hg t s]; exact hQ t (g s)

/-- Symmetries map trajectories to trajectories: an orbit's image under `g` is the orbit
of the image. -/
theorem symmetry_orbit (P : Theory T) {g : P.S → P.S} (hg : P.Symmetry g) (s : P.S) :
    (fun t => g (P.flow t s)) = fun t => P.flow t (g s) := by
  funext t; exact (hg t s).symm

/-! ## Morphisms between theories -/

/-- A morphism `P → Q` maps states so that it intertwines the flows (exact simulation,
coarse-graining, change of variables). -/
structure Hom (P Q : Theory T) where
  map : P.S → Q.S
  comm : ∀ t s, map (P.flow t s) = Q.flow t (map s)

def Hom.id (P : Theory T) : Hom P P := ⟨fun s => s, fun _ _ => rfl⟩

def Hom.comp {P Q R : Theory T} (g : Hom Q R) (f : Hom P Q) : Hom P R :=
  ⟨g.map ∘ f.map, fun t s => by simp [f.comm, g.comm]⟩

theorem Hom.comp_assoc {P Q R W : Theory T} (h : Hom R W) (g : Hom Q R) (f : Hom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Conserved quantities pull back along morphisms. -/
theorem Hom.pullback {P Q : Theory T} (f : Hom P Q) {α : Type} {C : Q.S → α}
    (hC : Q.Conserved C) : P.Conserved (C ∘ f.map) :=
  fun t s => by simp [f.comm t s, hC t (f.map s)]

/-! ## Coupling -/

/-- Uncoupled composite of two theories sharing a clock. -/
def prod (P Q : Theory T) : Theory T where
  S := P.S × Q.S
  flow t z := (P.flow t z.1, Q.flow t z.2)
  flow_zero z := by simp [P.flow_zero, Q.flow_zero]
  flow_add t u z := by simp [P.flow_add, Q.flow_add]

def fst (P Q : Theory T) : Hom (prod P Q) P := ⟨Prod.fst, fun _ _ => rfl⟩
def snd (P Q : Theory T) : Hom (prod P Q) Q := ⟨Prod.snd, fun _ _ => rfl⟩

/-- Additivity: conserved quantities of the parts add up to a conserved quantity of the
composite (e.g. total energy). -/
theorem prod_conserved_add (P Q : Theory T) {α : Type} [Add α] {A : P.S → α} {B : Q.S → α}
    (hA : P.Conserved A) (hB : Q.Conserved B) :
    (prod P Q).Conserved (fun z => A z.1 + B z.2) :=
  (prod P Q).conserved_add ((fst P Q).pullback hA) ((snd P Q).pullback hB)

end Theory

/-! ## Discrete theories (simulators and numerical schemes) -/

/-- The theory generated by a one-step update rule. -/
abbrev ofStep {S : Type} (step : S → S) : Theory ℕ where
  S := S
  flow n := step^[n]
  flow_zero _ := rfl
  flow_add t u s := by simp [Function.iterate_add_apply]

/-- **One-step invariance suffices**: a quantity invariant under a single step is
conserved by the whole discrete theory. -/
theorem ofStep_conserved {S α : Type} (step : S → S) (Q : S → α)
    (h : ∀ s, Q (step s) = Q s) : (ofStep step).Conserved Q := by
  intro n s
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [ofStep, Function.iterate_succ_apply] at ih ⊢; rw [ih, h]

/-- **Dissipation**: a quantity that never increases in one step never increases. -/
theorem ofStep_lyapunov {S : Type} (step : S → S) (V : S → ℝ) (h : ∀ s, V (step s) ≤ V s)
    (n : ℕ) (s : S) : V ((ofStep step).flow n s) ≤ V s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [ofStep, Function.iterate_succ_apply] at ih ⊢
    exact (ih (step s)).trans (h s)

/-- A map commuting with a single step is a symmetry of the discrete theory. -/
theorem ofStep_symmetry {S : Type} (step : S → S) (g : S → S)
    (h : ∀ s, step (g s) = g (step s)) : (ofStep step).Symmetry g := by
  intro n s
  exact (Function.Commute.iterate_left (fun s => h s) n s)

/-! ## Instances: the library's domains in the unified framework -/

/-- Symplectic Euler for the oscillator: a discrete theory conserving the modified energy. -/
theorem symplectic_theory_conserves (h w2 : ℝ) :
    (ofStep (symplecticStep h w2)).Conserved (modEnergy h w2) :=
  ofStep_conserved _ _ (symplectic_invariant h w2)

/-- Reflection `(x, v) ↦ (−x, −v)` is a symmetry of symplectic Euler. -/
theorem symplectic_parity (h w2 : ℝ) :
    (ofStep (symplecticStep h w2)).Symmetry (fun s => ⟨-s.x, -s.v⟩) :=
  ofStep_symmetry _ _ (fun s => by simp only [symplecticStep]; congr 1 <;> ring)

/-- Periodic heat diffusion: total heat is a conservation law. -/
theorem heat_theory_conserves (n : ℕ) [NeZero n] (r : ℝ) :
    (ofStep (fun u : ZMod n → ℝ => heatStep r u)).Conserved (fun u => ∑ i, u i) :=
  ofStep_conserved _ _ (heat_conserved n r)

/-- Translation `u ↦ u(· + 1)` is a symmetry of periodic heat diffusion. -/
theorem heat_translation (n : ℕ) [NeZero n] (r : ℝ) :
    (ofStep (fun u : ZMod n → ℝ => heatStep r u)).Symmetry (fun u i => u (i + 1)) :=
  ofStep_symmetry _ _ (fun u => by
    funext i; simp only [heatStep]; congr 3 <;> ring_nf)

/-- Stable numerical decay: `|y|` is a Lyapunov function. -/
theorem decay_theory_dissipates (h k : ℝ) (h0 : 0 ≤ h * k) (h2 : h * k ≤ 2) (n : ℕ)
    (y : ℝ) : |(ofStep (decayStep h k)).flow n y| ≤ |y| :=
  ofStep_lyapunov _ (fun y => |y|) (fun y => by simpa using decay_stable h k y h0 h2 1) n y

/-- Free motion in one dimension: a continuous theory with time `ℝ`. -/
abbrev freeParticle : Theory ℝ where
  S := ℝ × ℝ
  flow t z := (z.1 + t * z.2, z.2)
  flow_zero z := by simp
  flow_add t u z := by simp; ring

theorem free_momentum_conserved : freeParticle.Conserved (fun z : ℝ × ℝ => z.2) :=
  fun _ _ => rfl

theorem free_translation_symmetry (a : ℝ) :
    freeParticle.Symmetry (fun z : ℝ × ℝ => (z.1 + a, z.2)) :=
  fun t z => by simp [freeParticle]; ring

/-- Galilean invariance: boosting by velocity `w` commutes with free motion up to the
time-dependent shift, i.e. the boost at time `0` is a symmetry of the flow
`(x, v) ↦ (x, v + w)` composed with translation by `t w`. -/
theorem free_galilean (w t : ℝ) (z : ℝ × ℝ) :
    freeParticle.flow t (z.1, z.2 + w) = ((freeParticle.flow t z).1 + t * w,
      (freeParticle.flow t z).2 + w) := by
  simp [freeParticle]; ring

/-- Quantum phase evolution of an energy eigenstate: continuous theory on `ℂ`. -/
noncomputable abbrev quantumPhase (E : ℝ) : Theory ℝ where
  S := ℂ
  flow t ψ := Complex.exp (-(E * t : ℝ) * Complex.I) * ψ
  flow_zero ψ := by simp
  flow_add t u ψ := by
    show Complex.exp (-((E * (t + u) : ℝ) : ℂ) * Complex.I) * ψ =
      Complex.exp (-((E * t : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((E * u : ℝ) : ℂ) * Complex.I) * ψ)
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Probability `|ψ|` is conserved by quantum evolution. -/
theorem quantum_probability_conserved (E : ℝ) :
    (quantumPhase E).Conserved (fun ψ : ℂ => Complex.abs ψ) := by
  intro t ψ
  show Complex.abs (Complex.exp (-(E * t : ℝ) * Complex.I) * ψ) = Complex.abs ψ
  rw [map_mul, Complex.abs_exp]; simp

/-- Global phase `ψ ↦ e^{iα} ψ` is a symmetry (U(1) gauge invariance). -/
theorem quantum_phase_symmetry (E α : ℝ) :
    (quantumPhase E).Symmetry (fun ψ : ℂ => Complex.exp (α * Complex.I) * ψ) := by
  intro t ψ
  show Complex.exp _ * (Complex.exp _ * ψ) = Complex.exp _ * (Complex.exp _ * ψ)
  ring

/-- A coupled system in the framework: two independent oscillators simulated by
symplectic Euler conserve their total modified energy. -/
theorem two_oscillators_conserve (h w2 w2' : ℝ) :
    (Theory.prod (ofStep (symplecticStep h w2)) (ofStep (symplecticStep h w2'))).Conserved
      (fun z => modEnergy h w2 z.1 + modEnergy h w2' z.2) :=
  Theory.prod_conserved_add _ _ (symplectic_theory_conserves h w2)
    (symplectic_theory_conserves h w2')

end FormalPhys.Foundation
