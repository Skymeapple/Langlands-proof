/-
FormalGen's compositional architecture, stated once inside Lean.

FormalGen formalizes a mechanism as typed objects (state spaces with an admissible
domain) and maps between them, and asks Lean to check per certificate that each map
preserves the domains and that the chain composes. Here those notions are a Mathlib
category: a morphism *is* a map paired with its domain-preservation proof, so every
composite is admissible by construction, and associativity and identities are
theorems rather than per-certificate obligations. Because statements are types, a
proof repair cannot alter what is proved (the `variable`/`include` problem of the audit
does not arise).
-/
import Mathlib

namespace FormalPhys

/-- A physical object: a state space with its admissible domain. -/
structure Obj where
  carrier : Type
  valid : carrier → Prop

/-- A law: a map between objects that sends admissible states to admissible states. -/
@[ext] structure Law (A B : Obj) where
  map : A.carrier → B.carrier
  preserves : ∀ x, A.valid x → B.valid (map x)

namespace Law

def id (A : Obj) : Law A A := ⟨fun x => x, fun _ h => h⟩

/-- Composition: first `f`, then `g`. -/
def comp {A B C : Obj} (f : Law A B) (g : Law B C) : Law A C :=
  ⟨fun x => g.map (f.map x), fun x h => g.preserves _ (f.preserves x h)⟩

/-- Run a law on an admissible state; the result comes with its admissibility. -/
def run {A B : Obj} (f : Law A B) (x : {x // A.valid x}) : {y // B.valid y} :=
  ⟨f.map x.1, f.preserves x.1 x.2⟩

theorem comp_assoc {A B C D : Obj} (f : Law A B) (g : Law B C) (h : Law C D) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

theorem id_comp {A B : Obj} (f : Law A B) : (id A).comp f = f := rfl
theorem comp_id {A B : Obj} (f : Law A B) : f.comp (id B) = f := rfl

theorem run_comp {A B C : Obj} (f : Law A B) (g : Law B C) (x : {x // A.valid x}) :
    (f.comp g).run x = g.run (f.run x) := rfl

end Law

open CategoryTheory

/-- Mechanisms form a category, as in FormalGen's `Static` library. -/
instance : Category Obj where
  Hom := Law
  id := Law.id
  comp := Law.comp

/-- Two mechanisms can be connected only through a shared object: the connection
screen of FormalGen is the existence of a law between their interface objects. -/
def Connectable (A B : Obj) : Prop := Nonempty (Law A B)

theorem connectable_trans {A B C : Obj} : Connectable A B → Connectable B C → Connectable A C
  | ⟨f⟩, ⟨g⟩ => ⟨f.comp g⟩

/-- Parallel composition (FormalGen's product fibers): run two laws side by side. -/
def Obj.prod (A B : Obj) : Obj := ⟨A.carrier × B.carrier, fun p => A.valid p.1 ∧ B.valid p.2⟩

def Law.prod {A B C D : Obj} (f : Law A C) (g : Law B D) : Law (A.prod B) (C.prod D) :=
  ⟨fun p => (f.map p.1, g.map p.2), fun p h => ⟨f.preserves _ h.1, g.preserves _ h.2⟩⟩

end FormalPhys
