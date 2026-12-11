/-
Running the verified schemes.

The step functions proved correct in `Integrators.lean` and `Heat.lean` are executed
here unchanged: over `Float` for speed and over `ℚ` exactly. The `#eval` output is the
simulation; the theorems say what it must show.

Grid states are stored as arrays, one fresh array per step, and
`Grid.run_eq_iterate` proves the array runner computes exactly the iterates the
theorems are about.
-/
import FormalPhys.Integrators
import FormalPhys.Heat

namespace FormalPhys

/-! ## Grid iteration on arrays -/

/-- A grid state stored as an array of known size. -/
abbrev Grid (n : ℕ) (α : Type) := {a : Array α // a.size = n}

/-- Read a stored grid as a function on cells. -/
def Grid.get {n : ℕ} {α : Type} (a : Grid n α) : Fin n → α :=
  fun i => a.1[i.val]'(by rw [a.2]; exact i.isLt)

def Grid.ofFn {n : ℕ} {α : Type} (f : Fin n → α) : Grid n α := ⟨Array.ofFn f, Array.size_ofFn f⟩

theorem Grid.get_ofFn {n : ℕ} {α : Type} (f : Fin n → α) : (Grid.ofFn f).get = f := by
  funext i; simp [Grid.get, Grid.ofFn]

/-- One step evaluated into a fresh array, so every cell is computed exactly once. -/
def Grid.step {n : ℕ} {α : Type} (step : (Fin n → α) → (Fin n → α)) (a : Grid n α) : Grid n α :=
  Grid.ofFn (step a.get)

/-- The array runner computes exactly the iterates the theorems are about. -/
theorem Grid.run_eq_iterate {n : ℕ} {α : Type} (step : (Fin n → α) → (Fin n → α)) (k : ℕ)
    (a : Grid n α) : ((Grid.step step)^[k] a).get = step^[k] a.get := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, Grid.step, Grid.get_ofFn]

/-! ## Oscillator: explicit vs symplectic Euler (ω = 1, h = 0.1, 1000 steps) -/

def s0F : State Float := ⟨1, 0⟩

/- Energy after 1000 explicit Euler steps: theory says (1 + 0.01)^1000 ≈ 20959. -/
#eval energy (1 : Float) ((eulerStep (0.1 : Float) 1)^[1000] s0F)
#eval (1.01 : Float) ^ (1000 : Float)

/- Energy after 1000 symplectic steps: stays within [0.95, 1.06], as
`symplectic_bounded` guarantees (Ẽ₀ = 1, bound 1/(1 − 0.05)). -/
#eval energy (1 : Float) ((symplecticStep (0.1 : Float) 1)^[1000] s0F)
#eval ((List.range 1000).foldl (fun (acc : State Float × Float × Float) _ =>
    let s := symplecticStep (0.1 : Float) 1 acc.1
    let e := energy (1 : Float) s
    (s, min acc.2.1 e, max acc.2.2 e)) (s0F, 1, 1)).2

/-- Exact rational run: the modified energy is identical after 200 steps. -/
def s0Q : State ℚ := ⟨1, 0⟩
#eval modEnergy (1/10 : ℚ) 1 ((symplecticStep (1/10 : ℚ) 1)^[200] s0Q) == modEnergy (1/10 : ℚ) 1 s0Q

/-! ## Heat: 32-cell periodic rod, a hot spot, 500 steps -/

def hot : Fin 32 → Float := fun i => if i.val = 16 then 1 else 0

def heatF (r : Float) : (Fin 32 → Float) → (Fin 32 → Float) := heatStep (ι := Fin 32) r

def stats (u : Fin 32 → Float) : Float × Float × Float :=
  let l := List.ofFn u
  (l.foldl min 1e9, l.foldl max (-1e9), l.foldl (· + ·) 0)

/- r = 0.4: (min, max, total) stays in [0, 1] with total 1 (maximum principle and
conservation). -/
#eval stats ((Grid.step (heatF 0.4))^[500] (Grid.ofFn hot)).get
/- r = 0.6: the checkerboard mode grows by |1 − 4r| = 1.4 per step and the solution
leaves [0, 1], as `heat_unstable` predicts. -/
#eval stats ((Grid.step (heatF 0.6))^[500] (Grid.ofFn hot)).get

/- Relativistic velocity addition over ℚ (c = 1): boosting by 0.9c twenty times
stays strictly below light speed, as `velocity_addition_subluminal` proves. -/
def relAdd (u v : ℚ) : ℚ := (u + v) / (1 + u * v)
#eval let w := (relAdd (9/10))^[20] 0; (decide (w < 1), decide (1 - w < 1/10^20), (1 - w).num, (1 - w).den.log2)

/- Lorentz boost over ℚ with β = 3/5, γ = 5/4 (γ²(1−β²) = 1): the interval t² − x² of
an event is preserved exactly, as `lorentz_interval` proves. -/
#eval let (g, b, t, x) := ((5/4 : ℚ), (3/5 : ℚ), (7 : ℚ), (2 : ℚ));
  ((g * (t - b * x))^2 - (g * (x - b * t))^2, t^2 - x^2)

/- Kepler's third law over ℚ (G M = 1): for circular orbits with v² = 1/r, the ratio
T²/r³ (with T/(2π) = r/v) is the same at every radius, as `kepler_third_law` proves. -/
#eval [1, 4, 9, 25].map fun (r : ℚ) => let v := 1 / r.sqrt; (r / v) ^ 2 / r ^ 3

/- Taylor–Green vortex (ρ = 1, ν = 0.1): the Navier–Stokes x-momentum residual, using the
partial derivatives proved in `Fluids.lean`, at sample points (expected: round-off only). -/
def tgResidual (ν x y t : Float) : Float :=
  let F := Float.exp (-2 * ν * t)
  let u := Float.sin x * Float.cos y * F
  let v := -(Float.cos x * Float.sin y) * F
  let ut := -2 * ν * u
  let ux := Float.cos x * Float.cos y * F
  let uy := -(Float.sin x * Float.sin y) * F
  let px := -(1 / 2) * Float.sin (2 * x) * F ^ 2
  (ut + u * ux + v * uy) - (-px + ν * (-u - u))
#eval [(0.3, 1.1, 0.5), (2.0, -0.7, 3.0), (5.5, 4.2, 10.0)].map
  fun (x, y, t) => tgResidual 0.1 x y t

/- Convergence of forward Euler for y' = −y on [0, 1] (`euler_converges`): the error
|(1 − 1/n)ⁿ − e⁻¹| for n = 10, 100, 1000, 10000 shrinks by about 10× per 10× steps
(first order). -/
#eval [10, 100, 1000, 10000].map fun (n : Nat) =>
  Float.abs ((decayStep (1.0 / n.toFloat) 1.0)^[n] 1.0 - Float.exp (-1.0))

/- Hydrogen lines from the proved Bohr levels Eₙ = −1/(2n²) hartree (`bohr_level`,
`rydberg`), with 1 hartree = 27.211386 eV and hc = 1239.84198 eV·nm:
Lyman-α (2→1) and Balmer-α (3→2) wavelengths in nm (observed: 121.6, 656.3; the small
offset is the reduced-mass correction, not modelled). -/
#eval [(2.0, 1.0), (3.0, 2.0)].map fun (n, k) =>
  1239.84198 / (27.211386 * 0.5 * (1 / (k * k) - 1 / (n * n)))

end FormalPhys
