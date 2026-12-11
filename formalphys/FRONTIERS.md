# FormalPhys: unified framework and frontier map

## 1. What "constructing all of physics" can and cannot mean

A Lean proof establishes that a conclusion follows from a model's definitions and assumptions. It cannot establish:

- **that a model describes nature.** That is settled by experiment, not proof.
- **open mathematical problems.** Examples are Navier–Stokes regularity and the Yang–Mills mass gap. No proof is known; a formal system cannot supply one.
- **theories that don't exist yet.** No mathematically complete theory of quantum gravity has been formulated.

So the achievable target is a single, checked foundation that existing theories plug into, together with an honest map of each frontier.

## 2. The unifying layer (`FormalPhys/Foundation.lean`)

All theories in the library share one structure, `Theory T`:

- a state space `S`;
- a time monoid `T`: `ℕ` for numerical schemes and simulators, `ℝ` for continuous laws;
- a flow `φ` with `φ 0 = id` and `φ (t+u) = φ t ∘ φ u`.

Proved once, for every theory:

| Concept | Theorem(s) |
|---|---|
| Conservation laws, closed under functions, pairs, sums | `Conserved`, `conserved_comp`, `conserved_pair`, `conserved_add` |
| Symmetries, closed under composition; time evolution itself is a symmetry | `Symmetry`, `symmetry_comp`, `flow_symmetry` |
| Symmetries transport conservation laws and map orbits to orbits | `conserved_of_symmetry`, `symmetry_orbit` |
| Morphisms between theories (exact simulation, change of variables), forming a category | `Hom`, `Hom.id`, `Hom.comp`, `Hom.comp_assoc` |
| Conservation laws pull back along morphisms | `Hom.pullback` |
| Coupling: product theory; conserved quantities add (total energy) | `prod`, `fst`, `snd`, `prod_conserved_add` |
| Discrete theories: one-step invariance ⇒ conservation; one-step decrease ⇒ Lyapunov; one-step commutation ⇒ symmetry | `ofStep`, `ofStep_conserved`, `ofStep_lyapunov`, `ofStep_symmetry` |

These domains are instances of the one structure:

| Domain | Instance and theorem |
|---|---|
| Symplectic integration | modified energy conserved, `symplectic_theory_conserves`; parity symmetry, `symplectic_parity` |
| Heat diffusion (periodic) | total heat conserved, `heat_theory_conserves`; translation symmetry, `heat_translation` |
| Numerical decay | `\|y\|` is a Lyapunov function, `decay_theory_dissipates` |
| Free motion (continuous time) | momentum conserved; translation symmetry; Galilean boost law (`free_*`) |
| Quantum evolution (continuous time) | probability conserved, `quantum_probability_conserved`; U(1) phase symmetry, `quantum_phase_symmetry` |
| Coupled system | two oscillators conserve total modified energy, `two_oscillators_conserve` |

The other modules feed this layer:

- **Theorem-level results:** `Lagrangian.lean` (Noether energy for any Lagrangian, conservation of any Hamiltonian), `Hilbert.lean` (spectral facts, uncertainty, Born rule), `Riemann.lean`/`Einstein.lean` (curvature from the metric; 4-D Ricci-flatness of Schwarzschild), and the domain modules.
- **Dimensional consistency:** `Units.lean` (dimension-typed quantities).
- **Mechanism composition:** `Mechanism.lean` (FormalGen's category of laws).

## 3. Frontier map

The columns are:

- **In FormalPhys**: what is proved here.
- **Formalizable next**: bounded work that is mathematically settled, with reference proofs to follow.
- **Open in physics or mathematics**: not provable by anyone today.

| Area | In FormalPhys | Formalizable next | Open in physics / mathematics |
|---|---|---|---|
| Classical mechanics | Newtonian laws, oscillators, central forces, Noether energy, Hamiltonian conservation, Kepler, discrete Liouville theorem (area preservation for any separable Hamiltonian), Noether for rotational symmetry and for every one-parameter linear symmetry group on any normed configuration space, Laplace–Runge–Lenz conservation, linear Hamiltonian flows preserve the symplectic form, Hamiltonian vector fields of any `C²` Hamiltonian are divergence-free, Liouville's Jacobian formula `(det Φ)' = tr A · det Φ` and volume preservation for any traceless variational equation | higher-order (`Cᵏ`) smooth dependence (determinism, Lipschitz dependence, the variational equation, and Fréchet differentiability of flows in the initial point on any normed space, with derivative the operator solution of the variational equation, `SmoothDependence.lean` and `SmoothDependenceND.lean`, are proved), the general Arnold–Liouville theorem (action–angle variables, involution of the actions and the invariant tori are proved for oscillators in `ActionAngle.lean`) | KAM persistence is formalizable but very large; long-time stability of the solar system |
| Numerical physics | Euler/symplectic energy laws, FTCS stability and instability, verified runners, convergence of forward Euler to the exact solution, Lax-type bound (consistency + stability ⇒ first-order convergence) for scalar one-step schemes, ℓ² energy stability of FTCS, round-off bound for recursive summation in the standard floating-point model, the operator-norm Lax equivalence theorem on Banach spaces (stability + consistency ⇒ convergence; convergence ⇒ stability by Banach–Steinhaus); the standard floating-point model derived from round-to-nearest in a `p`-bit format, and Sterbenz's exact-subtraction lemma (`FloatRound.lean`) | the full IEEE 754 operation semantics (overflow, signed zeros, flags, and all operations bit-exact; the encodings with subnormals, gradual underflow and bit-pattern order are proved in `IEEEBits.lean`, and ties-to-even rounding with NaN/infinity semantics for addition in `IEEERound.lean`), Sobolev-norm stability of variable-coefficient and nonlinear schemes (FTCS heat is proved stable in every discrete `Hᵏ` norm in `HeatSobolev.lean`; max-norm stability, order preservation and conservation of variable-coefficient and nonlinear diffusion schemes in `VariableScheme.lean`) | — |
| Continuum mechanics and fluids | beams, bilayer actuator, Poiseuille, Couette, Taylor–Green, Burgers (Cole–Hopf), energy dissipation for the continuous heat equation and energy conservation for the wave equation (classical solutions, Dirichlet ends) | constructing the Sobolev space `H¹₀` as a Hilbert space (abstract Lax–Milgram, stability, Galerkin/Céa and Dirichlet's principle are proved in `LaxMilgram.lean`; `C¹` weak solutions of the 1-D Dirichlet problem in `WeakDirichlet.lean`) | **Navier–Stokes existence and smoothness (Millennium Prize)**; turbulence has no derived theory |
| Thermodynamics and statistical mechanics | Carnot bounds, isothermal work and entropy, Boltzmann normalization, two-level system, Ising model on any finite graph (spin-flip symmetry, no spontaneous magnetization in finite volume), exact 1-D Ising chain (no phase transition), Gibbs variational principle (equilibrium minimizes free energy), Shannon subadditivity | the geometric contour lemma of the Peierls argument (the walk count `4·3ⁿ`, the contour sum and the low-temperature bound are proved) | the second law from microscopic dynamics (ergodicity); 3-D Ising critical exponents |
| Electromagnetism | Coulomb sign, 1-D and 3-D vacuum plane waves, Poynting conservation, `Δ(1/r) = 0` away from the source, gauge invariance of `F = dA` and the Bianchi identity in any dimension, multipoles of every order `l` are harmonic (Legendre's equation for all `l`) | the coordinate-free formulation with differential forms on manifolds (flat-space Hodge duality and invariants, and the curved-spacetime inhomogeneous equations with covariant charge conservation in coordinates, `MaxwellCurved.lean`, are proved) | radiation reaction of point charges (Abraham–Lorentz pathologies) |
| Special relativity | interval invariance, velocity addition, E²−p²=m², time dilation; 1+1-D Lorentz group (metric preservation, rapidity addition, homomorphism from (ℝ,+)); 3+1-D Lorentz group (closure, inverses, boosts and rotations, invariant mass); collision thresholds (antiproton at `E ≥ 7m`) | the spinning induced representations and the invariant measure `d³p/ω` on the 3-D mass hyperboloid (the `1+1`-D invariant measure `dp/ω`, `LorentzMeasure.lean`, the little groups, `O(3)` for massive momenta and the `E(2)` of null rotations and `z`-rotations for light-like ones, in `LittleGroup.lean`, and the spin-0 momentum-space representation with its group law, unitarity and mass-shell invariance in `Poincare.lean`, are proved) | — |
| General relativity | Schwarzschild horizon, redshift, photon sphere; curvature from the metric (2-D); Schwarzschild solves the 4-D vacuum Einstein equations, with all 16 Ricci components computed from the general formulas (`Einstein.lean`); Kerr horizon, ergosphere and irreducible-mass structure; Schwarzschild geodesics with the ISCO at r = 6M; the geodesic equation from the free-particle Lagrangian for any metric | Kerr Ricci-flatness (checked by computer algebra in `tools/kerr_ricci_check.py`; the Lean proof is blocked by elaboration cost of the ~150 rational table entries and needs a reflective polynomial-identity checker), Penrose singularity theorem: its analytic focusing core (Raychaudhuri bound ⇒ conjugate point within `c/(−θ₀)`) is proved in `Focusing.lean`; the global Lorentzian causality part (achronal boundaries, compactness of causal curves) remains | weak and strong cosmic censorship; Kerr nonlinear stability is only recently proved (very long) |
| Quantum mechanics | Hilbert-space spectral facts, Robertson uncertainty, Born rule, unitarity, Pauli algebra, box and oscillator eigenstates, hydrogen Bohr spectrum (`l = n−1` for every `n`, plus 2s), Rydberg formula, CCR (no finite-dimensional representation; Fock-space ladder operators), Bell–CHSH inequality and its quantum violation, Tsirelson's bound, unitary groups generated by bounded Hamiltonians (Stone, one direction) with energy conservation, full hydrogen spectrum (every `n`, every `l < n`), spin-½ and spin-1 representations ; the spin–orbit `L·S` spectrum of fine-structure doublets | the converse of Stone's theorem for strongly continuous groups (unbounded generators) and the spectral theorem for unbounded self-adjoint operators (the norm-differentiable converse `V(t) = exp(−itH)` is proved in `StoneConverse.lean`; Wielandt–Wintner, i.e. the CCR force unboundedness, and the spectral facts for symmetric unbounded operators are proved; the Dirac–Coulomb levels are now proved for every radial quantum number in `DiracGeneral.lean`) | the measurement problem, which is a question of interpretation, not a theorem |
| Quantum information | no-cloning theorem (linear and unitarity forms); teleportation for all four Bell outcomes; classical subadditivity and strong subadditivity (equivalently, SSA for commuting states) | quantum strong subadditivity for non-commuting states (Lieb's concavity theorem) and the von Neumann entanglement entropy (commuting SSA, and equality of all integer Rényi entropies of pure-state halves with `S₂ ≤ log m`, `EntanglementRenyi.lean`, are proved) | quantum advantage separations (complexity theory) |
| Quantum field theory | free Klein–Gordon mass shell, U(1) phase symmetry, Dirac–Clifford algebra and `p̸² = p²`, Fock-space ladder operators and coherent states, multi-mode free-field Fock algebra (creation operators add quanta `ωⱼ`, particle states) | the Wightman axioms and 2-D constructive models (the infinite-mode Fock space with its CCR, vacuum, number operators and `ℓ²` adjointness is built in `FockSpace.lean`, and fields smeared with mode functions, with the smeared CCR, c-number commutator and locality, in `SmearedFields.lean`; fields as distributions over spacetime test functions are not) | **Yang–Mills existence and mass gap (Millennium Prize)**; construction of interacting 4-D QFT |
| Standard Model | anomaly cancellation for one generation, and its converse: cancellation forces the hypercharges (charge quantization, neutral atoms); one-loop running couplings (asymptotic freedom, Landau pole, `Λ` transmutation); Yukawa structure (the Higgs hypercharge is forced, one doublet gives every mass, the couplings scale with mass), a unitary CKM matrix and Kobayashi–Maskawa phase counting; the colour SU(3) fundamental, adjoint, sextet, antitriplet and decuplet representations (`C = 4/3, 3, 10/3, 4/3, 6`, Fierz identity) and the colour-singlet baryon | the Weyl character formula for general compact Lie groups (SU(2), and for SU(3) the character formula for every highest weight `(p, q)` with its dimension formula, `WeylSU3.lean` and `WeylSU3General.lean`, are proved), the full multi-coupling Standard-Model RG system (one-loop gauge–Yukawa running with the Pendleton–Ross fixed ratio, `RGTwo.lean`, the exact two-loop `Λ` invariant, `RGTwoLoop.lean`, and three-loop scheme dependence with the Banks–Zaks fixed point, `RGThreeLoop.lean`, are proved) | the origin of its parameters; neutrino masses; matter–antimatter asymmetry |
| Cosmology | flat FLRW: Friedmann, continuity and acceleration equations for any `w > −1`; matter and radiation decelerate; de Sitter accelerates; particle horizon `t/(1−p)`; closed, flat and open dust universes (recollapse vs. eternal expansion); linear growth of structure (`δ ∝ a`); inflationary de Sitter mode functions with canonical normalisation and a scale-invariant superhorizon spectrum, and the slow-roll spectral tilt `n_s − 1 = 3 − 2ν` | Hankel-function modes for non-half-integer `ν` (needs Bessel functions; every half-integer `ν = n + 1/2` is proved in `HankelModes.lean`), the coupled photon–baryon–metric Boltzmann system with time-dependent opacity (acoustic peaks, Sachs–Wolfe, baryon loading, Silk damping, slow-roll `n_s`, `r` for monomial potentials, and the exact free-streaming and uniformly damped solutions of the full multipole hierarchy, `BoltzmannHierarchy.lean`, are proved) | dark matter, dark energy, inflation (empirical questions) |
| Condensed matter | Bloch's theorem and the tight-binding band on a lattice; momentum quantization on a ring; lattice Chern number is an integer; SSH chiral symmetry and gap closing at `\|v\| = \|w\|`; SSH edge states exist iff `\|v\| < \|w\|` (bulk–boundary correspondence); the Qi–Wu–Zhang 2-D Chern insulator: bands `±\|d(k)\|` and gap closing exactly at `m ∈ {−2, 0, 2}`; the SSH winding number computed as a contour integral (`Winding.lean`); QWZ Chern numbers `−1, +1, 0` as the signed preimage count (degree) of `d̂`, independent of the regular value (`QWZChern.lean`) | the identification of that degree with the Brillouin-zone integral of the Berry curvature, the lattice bulk–edge correspondence for 2-D Chern insulators (the continuum chiral edge mode at a mass domain wall, `E = k_y`, is proved in `ChiralEdge.lean`) | mechanism of high-Tc superconductivity |
| Quantum gravity | — | — (no complete theory to formalize) | a consistent, tested theory of quantum gravity |

### Scale of the remaining formalizable items

Everything in the "Formalizable next" column is mathematically settled, but the items differ greatly in size:

- **Within reach of this library's methods:** none left from earlier lists. Proved since: continuous heat and wave energy laws, the Liouville Jacobian formula, the SU(3) adjoint, sextet, antitriplet and decuplet, the colour-singlet baryon, the circular Dirac levels, Yukawa structure and CKM unitarity, one-loop running, operator-norm Lax equivalence, inflationary modes and tilt, the multi-mode Fock algebra, SU(2) Weyl characters, QWZ gap closing; and, in this round, the focusing theorem, floating-point rounding and Sterbenz's lemma, IEEE 754 encodings, the SSH winding integral, QWZ Chern numbers as a degree, Dirac `n_r = 2`, baryon loading and Silk damping, slow-roll observables, gauge–Yukawa and two-loop running, half-integer Hankel modes, action–angle variables, the infinite-mode Fock space, the spin-0 Poincaré representation, weak Dirichlet solutions, curved-spacetime Maxwell, Stone's bounded converse, differentiable dependence on initial data, the Weyl formula for `Symⁿ(ℂ³)`, chiral edge modes, Rényi entanglement, and FTCS Sobolev stability.
- **Needs new infrastructure:**
  - Kerr Ricci-flatness needs a reflective checker for large polynomial identities.
  - Stone's converse for strongly continuous groups and the unbounded spectral theorem need more domain theory than Mathlib has (the bounded converse, Wielandt–Wintner and symmetric-operator spectra are proved).
  - Coordinate-free Maxwell theory needs differential forms on manifolds (curved spacetime is done in coordinates in `MaxwellCurved.lean`).
  - Quantum fields on the Fock space as operator-valued distributions need distribution theory for test functions on spacetime (the infinite-mode Fock space is built in `FockSpace.lean`; fields smeared with finitely supported mode functions, with the smeared CCR, the c-number field commutator and locality for disjoint supports, are proved in `SmearedFields.lean`).
  - The QWZ Chern numbers are computed as the degree of `d̂`; equating the degree with the Berry-curvature integral needs integration and degree theory on `T²`.
  - `Cᵏ` smooth dependence (`k ≥ 2`) needs more ODE theory: differentiability of the variational solution in the initial point. First-order (Fréchet) differentiability of flows on any normed space is proved (`SmoothDependenceND.lean`), as are determinism, Lipschitz dependence and the variational equation.
  - Weak solutions in Sobolev spaces need the Sobolev space itself as a Hilbert space; once it exists, `LaxMilgram.lean` gives existence, uniqueness, stability, Céa's lemma and Dirichlet's principle on any Hilbert space (`C¹` weak solutions of the 1-D Dirichlet problem are proved directly).
  - Full bit-exact IEEE 754 semantics (overflow, signed zeros, exception flags, every operation) needs a floating-point semantics library; the encodings with subnormals and bit-pattern order, the `p`-bit rounding model, Sterbenz's lemma, ties-to-even rounding, and NaN/infinity rules for addition are proved.
- **Research-scale formalizations (multi-month projects even for experts):** the geometric contour lemma of the Peierls argument (planar topology on ℤ²), non-commuting quantum strong subadditivity (Lieb's concavity), the global causal-structure half of the Penrose singularity theorem (the focusing half is proved in `Focusing.lean`), the general Arnold–Liouville theorem and KAM, the Wightman axioms and 2-D constructive QFT, and Wigner's classification.

## 4. How a new area joins the framework

1. Define its states and dynamics, and give a `Theory` (discrete via `ofStep`, or continuous with a proved flow law).
2. Prove its conservation laws, symmetries and Lyapunov functions. The general theorems then apply automatically: pullback, coupling, transport by symmetry.
3. Connect it to existing theories with `Hom`s (e.g. a scheme that exactly simulates a continuous law).
4. Add simulations that run the same step functions; `Audit.lean` checks the axioms of every new theorem automatically.
