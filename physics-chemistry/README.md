# Physics and chemistry in Lean: plan and research loop

What a proof assistant can check is the step from a model to its consequences. Whether the model
describes nature is for experiment. The plan does not wait for a grand unified theory of
mathematics: what physics needs first is analysis, operator theory and probability in the library.

## Survey (31 December 2026)

Searched: Mathlib v4.37.1, and Physlib commit `cd4d4e0`. A text search can miss things, so
"nothing found" is not proof of absence.

| Topic | Found |
|---|---|
| Free quantum fields, Kato-Rellich, uncertainty relations, no-cloning, CHSH/Tsirelson | Already done by others; not repeated here |
| Turing-completeness and mean-field limits of reaction networks | Done in Ripple (arXiv 2607.13531) |
| Stability theory of reaction networks (Horn-Jackson, deficiency) | Nothing in Mathlib or Physlib; Ripple's code was not inspected |
| Master equations, Gibbs variational principle, Ising transfer matrix | Nothing found |
| Hohenberg-Kohn, Born-Oppenheimer, Hartree-Fock | Nothing found |
| Stone's theorem, Ising model, Lorentzian or symplectic manifolds in Mathlib | Nothing found |

## Plan

Horizons are set by what blocks the work, not by dates.

**Near: the mathematics exists in Mathlib.** The first nine tasks, N1 to N9, are proved, ending with the
full deficiency zero theorem (Horn, Jackson, Feinberg). N10 and N11 (trajectories) were added later.

**Mid: the theorem is classical, the library is missing a piece.**

| Task | Missing piece | Done when |
|---|---|---|
| M1 2D Ising phase transition | Proved (`PhysChem/Ising2D.lean`), through the Peierls inequality (M1a) and contour counting (M1b). The high-temperature side, magnetisation tending to 0 for β < 1/4, is in `PhysChem/IsingHigh.lean` (M1c); the critical value is not proved | Magnetisation bounded below, uniformly in volume |
| M2 Self-adjoint molecular Hamiltonian | Proved (`PhysChem/Coulomb.lean`) through M2a-M2d, on Mathlib alone; spin and antisymmetry are not included | Theorem for any finite number of electrons and nuclei |
| M3 Rayleigh-Ritz convergence | Proved (`PhysChem/RayleighRitz.lean`); no convergence rate, and spin and antisymmetry are not included | Upper bound and convergence |
| M4 Quantum to classical limit | Proved (`PhysChem/CoherentState.lean`) through M4a-M4c, without Stone's theorem. The error is a mean square distance in phase space; Egorov's theorem for general observables in operator norm is not included, and Coulomb potentials are not covered | Explicit error in hbar |
| M5 Exact density functional | Proved (`PhysChem/DensityFunctional.lean`, `PhysChem/HohenbergKohn.lean`) through M5a-M5d. Hohenberg-Kohn assumes that the ground state vanishes only on a null set, since unique continuation is not proved. Hydrogen satisfies all its hypotheses (M6f). Ground states of atoms obey the virial theorem (M5e, `PhysChem/Virial.lean`). Not covered: existence of ground states in general, which densities are representable, any practical functional | Levy-Lieb functional attains its minimum |
| M6 Certified molecular energies | Proved (`PhysChem/HydrogenIon.lean`) through M6a-M6d: every molecule has E >= -N(ΣZ)²/4; hydrogen exactly -1/4, attained by e^(-r/2) (M6f, `PhysChem/HydrogenState.lean`); helium between -1.738 and -1.15; H₂⁺ at 2 Bohr radii between -1 and -0.51, and bound; it dissociates into H + p with error at most 4/r (M6e, `PhysChem/Dissociation.lean`). Units: 1 = 2 Hartree. The intervals are rigorous but wide, the nuclei are fixed, and no molecule with two electrons has an upper bound yet | Kernel-checked interval for one small molecule |

**Long: the mathematics itself is open** (L1 to L4: global attractor conjecture, Yang-Mills mass gap,
crystallisation, error bounds for practical density functionals), or the proof is very long (L5).
L5 is split into L5a-L5h, and L5 itself is their assembly in an iterated limit: the collision law (L5a, proved,
`PhysChem/Collision.lean`), the collision operator and H-theorem (L5b, proved,
`PhysChem/HTheorem.lean`), local solutions of the Boltzmann equation
(L5c, proved, `PhysChem/BoltzmannLocal.lean`, and for periodic functions L5c1, `PhysChem/BoltzmannTorus.lean`), hard sphere dynamics (L5d, split into L5d1-L5d3 and their
assembly; a single collision, L5d1, is proved in `PhysChem/Scattering.lean`; that two
nearly simultaneous contacts are rare, L5d2, in `PhysChem/CloseContacts.lean`;
the motion on a short time step, L5d3, in `PhysChem/ShortStep.lean`; Alexander's theorem on the torus, L5d, in
`PhysChem/TorusFlow.lean` through L5d4 and L5d5), the hierarchy of marginals (L5e, split into\nL5e1-L5e5; the bounds for chaotic initial data that are uniform in the number of spheres, L5e1, are proved in\n`PhysChem/ChaoticData.lean`, the other four are open), Lanford's short-time theorem (L5f), its long-time
extension (L5g) and the Navier-Stokes limit (L5h). L5a-L5f and L5h are classical; L5g follows preprints of Deng, Hani
and Ma (arXiv 2408.07818, 2503.01800). L5g is by far the largest piece, and no date is given for it.
From L5d on everything is on the torus (R/Z)^d, as in arXiv 2503.01800: a global Maxwellian has infinite mass in
whole space. L5a and L5b contain no space variable. Not covered by L5d: diameter at least 1/2 and times t < 0.
Formalisation cannot settle L1 to L4 by itself; the useful work is precise statements and special cases.

Every task, with its dependencies, is in `tasks.json`; the machine-checked state is in `STATUS.md`.

## The loop

1. `crn-loop/run.py` enumerates every statement of a fixed grammar about reaction networks, refutes
   on 2,661 small networks (exact arithmetic), prunes statements implied by simpler survivors, and
   tests the rest on 6,000 larger random networks.
2. A survivor worth having is proved in Lean and becomes a task marked "proved".
3. `check.py` rebuilds and audits every "proved" task, searches the libraries for news on the open
   ones, and lists what can start.

Choosing survivors and writing proofs is done by an AI agent, not by these scripts.

    pip install z3-solver
    (cd crn-loop && python3 run.py)
    python3 check.py --physlib /path/to/physlib

First run: 3,704 statements, 1,761 refuted, 60 vacuous, 1,749 pruned, 134 survivors, of which 95 hold
on the larger networks and 39 fail there. So about three in ten survivors of the small universe were false,
which is why survivors are not called results. Re-tests by the daily loop have since refuted 4 of the 95
(see `newly_refuted` in `loop/cycles.jsonl`). Most of the 95 are trivial inequalities. Two were
worth proving:

* consistent and deficiency zero implies weakly reversible (a classical fact of the field);
* conservative and no critical siphon implies consistent. This appears to follow from known results
  of Angeli, De Leenheer and Sontag on persistence; the proof in `Siphon.lean` is direct.

**No new theorem is claimed.** These are formalisations and rediscoveries.

The long-running loop (one cycle a day, unattended) is described in `loop/PROTOCOL.md`; its record is
`loop/cycles.jsonl`. Every cycle has to pass `loop/gate.py`, which also compares the fingerprint of every proved
statement, with all definitions it uses, with all earlier commits. The workflow `.github/workflows/proofs.yml` rebuilds
everything on a clean machine, replays all proofs, and checks all proved theorems with a second kernel (nanoda).

## Limits

* Existence of positive trajectories for all t >= 0 is proved for conservative networks (N10) and for networks
  with a complex-balanced equilibrium (N11). For other networks the trajectory theorems still assume it.
* Convergence to a complex-balanced equilibrium is proved for trajectories that start near it, or that stay
  away from zero concentrations (N11), and for all positive trajectories if there is no critical siphon (L1a,
  `PhysChem/Persistence.lean`; known). With critical siphons it is the open problem L1.
* The Horn-Jackson result is that free energy does not increase, not convergence (that is L1).
* N7 proves the limiting free energy is infinitely differentiable, not that it is analytic.
* N6 treats the kinetic energy formula of one particle, not relativistic dynamics.
* L5d3 in words omits one hypothesis of the Lean theorem: no exact contact at the end of the step. `STATEMENTS.md`
  lists what Lean has checked, with all hypotheses, next to every claim.
* Statements were written and tested by an AI agent and have not been reviewed by a physicist or chemist.
  Material for such a review is in [review/](review/README.md): five results in ordinary notation, with questions.
