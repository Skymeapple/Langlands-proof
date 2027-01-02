# Review packet

Five results of this directory, for a human expert. No expert has reviewed them so far.

**Nobody is asked to check a proof.** The Lean kernel, and a second independent kernel, have checked the proofs.
No machine can check whether a formal statement says what we claim in words. That is the question here.

All the mathematics is known. We claim no new theorem, only that the formal statements are faithful and proved.
The statements and proofs were written by an AI agent. Another instance of the same AI compared the statements with
the claims; its remarks are included below as "already known". It is not a substitute for an independent reader.

| Part | Result | Reader | Time (our guess) |
| --- | --- | --- | --- |
| [A](#a-deficiency-zero-theorem-n9) | Deficiency zero theorem (N9) | reaction networks | 30 min |
| [B](#b-coulomb-hamiltonians-m2) | Coulomb Hamiltonians are self-adjoint (M2) | mathematical physics | 20 min |
| [C](#c-the-exact-density-functional-m5) | Levy-Lieb functional, Hohenberg-Kohn (M5, M5d) | density functional theory | 60 min |
| [D](#d-energy-of-h2-and-helium-m6) | Energy intervals for H2+ and helium (M6) | quantum chemistry | 20 min |
| [E](#e-the-boltzmann-collision-operator-l5b) | Collision operator and entropy (L5b) | kinetic theory | 30 min |

One part is enough. No Lean is needed: each part says in ordinary notation what the Lean text asserts. A reader who
knows Lean can compare that with [STATEMENTS.md](../STATEMENTS.md) (the exact statements) and
[DEFINITIONS.md](DEFINITIONS.md) (every definition they use, copied from the source).

## How to answer

For each part, any of these is useful, in a reply to the person who sent you this page or as a GitHub issue:

1. **Is the statement the theorem it is named after?** Yes / yes with a changed name or wording / no, because ...
2. **Is a hypothesis missing, unnatural, or stronger than in the literature?**
3. **Is the wording misleading to someone in your field?** If so, which words would you use?
4. Answers to the numbered questions of the part.

"I cannot judge this" is a useful answer too. We will publish a name or a quotation only with written permission.
An objection that holds will be recorded in the README next to the claim, and the statement corrected.

---

## A. Deficiency zero theorem (N9)

**Claimed in words.** "Full deficiency zero theorem: weakly reversible with deficiency zero and any positive rates has
exactly one positive equilibrium in every positive stoichiometric class."

**What Lean asserts.** Finitely many species S and reactions r : y_r → y'_r with y_r, y'_r ∈ ℕ^S and rates k_r > 0;
mass action dx/dt = Σ_r k_r x^{y_r} (y'_r − y_r). Assume deficiency zero.

* If the network is weakly reversible and p > 0, there is exactly one x > 0 with zero right-hand side and
  x − p ∈ span{y'_r − y_r}.
* Some x > 0 with zero right-hand side exists if and only if the network is weakly reversible.

*Deficiency zero* is defined as: every a ∈ ℝ^R with Σ a_r (y'_r − y_r) = 0 also balances every complex. Lean proves this
equivalent to n − ℓ − s = 0 (N9a, `deficiencyZero_iff`). *Weakly reversible* means that from y'_r a chain of reactions leads
back to y_r.

**Already known.**

* "Full" goes too far. Feinberg's theorem also covers stability and excludes positive periodic orbits. Local asymptotic
  stability is proved separately (N11); nothing is claimed here about periodic orbits. We would drop the word.
* Equilibria on the boundary of the class are not excluded; only positive ones are counted.
* The complexes are those that occur in a reaction. Repeated reactions and y_r = y'_r are allowed.

**Questions.**

1. With "full" removed, is the name "deficiency zero theorem" right for these two statements?
2. Is anything lost by working with real classes p + span, for p > 0 only?

**Literature.** Horn, Jackson, *General mass action kinetics*, Arch. Rational Mech. Anal. 47 (1972), 81. Horn, *Necessary and
sufficient conditions for complex balancing in chemical kinetics*, ibid. 49 (1972), 172. Feinberg, *Chemical reaction
network structure and the stability of complex isothermal reactors I*, Chem. Eng. Sci. 42 (1987), 2229. Feinberg, *The
existence and uniqueness of steady states for a class of chemical reaction networks*, Arch. Rational Mech. Anal. 132
(1995), 311.

---

## B. Coulomb Hamiltonians (M2)

**Claimed in words.** "Kato: the Coulomb Hamiltonian of an atom or molecule is self-adjoint and bounded below."

**What Lean asserts.** For all N, M, real Z_k and g, and points R_k ∈ ℝ³, let

> H = −Δ − Σ_i Σ_k Z_k/|x_i − R_k| + g Σ_{i<j} 1/|x_i − x_j|  on L²(ℝ^{3N}; ℂ),

with domain {f ∈ L² : Δf ∈ L²}, Δ in the sense of tempered distributions. Then H is self-adjoint as an unbounded operator
(H = H*, with dense domain), and ⟨u, Hu⟩ ≥ −(N Σ|Z_k| + N²|g|)² ‖u‖² on the domain.

**Units.** ħ²/2m = 1. The physical case is Z_k = nuclear charge and g = 1. Then length 1 is half a Bohr radius and energy 1
is two Hartree.

**Already known.**

* Nuclei are fixed and their mutual repulsion is left out. The space has no spin and no antisymmetry. The claim in words
  says none of this; the source file does.
* Kato's theorem is often stated as essential self-adjointness on C_c^∞. That a smaller set is a core is not claimed.
* The lower bound is crude: −1 for hydrogen (N = Z = 1, g = 0), where the exact value is −1/4.

**Questions.**

1. Is self-adjointness on this domain, without a statement about a core, fairly called Kato's theorem?
2. Should self-adjointness on the antisymmetric subspace with spin be stated separately?

**Literature.** Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*, Trans. Amer. Math. Soc. 70
(1951), 195.

---

## C. The exact density functional (M5)

**Claimed in words.** "The exact density functional exists: one functional F of the density, independent of the nuclei,
attained by a wave function wherever it is finite, gives the fermionic ground state energy of every atom and molecule
(the framework, not any practical functional)."

**What Lean asserts.** Wave functions ψ(x₁,…,x_N; s₁,…,s_N) with q spin values, in L², normalised and antisymmetric under
simultaneous permutations. The density ρ_ψ is a measure on ℝ³ of total mass N. For a measure ρ,

> F(ρ) = inf { ‖∇ψ‖² + g ⟨ψ, Σ_{i<j} 1/|x_i − x_j| ψ⟩ : ψ normalised, antisymmetric, ρ_ψ = ρ } ∈ [0, ∞].

1. For g ≥ 0 and all real Z_k: the infimum of Σ_s ⟨ψ_s, Hψ_s⟩ over such ψ in the domain of H (part B) equals the infimum
   of F(ρ) − Σ_k Z_k ∫ dρ(y)/|y − R_k| over all ρ with F(ρ) < ∞.
2. Where F(ρ) < ∞, the infimum F(ρ) is attained.
3. For q ≥ 1 and g ≥ 0, some ρ of mass N has F(ρ) < ∞, so the infimum in 1 is not empty.

Separately (M5d, `hohenberg_kohn`): let N ≥ 1, g ≥ 0, and let v, w : ℝ³ → ℝ be measurable such that for each i
and some C, ∫ v(x_i)² |f|² ≤ C (‖∇f‖² + ‖f‖²) for all f ∈ L²(ℝ^{3N}), and the same for w. Let ψ and φ be ground states for v
and w, that is, normalised antisymmetric states of finite energy that attain the infimum over such states. If they have
the same density, and **if for almost every x ∈ ℝ^{3N} some spin component ψ_s(x) is not zero**, then v − w is almost
everywhere constant.

**Already known.**

* "Ground state energy" means the infimum. That a ground state exists is not claimed.
* Statement 1 is largely a regrouping of one infimum. The content is that the infima over the operator domain and over
  finite-energy states agree, and the attainment in 2.
* F depends on N, q and g, and uses −Δ instead of −Δ/2. It is the pure-state functional, not the convex mixed-state one.
* Hohenberg-Kohn has the null-set condition as a hypothesis; unique continuation is not formalised.
* The class of potentials in M5d contains Coulomb potentials. It is not the usual L^{3/2} + L^∞, and it excludes confining potentials such as |x|².
* All hypotheses of Hohenberg-Kohn are shown to hold together only for one electron without interaction (hydrogen). We have
  no interacting example in Lean.
* Statement 2 is also proved for g < 0, but there it is empty of interest: the definition then drops the interaction.

**Questions.**

1. Is "Levy-Lieb functional" the right name for F, and is "the exact density functional exists" a fair summary?
2. Does a published unique continuation theorem give the null-set condition for Coulomb ground states with N ≥ 2? We know
   of Garrigue (2018) and have not checked its hypotheses against our class.
3. May the M5d statement be called the Hohenberg-Kohn theorem, given the class of potentials and the hypothesis?

**Literature.** Hohenberg, Kohn, *Inhomogeneous electron gas*, Phys. Rev. 136 (1964), B864. Levy, *Universal variational
functionals of electron densities ...*, Proc. Natl. Acad. Sci. 76 (1979), 6062. Lieb, *Density functionals for Coulomb
systems*, Int. J. Quantum Chem. 24 (1983), 243. Garrigue, *Unique continuation for many-body Schrödinger operators and the
Hohenberg-Kohn theorem*, Math. Phys. Anal. Geom. 21 (2018), 27.

---

## D. Energy of H2+ and helium (M6)

**Claimed in words.** "Certified two-sided energy bounds for small molecules, with the certificate checked by the Lean
kernel: H2+ with fixed protons at distance 4 (2 Bohr radii) has electronic energy between −1 and −0.51 [...] and together
with the repulsion of the protons it lies below a hydrogen atom and a distant proton (the chemical bond); helium as in
M6d; the lower bound of M6a for every molecule. Rigorous intervals, not accurate values."

**What Lean asserts.** For H and H2+, E is the infimum of ⟨u, Hu⟩/‖u‖² over u ≠ 0 in the domain of H (part B, one
electron, so no repulsion). For helium (N = 2, Z = 2, g = 1) E is the infimum of kinetic energy plus repulsion plus
attraction over normalised antisymmetric states of two spin-1/2 electrons with finite energy; Lean proves that the
domain of H gives the same infimum (`fermiEnergy_eq_operator` in `HohenbergKohn.lean`).

| System | Lean | Lean, in Hartree | Value quoted from memory, in Hartree |
| --- | --- | --- | --- |
| H | E = −1/4 | −0.5 | −0.5 |
| H2+, \|A − B\| = 2 Bohr, electronic | −1 ≤ E ≤ −0.51 | −2 to −1.02 | about −1.1026 |
| H2+ with proton repulsion | E + 1/4 < −1/4 | below −0.5 | about −0.6026 |
| He, two spin states, antisymmetric | −1.738 ≤ E ≤ −1.15 | −3.476 to −2.30 | about −2.9037 |

For all N, Z_k ≥ 0 and g ≥ 0 also E ≥ −N (Σ Z_k)²/4, with and without spin and antisymmetry (M6a).

**Already known.**

* "Small molecules" goes too far. H2+ is the only molecule with a two-sided interval (at every distance r also
  −1/4 − 4/r ≤ E ≤ −1/4, M6e). We would write "rigorous energy bounds for H2+ and helium".
* The interval for H2+ is about 1 Hartree wide, far more than the binding energy of about 0.1 Hartree. It decides only
  the sign of the binding, which needs the upper bound alone.
* "Chemical bond" means: at this one distance the total energy is below that of the separated parts. No eigenstate,
  equilibrium distance, or motion of the protons is treated.
* The bound of M6a leaves out the repulsion of the nuclei and is not stability of matter.

**Questions.**

1. Is the unit conversion right, and do the reference values in the last column agree with your sources?
2. Is "the chemical bond" acceptable for this inequality, or should it read "H2+ is bound at 2 Bohr radii"?
3. Is the word "certified" misleading at this width?

**Literature.** Pekeris, *Ground state of two-electron atoms*, Phys. Rev. 112 (1958), 1649, for helium.

---

## E. The Boltzmann collision operator (L5b)

**Claimed in words.** "Hard sphere collision operator of the Boltzmann equation: conservation of mass, momentum and energy,
H-theorem, and equality exactly for Maxwellians, for velocity densities with explicit Gaussian bounds (known)."

**What Lean asserts.** E is a Euclidean space of finite dimension, v' = v − ⟨v − w, ω⟩ω, w' = w + ⟨v − w, ω⟩ω, and

> Q(f)(v) = ∫_E ∫_{|ω|=1} |⟨v − w, ω⟩| ( f(v') f(w') − f(v) f(w) ) dω dw.

* If f is continuous with |f(v)| ≤ C e^{−b|v|²} for some b > 0, then ∫Q(f) = 0, ∫Q(f)⟨a, v⟩ = 0 for every vector a, and
  ∫Q(f)|v|² = 0. For continuous φ of at most quadratic growth,
  ∫Q(f)φ = −¼ ∫∫∫ |⟨v − w, ω⟩| (f(v')f(w') − f(v)f(w)) (φ(v') + φ(w') − φ(v) − φ(w)) dω dv dw.
* If also f(v) ≥ c e^{−γ|v|²} with c > 0, then ∫ Q(f) log f ≤ 0.
* If moreover dim E ≥ 2, these are equivalent: ∫Q(f) log f = 0; Q(f) = 0 everywhere; f(v) = ρ e^{−β|v−u|²} with ρ, β > 0.

Lean also proves that the integrals converge (`integral_Q` in `HTheorem.lean`), so none of them is zero by convention.

**Already known.**

* "H-theorem" goes too far. This is the sign of the entropy production at a fixed time and place, not the decay of H along
  solutions. We would write "entropy production inequality".
* ω runs over the full sphere, of area 4π in ℝ³, with no factor for the diameter. This is twice the form with a half
  sphere.
* The Gaussian lower bound excludes vacuum, compact support and power-law tails. The equality case is known for more f.

**Questions.**

1. Is the class "continuous, between two Gaussians" natural enough for the result to be cited under its usual name?
2. Which normalisation of Q would you expect with the Boltzmann-Grad limit N ε^{d−1} → const? Lanford's theorem is the next
   large step here (L5f, open), and a wrong factor 2 would surface there.

**Literature.** Cercignani, Illner, Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer, 1994.

---

## For readers who want to run it

Lean 4.37.1 and Mathlib v4.37.1; versions are fixed in `formal/`.

```bash
cd formal && lake exe cache get && lake build
```

```bash
python3 physics-chemistry/check.py
```

The workflow `.github/workflows/proofs.yml` does this on a clean machine after every push, replays all proofs, and checks the
proved theorems with a second kernel. Examples and counterexamples for the definitions are in `formal/PhysChem/Tests.lean`.
