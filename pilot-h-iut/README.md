# Pilot H: IUT (Mochizuki) formal verification — scope, audit, and a Lean cross-check

**Status (2027-01-02): IUT is not verified here, and no one has verified it.** The step
IUT III, Theorem 3.11 ⇒ Corollary 3.12 has no known formal proof. This pilot records what is
verified, what is assumed, and what is open.

## 1. State of the field (checked 2027-01-02)

| Effort | What exists | Corollary 3.12 |
| --- | --- | --- |
| LANA project ([lana-agents/iut](https://github.com/lana-agents/iut), Lean 4.32, ~1100 files, ~334k lines, active) | IUT IV §1; initial Θ-data (IUT I Def 3.1) about genuine étale/tempered π₁; partial Theorem 3.11; `Iut.classicalABC_of_variant : Cor312VariantHolds → ClassicalABC` (standard axioms) | stated as a `Prop`, **not proved**, out of scope |
| LANA interim report (July 2026) | locates the gap at compatibility (9-1) | "we do not have a proof of (9-1)" |
| Mochizuki et al., *Formalization of IUT* (2026-04) | skeletal Lean code for 3.11.5 ⇒ 3.12, not released | stages 2–5 (3.11, IUT I–II, prerequisites) not started |
| Geiger, Zenodo 24985036 (Dec 2026) | toy-model Lean obstructions to the 3.12 numerical bridge | no claim |

## 2. What this pilot proves (Lean, Mathlib v4.32.0, standard axioms only)

`PilotH/ThetaLinkStep.lean` is an independent, Mathlib-only model of the 3.11 ⇒ 3.12 step
that keeps only log-volumes: q-pilot `−a` (`a = |log q| > 0`), Θ-pilot `−s·a` with
`s = (ℓ*+1)(2ℓ*+1)/6`, indeterminacy bound `C ≥ 0`, and a mono-analytic transport
`x ↦ x + d` between Hodge theaters.

- `sFactor_eq_sum`, `one_lt_sFactor`: `s = (∑ j²)/ℓ*`, and `s > 1` for `ℓ* ≥ 2`.
- `cor312_of_compat`: (9-1)-type compatibility + zero distortion ⇒ `(s−1)·a ≤ C` (Cor 3.12 shape).
- `hexagon`, `noDistortion_link_iff`: the transport induced by the Θ-link has distortion
  `(s−1)·a`, so it is distortion-free iff `s = 1` (the Scholze–Stix point).
- `compat_of_linkTransport`: with that transport, compatibility holds for all parameters and
  yields only `−a ≤ −a + C`.
- `exists_compat_noDistortion_iff`: "some transport is compatible and distortion-free" is
  *equivalent* to the conclusion (circularity, cf. LANA §10.3).
- `not_derivable`: explicit parameters (`ℓ* = 2`, `a = 1`, `C = 0`) with compatibility true
  and Cor 3.12 false.

**Scope:** the equivalence and the countermodel are statements about this log-volume-only model,
not about IUT. This is a cross-check of the *logical shape* that LANA formalizes in its concrete setting
(`Wall.hexagon_commutes_iff`, `Wall.numericalWall_iff`). It models no anabelian object and
proves nothing about IUT itself. `PilotH/AxiomCheck.lean` pins the axioms with `#guard_msgs`.

Build: `lake update && lake build` (Lean 4.32.0; Mathlib cache is fetched by `lake update`).

### LANA dependency discharged: `LatticeUniformization`

`PilotH/LatticeUniformization.lean` proves `PilotH.latticeUniformization`:

```lean
∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b
```

the uniformization theorem for lattices (Silverman, AEC VI Thm 5.1). This is verbatim LANA's named
classical hypothesis `Iut.Multiradial.PrimeStrip.LatticeUniformization` (debt line
`LatticeUniformization` in their `scripts/debts.txt`), at the same Mathlib revision (v4.32.0), so it
can replace that hypothesis directly. Standard axioms only. Proof: lattice sums of `(c, cτ)` equal
`c⁻ᵏ·2ζ(k)·E_k(τ)`; `ζ(6) = π⁶/945` (via `bernoulli' 6 = 1/42`); `J = E₄³/Δ` is surjective on `ℍ`
(open mapping theorem for the image being open; a compact piece of the fundamental domain for it
being closed); then scale `c` to match `(a, b)`.

### Other LANA dependencies screened for a Mathlib-only proof

| Debt | Why not done here |
| --- | --- |
| `WeierstrassAnalyticIso` | stated with LANA's own `Ell.punct`, `AffPts`, `AutHol` objects, not Mathlib-only; needs zero counting for elliptic functions (no contour integrals over parallelograms in Mathlib) |
| `ConstNoDivV` | stated with LANA's objects; its `p`-adic core (`⋂_N (L^×)^N = 1`) needs finite extensions of `ℚ_p` with their unit group structure, thin in Mathlib |
| `SteinFactorisationAffine`, `PointBlowUpHProj`, `ElimIndetBlowUp`, `ModelRegularModel`, `ModelResolveIndet` | need coherent cohomology of proper morphisms, relative Proj or blow-ups, absent from Mathlib |
| `NikolovSegalLCSClosed` | Nikolov–Segal theorem (uses CFSG) |
| `CompletionAbsGaloisTFG`, `GkHomRankPadic`, `SmoothCurvePi1TFG` | local class field theory / Tate duality / SGA1 comparison, far beyond Mathlib |
| all anabelian and IUT-internal debts (`hDGC`, `FieldLift*`, `TempAutExtends`, `EtThThm16`, …) | need LANA's own objects; cannot be built here |

## 3. Static audit of LANA's headline theorem (source reading; not built here)

- `Iut.Corollary312Variant X := X.qPilot.lhs ≤ X.rhsData.rhs` (`Iut/Cor312/Statement.lean`):
  a direct numerical inequality `−|log q| ≤ log-vol(hull(Θ-pilot region))`. The Θ-pilot region
  is an input, not the output of the multiradial algorithm. So the hypothesis of the main
  theorem is a Szpiro-strength inequality, and the proved part is the undisputed IUT IV
  direction (3.12 ⇒ ABC).
- The comparator challenge targets the verbatim `ABC.abc` of google-deepmind/formal-conjectures,
  and the trusted closure excludes the proof modules. This is a sound setup.
- Open audit question: if `Cor312VariantHolds` were false for some Θ-data, the main theorem
  would be vacuous. LANA reports that a no-hull reading is numerically false on Szpiro-record
  curves (`Iut/Wall/Ind3.lean`); the hull reading was not checked here.

## 4. Local audit of LANA's build (2027-01-02, Liam approved running their scripts)

LANA `main` at 01fd09b, Lean 4.32.0, their published build cache (`lake build --no-build`: all
10221 jobs up to date).

- `#print axioms`: `Iut.classicalABC_of_variant`, `Iut.Wall.classicalABC_of_wall`,
  `Iut.Multiradial.thm311` use only `propext`, `Classical.choice`, `Quot.sound`.
- Kernel replay with Lean's bundled `leanchecker`, module by module, of the 184 `Iut` modules in the
  import closure of `Iut.MainTheorem`: **184 of 184 pass** (`audit/leanchecker-maintheorem-closure.log`).
  Not replayed: the ~15 `lana-agents` dependency repositories and Mathlib (trusted as compiled), and
  the other ~900 `Iut` modules (about 25 s each; 100 modules per run exhausts the 15 GB machine).
- In LANA's environment, `theorem PilotH.discharge_LANA : Iut.Multiradial.PrimeStrip.LatticeUniformization
  := PilotH.latticeUniformization` type-checks with standard axioms (`audit/LanaAudit.lean.txt`): the
  Pilot H proof removes that named hypothesis.

## 5. Open
- Corollary 3.12 itself: open mathematics (compatibility (9-1)). No formal proof exists.
- LANA's other named hypotheses (their `scripts/debts.txt`), see §2.
