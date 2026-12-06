# Audit: OpenAI's claimed disproof of the smooth 4D Poincaré conjecture

*Audit date: 2026-12-05. Source: [`openai/math`](https://github.com/openai/math) at commit
`231fff3d84657fd4e36282e32c099d048bbe6b68` (merge of PR #7, 2026-12-04), result family 381.*

## 0. Framing correction

The release does **not** prove the four-dimensional Poincaré conjecture. Its status:

| Statement | Status |
|---|---|
| **Topological** 4D Poincaré (homotopy S⁴ ⇒ homeomorphic to S⁴) | Known theorem: Freedman, 1982. |
| **Smooth** 4D Poincaré (homotopy S⁴ ⇒ diffeomorphic to S⁴) | Open before this release. OpenAI claims it is **false**: an exotic S⁴ exists. |

Throughout, "the result" means the claimed **disproof** of the smooth conjecture.

## 1. What was released

Six manuscripts, all credited to "OpenAI" and produced by an unnamed internal model (repo README):

| Tag | Title | pp. | Role |
|---|---|---|---|
| X | Exotic four-spheres detected by Khovanov homology | 177 | Disproof #1 (Khovanov skein lasagna) |
| F | Gluing, sweep operators and skein width in dimension four | 90 | Foundations for X |
| E | The exact Yamabe invariant of an exotic four-sphere | 61 | Disproof #2 (nonabelian monopoles); the Lean proof follows its construction |
| D | Polynomial monopole degrees and infinitely many exotic four-spheres | 57 | Invariance of the monopole degree; infinitely many exotic S⁴ |
| M | The connected-sum monoid of smooth homotopy four-spheres | 37 | Consequences: free submonoid; monoid not finitely generated |
| K | A smoothly knotted two-sphere with infinite cyclic knot group | 43 | Side result: disproves the smooth unknotting conjecture for 2-knots |

There is also a Lean 4 library. `lean/docs/381.md` says the formal proof **differs from the papers'
arguments**. It uses E's torus-filling construction together with a nonabelian monopole count, and it does
not compute the Yamabe invariant.

## 2. Lean verification: results

### 2.1 Target statement (Comparator challenge, `ComparatorChallenges/SmoothPoincare.lean`)

```lean
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)

theorem smooth_dimension_four_false : ¬ SmoothConjectureFor.{u} 4
```

The statement is adapted from Mathlib's `Mathlib.Geometry.Manifold.PoincareConjecture` (Junyan Xu). Every notion
in it is Mathlib's own: `IsManifold`, `ContinuousMap.HomotopyEquiv`, `Diffeomorph`, and the unit sphere in ℝ⁵.
The hypotheses are weak (Hausdorff, smooth, homotopy equivalent to S⁴), and weak hypotheses make the
*conjecture* stronger and its negation easier. That does not leave a loophole here. The witness actually
produced (`ExoticFourSphere`, §2.2 step 5) is **homeomorphic** to S⁴, so it is compact, second countable and
connected. It is therefore a counterexample under every standard formulation of the conjecture. So the formal
statement is a faithful rendering of "the smooth 4D Poincaré conjecture is false".

### 2.2 What I did

1. **Computed the import closure** of `OAI.Geometry.SmoothPoincare`.
   - It has **2,545 local modules and 417,326 lines**. The only external dependency is Mathlib.
   - None of the other 13 git dependencies in the upstream lakefile are needed.
   - The module list is in `closure-modules.txt`.
2. **Static scan** of all 2,545 files.
   - There are no `sorry`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `Lean.ofReduceBool`,
     `debug.skipKernelTC`, `addDecl`, `run_cmd`, or `#eval`.
   - The 8 hits for "admit" are all in English comments.
   - There are 6 `opaque` definitions. Each has a specified type with a witness, so they add no axioms and
     cannot make statements vacuous.
   - Custom `elab`/`macro` tactics exist (the `dy`, `jet` and `blade` calculi). They only produce terms that
     the kernel re-checks.
3. **Clean build** in a minimal project.
   - Toolchain: Lean `v4.34.1` (the pinned toolchain).
   - Mathlib: the pinned upstream commit `d13f23b7…`, fetched from the official repository and cache. I did
     not use any vendored or patched copy.
   - Only the closure files were compiled.
   - Result: **`Build completed successfully (6440 jobs)`**, with **0 warnings and 0 `sorry` warnings**,
     in about 35 minutes on 4 cores.
4. **Independent restatement** (`check/Check/Audit.lean`).
   - I copied the Comparator challenge statement verbatim into a fresh namespace and proved it with the OAI
     theorem.
   - I also confirmed by `rfl` that the challenge's `SmoothConjectureFor 4` is definitionally equal to the
     OAI one.
   - Output:
     ```
     'AuditChallenge.smooth_dimension_four_false' depends on axioms: [propext, Classical.choice, Quot.sound]
     'OAI.Yamabe.exotic_four_sphere_exists'       depends on axioms: [propext, Classical.choice, Quot.sound]
     ```
   - These are exactly the axioms the Comparator config permits, and they are the standard foundations of
     Mathlib.
5. **Bridge check** (`check/Check/Defs.lean`). The intermediate notion is stated in pure Mathlib terms:
   ```
   ExoticFourSphere X := IsManifold 𝓘(ℝ,ℝ⁴) ⊤ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓘,𝓘⟯ Sphere4)
   Sphere4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
   ```
6. **Kernel replay**: `leanchecker --fresh OAI.Geometry.SmoothPoincare` re-runs the kernel on every declaration
   in the environment, Mathlib and OAI, from scratch. It **passed** (§2.4).

7. **Official Comparator** (`leanprover/comparator` `d03acab`, its last release for Lean 4.34; `lean4export`
   `076e8e57`; `landrun` `573aa72`, built from `main`).
   - **Fresh project.** The challenge file came unmodified from the OpenAI checkout, and none of the OAI
     modules were prebuilt. Mathlib came from the official cache, which the Comparator README allows.
   - **Unprivileged user.** It ran as a dedicated user (uid 30033), not root.
   - **What Comparator did:**
     - built the challenge, then rebuilt all 2,545 solution modules inside the Landlock sandbox;
     - exported both modules with `lean4export`;
     - checked that the statements match exactly and that only permitted axioms are used;
     - re-checked the exported solution with Lean's kernel.
   - **Result: `Lean default kernel accepts the solution` / `Your solution is okay!`** in 58 min 52 s
     (`comparator-run.log`).
   - **Two caveats on the sandbox:**
     - The kernel supports only Landlock ABI v7, so restrictions on pathname UNIX sockets and on UDP are not
       enforced.
     - The README's extra `systemd-run` socket guard could not be applied, because PID 1 in this container is
       not systemd.
   - **Not run:** nanoda, the optional second kernel. The challenge config sets `enable_nanoda: false`.

### 2.3 Verdict on the Lean code

> **The Lean 4 proof checks.** Under Lean 4.34.1 + Mathlib `d13f23b7`, the theorem
> `¬ SmoothConjectureFor 4` is proved with no `sorry` and no axioms beyond `propext`, `Classical.choice`
> and `Quot.sound`. The statement is a faithful Mathlib formalization of the negation of the smooth 4D
> Poincaré conjecture.

This answers a claim circulating in news coverage, which says "Lean and Comparator were not run" (a
remark from OpenAI's PR description). Both have now been run here, including the official Comparator with
its sandbox, and **Comparator accepted the solution** (step 7).

Caveats:
- **Trusted base.** Soundness rests on the Lean kernel, Mathlib's definitions of manifolds, diffeomorphisms,
  homotopy equivalences and spheres, and the three standard axioms. It does **not** rest on any of OAI's
  ~417k lines being "right in spirit". Those lines are only proof, and the kernel checked them.
- **The formal proof certifies the *conclusion*, not the papers.** It uses its own route: a count of
  "absolute degree 2" with a marked gauge cut. Paper E instead claims a degree ≡ ±1 (mod 3). None of the
  papers' further claims are formalized, including the Khovanov route, the exact Yamabe value, infinitude,
  the monoid results, and the knotted 2-sphere.
- **Human review is still needed.** A 417k-line machine-generated proof is unprecedented in this area. The
  mathematical community will still want a human-readable proof. However, if the kernel and Mathlib's
  definitions are trusted, the *truth* of the headline statement does not depend on that review.

### 2.4 Kernel replay result

`lake env leanchecker --fresh OAI.Geometry.SmoothPoincare` **passed**. It exited 0 with no errors after
19 min 49 s, which was single-threaded at about 5 GB RSS. Every declaration in the transitive environment
(Lean core, Mathlib and the 2,545 OAI modules) was re-added through the kernel from scratch. This is
independent of the elaborator, tactics and `.olean` metadata, so it rules out environment tampering by
meta-code.

## 3. Systematized proof strategy

### 3.1 The universal template

Every route to an exotic S⁴ needs two independent pieces:

```
(T) Topological input: X is a smooth closed simply-connected 4-manifold with χ(X)=2
        ⇒ H₂=0 ⇒ homotopy S⁴ (Whitehead/Hurewicz) ⇒ homeomorphic to S⁴ (Freedman)
(S) Smooth obstruction: an invariant I of smooth structures with I(X) ≠ I(S⁴)
```

OpenAI supplies (T) through a single explicit construction, and (S) in two independent ways.

### 3.2 The construction (papers E, X; Lean `OAI/Yamabe/Surgery`)

1. **Algebraic-geometric seed.**
   - Start from the del Pezzo surface M̄₀,₅.
   - Blow up the intersection of two boundary curves, then contract their strict transforms.
   - This gives an orbifold S with an 8-component divisor D. The class K_S + D is ample with (K_S+D)² = 4.
   - So S∖D carries a complete Kähler–Einstein metric with Ric = −g and volume 8π².
2. **Core.** Truncating the ends gives a compact core N with χ = 2. It has 8 boundary faces, each a circle
   bundle over a pair of pants.
3. **Bars.** Four "bars" (S¹ × 3-dimensional pieces) glue the faces in pairs. In paper X, two of the bars are
   knot bars built from satellite knots K(p) of T(2,p).
4. **Torus fillings.** The leftover boundary consists of four T³'s. Each is capped with T²×D² along a chosen
   slope. In Lean this is a pair-of-pants × pair-of-pants block, an arc-torus surgery (slope μ+λ), and a
   p = 3 exceptional cap (slope 3τ+4c).
5. **Topology.** The chosen meridians kill π₁. The paper argues via cap words that generate the free group,
   a perfect group, and a nilpotent core image. Lean uses holonomy relations: every flat discrete connection
   has a horizontal section (`Surgery/Holonomy/Relations.lean`). Since χ = 2, X is a homotopy S⁴.

### 3.3 Route A: nonabelian monopoles (papers E + D; the Lean route)

| Step | Content |
|---|---|
| A1. Equations | D_Aψ = 0 and F_A⁺ = μ(ψ). The gauge group is SU(2)⁴/±1. The matter is S⁺ ⊗ (U_A⊗U_B⊗U_C⊗ℝ³_D): three doublets and one adjoint. Its quaternionic dimension is 12, which equals dim G. |
| A2. Index | d(q) = −12 − 4(q_A+q_B+q_C) − 24 q_D, which vanishes at the charge q* = (−1,−1,−1,0). |
| A3. No reducibles | Counting is done at **negative** c₂. Reducibles with ψ = 0 need F⁺ = 0, hence q ≥ 0. A doublet splitting L⊕L⁻¹ gives c₂ = −c₁(L)² = 0, which is not −1. This is how the method avoids the b⁺ = 0 vanishing that kills ordinary Seiberg–Witten and Donaldson invariants on homotopy spheres. |
| A4. Moment inequality | The sharp bound \|μ(ψ)\|² ≥ \|ψ\|⁴/24 (paper D). |
| A5. Vanishing on S⁴ | Positive scalar curvature + Weitzenböck + A4 + Chern–Weil ⇒ no solutions at any q ≤ q* ⇒ count = 0. Lean: `RoundObstruction/RoundContradiction.lean`. A diffeomorphism to S⁴ pulls back a round geometry, and continuation (`Continuation.count_zero`) then forces count = 0. |
| A6. Nonvanishing on X | Paper E: an almost-Kähler perturbation, calibrated collapsing metrics, ℤ/3 localization, Dirichlet cutting, and Monge–Ampère on polygon pieces give degree ≡ ±1 (mod 3). Lean: a unique regular reference solution on the older p = 2 filling; a central-involution winding splits its orbit into **2** points under the marked gauge cut; the count is then transported to the p = 3 filling (`CountTransfer`, `TorusCap`, `Localization`). |
| A7. Invariance | Paper D: the degree is the same for every "clean endpoint". This is the crux on paper. Point-bubbling faces cancel by a parity argument on a stabilized bubble-tree compactification. In Lean, A5 and A6 are proved for the *same* defined count along an explicit continuation, which avoids a general invariance theorem. |
| A8. Conclusion | 2 ≠ 0 (Lean), or ±1 ≢ 0 mod 3 (paper) ⇒ X is not diffeomorphic to S⁴. |
| A9. Quantitative extras (paper only) | ∫(R⁻)² > 128π² for every metric ⇒ Y(X) ≤ −8√2π. A Kähler–Einstein degeneration shows equality, so Y(X) = −8√2π, which is never attained. This matches LeBrun's formula −4π√(2d) with d = 4. Paper D adds polynomiality of the degree in connected-sum multiplicities, giving infinitely many exotic S⁴. |

### 3.4 Route B: Khovanov skein lasagna (papers X + F)

| Step | Content |
|---|---|
| B1 | The same template, with knot bars from satellites K(p) (double-twist pattern on T(2,p), p ≥ 5 prime). The result is a homotopy S⁴, homeomorphic to S⁴ by Freedman. |
| B2. Invariant | A derived, bar-construction "closed evaluation" V(X) built from gl₂ Khovanov tangle categories, which receives the Morrison–Walker–Wedrich skein lasagna module. |
| B3. Sweep operators | Sweeping a Batson–Seed-coloured loop gives rank-2 trace identities, so pieces carry PGL₂-character data. |
| B4. Width reduction | A strand crossing a cutting torus forces a pole. A pole would give a nonconstant rational curve of characters, which is ruled out because the D(n) character curve has positive genus. So only width-zero links survive. |
| B5. Annular heart | The annular heart is ≅ Rep_gr PGL₂[[u]]. A page estimate gives sewing injectivity. |
| B6. Detection | The j-th torus-pair class maps to t^j, with t = tr(G)²/det G. These are independent, so the module is infinite-dimensional, while for S⁴ it is one-dimensional (the vacuum). |
| B7. Consequences | X # S is exotic for every homotopy sphere S. Every handle decomposition needs both 1- and 3-handles, which answers Kirby problem 4.18. The punctured X is an exotic ball that does not embed in S⁴. |

### 3.5 Lean formalization map (2,545 modules / 417k lines)

| Layer | Directories | Lines | Role |
|---|---|---|---|
| 0. Statement / bridge | `Geometry/SmoothPoincare`, `Yamabe/{ExoticSphere,FourSphere,RoundSphere}` | ~2k | Mathlib statement, universe lift, chart compatibility |
| 1. Algebraic topology | `AlgebraicTopology/*` | 12.4k | Singular homology, χ, van Kampen, local homology, homotopy-sphere recognition |
| 2. Geometric topology | `GeometricTopology/*` | 17.8k | Bing shrinking, decomposition spaces, invariance of domain, Schoenflies |
| 3. Differential topology | `DifferentialTopology/*` | 58.0k | Morse theory, handles, Whitney / finger moves, Casson towers, disk embedding |
| 4. Analysis core | `Yamabe/{Manifolds,Sobolev,Elliptic,Cohomology}` | ~82k | The project's own smooth manifolds, bundles, densities, Sobolev and elliptic theory |
| 5. Gauge / Fredholm | `Yamabe/{Monopole,Uhlenbeck,Gauge,Degree,Fredholm,Index,…}` | ~96k | The equations, compactness, index, orientations, absolute degree |
| 6. Construction | `Yamabe/Surgery` | 53k | X(3,4,0), π₁ = 1, χ = 2 |
| 7. Count transfer | `Yamabe/{TorusCap,Localization,Continuation,CountTransfer,RoundObstruction}` | ~94k | Cap models, transmission degree, localization, continuation, round-sphere contradiction |

Notably, layers 1–3 contain a **formalized proof of the topological recognition step** used here (Freedman-type:
handle slides, finger moves, Whitney moves via tower disk filling, and Bing shrinking). It is not taken as an
axiom (`GeometricTopology/SphereRecognition/SmoothSphere.lean`, `recognize_doubled_level`).

## 4. Risk assessment of the *papers* (not covered by the Lean proof)

**Route A (E/D).** The topology, the index computations, the moment and Chern–Weil constants, and the
equality-case holonomy argument all check out on inspection. The risks are concentrated in:
- **D's invariance theorem.** The lower-charge strata have *higher* expected dimension (d(q* − k e_A) = 4k).
  So Uhlenbeck ends are not of high codimension, and invariance rests on the parity cancellation of
  bubble faces in a smooth-with-corners stabilized compactification (about 1,200 compressed lines). By
  comparison, Feehan–Leness needed hundreds of pages for PU(2) gluing alone.
- **E's multi-stage mod-3 count.** This is a six-sector cone count, where a single sign slip would destroy the
  nonvanishing.
- **Bypass.** The Lean proof bypasses both of these with its own continuation argument. This is why the
  formal result is stronger evidence than the papers themselves.

**Route B (X/F).** It rests on:
- (i) a new homotopy-coherent gluing theory for Khovanov tangle invariants in families. This is a known hard
  problem, treated in a few dense pages;
- (ii) the novel "poles ⇒ rational curves of characters" bridge, which lets nontrivial piecewise characters
  survive in a simply connected closed manifold. That is conceptually surprising;
- (iii) gaps in detail: lift monodromy, and compatibility with lasagna relations.

There is no control computation showing the method returns the trivial answer on a standard S⁴ built the same
way. Route B should be regarded as **unverified and higher-risk**.

**Context.**
- OpenAI withdrew three manuscripts within a day in October 2026.
- No named topologist had publicly assessed family 381 as of this audit.
- The batch makes many extraordinary claims at once: two disproofs, Kirby 4.18, the 2-knot unknotting
  conjecture, and the structure of the monoid.

## 5. Bottom line

1. **Formal status: verified.** The headline statement "the smooth 4D Poincaré conjecture is false" is
   machine-checked here, using a pinned upstream Mathlib and the standard axioms, with an independent
   restatement of the target.
2. **What remains for humans:**
   - Agreement that Mathlib's definitions mean what topologists mean. They do, but trusting Mathlib's
     manifold and diffeomorphism library is part of the trusted base.
   - Extracting a human-readable proof from the formal route.
   - Independent refereeing of the six papers, whose further claims are *not* formally certified. Route B
     is the least secure.
3. **Recommended next checks:**
   - Done: the official Comparator passed (step 7). Still open: add nanoda as a second, independent kernel
     through Comparator's `external_kernels`, on a host with Landlock ABI ≥ 10 and a systemd guard.
   - Have experts examine the A6 Lean route, specifically the definition of `Fredholm.count` and that the
     `DegreeTwoEndpoint` structure is a meaningful (non-degenerate) gauge-theoretic count. This is not for
     soundness, which the kernel already settles, but for mathematical insight.
   - Referee D's bubble-face parity and X/F's gluing foundations.
