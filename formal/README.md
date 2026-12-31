> `PhysChem/` (reaction networks, statistical mechanics, Newtonian limit) is described in
> `../physics-chemistry/README.md`. The rest of this file is about the two modularity statements.

# Two modularity statements in Lean 4

| Curve | Modular form | Status |
|---|---|---|
| `y² = x³ − x` (conductor 32, complex multiplication) | `q ∏ (1 − q^{4k})² (1 − q^{8k})²` | **Proved for every prime, no `sorry`** (`Modularity32/`) |
| `y² + y = x³ − x²` (conductor 11, no complex multiplication) | `q ∏ (1 − q^k)² (1 − q^{11k})²` | Proved for primes up to 100; the full theorem is `sorry` (top-level files) |

The second cannot be completed with today's Mathlib: every known proof goes through the modular
curve X₀(11), Hecke correspondences and the Eichler–Shimura relation, none of which exist there.
The first has an elementary proof, and that proof is formalised here in full.

# Part 1: `y² = x³ − x`, proved for all primes

`Modularity32/Challenge.lean` (about 15 lines of definitions) states: for every prime p,

    p + 1 − #E(F_p) = a(p),   where Σ a(n) qⁿ = q ∏_{k≥1} (1 − q^{4k})² (1 − q^{8k})².

`Modularity32/Main.lean` proves it as `Modularity32.main`. The axiom audit, from the actual build,
shows `main` depends only on `propext`, `Classical.choice`, `Quot.sound`.

## How the proof goes

| File | Lines | Content |
|---|---|---|
| `QSeries.lean` | 324 | A finite form of the Jacobi triple product. For `(z − 1) ∏_{k ≤ n} (1 − q^k z)(z − q^k)`, a functional equation under z ↦ qz gives a recursion for the coefficients; evaluating at z = −1 and differentiating at z = 1 gives, modulo q^{n+1}, Gauss's identity `∏ (1 − q^k)(1 + q^k)² ≡ Σ q^{T_m}` and Jacobi's identity `∏ (1 − q^k)³ ≡ Σ (−1)^m (2m+1) q^{T_m}`, with T_m = m(m+1)/2 |
| `EtaCoeff.lean` | 119 | Hence a(4M+1) = Σ (−1)^m (2m+1) over pairs with T_m + T_m' = M, and a(n) = 0 unless n ≡ 1 mod 4 |
| `TwoSquares.lean` | 270 | For a prime p = 4M+1 that sum A satisfies A² + B² = 4p and A ≡ 3 − p mod 8 (Fermat's two squares theorem and uniqueness of the representation); these two properties determine A |
| `Curve.lean` | 387 | #E(F_p) = p + 1 + S with S = Σ_x (x³ − x / p). S = 0 for p ≡ 3 mod 4. For p ≡ 1 mod 4, Jacobsthal's argument gives S² + D² = 4p, and counting orbits of x ↦ −x, x ↦ 1/x gives S ≡ p − 3 mod 8 |
| `Main.lean` | 41 | Both −S and A satisfy the same two properties, so they are equal |
| `Tests.lean` | 85 | Truncation independence of a(n), known coefficients (a(5) = −2, a(13) = 6, …), point counts evaluated by the kernel from the definition, and a proof that primality is needed (fails at 9) |
| `Audit.lean` | 27 | `#print axioms` for the main theorem and each main lemma |

No Jacobi sums, Gaussian integers or analytic modular forms are used. Mathlib supplies Fermat's two
squares theorem, the quadratic character and polynomial algebra.

## The cusp form

`CuspForm.lean` constructs `Modularity32.cuspForm : CuspForm Γ₀(32) 2` (Mathlib's `CuspForm` and
`Gamma0`) with underlying function `η(4z)² η(8z)²` (Mathlib's Dedekind eta), proves that its
q-expansion coefficients are the `a n` above, and concludes

    theorem modularity (p : ℕ) (hp : p.Prime) :
        (qExpansion 1 cuspForm).coeff p = ((p : ℤ) + 1 - (pointCount p : ℤ) : ℤ)

| File | Lines | Content |
|---|---|---|
| `EtaChar.lean` | 223 | η² transforms under every γ ∈ SL₂(ℤ) by an explicit 12th root of unity (induction on the generators S, T from Mathlib's S-transformation of η; the exponent is a polynomial in the entries mod 12, its cocycle property checked by the kernel over `ZMod 12`). For γ ∈ Γ₀(32) the two roots of unity cancel |
| `Cusps.lean` | 116 | Holomorphy; vanishing at every cusp, because the 12th power is `Δ(4z) Δ(8z)` and Mathlib's `Δ` is a cusp form |
| `QExp.lean` | 241 | The cusp function is `q ∏ (1 − q^{4k})² (1 − q^{8k})²` on the unit disc; Taylor coefficients pass to the locally uniform limit of the partial products |
| `CuspForm.lean` | 43 | The `CuspForm` structure and `modularity` |

## What this is and is not

* It is a complete machine-checked proof that, at every prime, the point count of `y² = x³ − x`
  is the q-expansion coefficient of a weight 2 cusp form on Γ₀(32). `modularity` depends only on
  `propext`, `Classical.choice`, `Quot.sound`.
* Not formalised: that this form is a Hecke eigenform or a newform, that 32 is the conductor of the
  curve, and the equality of L-functions at the bad prime 2 beyond the coefficient `a(2) = 0`.
* `pointCount` is not cross-checked against Mathlib's `WeierstrassCurve.Affine.Point` for this curve
  (the 11a3 version has such a cross-check).
* leanprover/comparator was not run; `comparator32.json` is the configuration for it.
* `EtaChar.lean`, `QExp.lean`, `Curve.lean` and `TwoSquares.lean` were written by parallel
  sub-tasks; they were accepted on the basis of the build and the axiom audit, not a line-by-line
  human review.

# Part 2: `y² + y = x³ − x²` (11a3), proved up to 100

## The statement

`E : y² + y = x³ − x²` is the elliptic curve over Q of smallest conductor (11).
`f = q ∏_{k≥1} (1 − q^k)² (1 − q^{11k})² = Σ a(n) qⁿ` is the unique normalised cusp form of weight 2
and level 11. For every prime p,

    p + 1 − #E(F_p) = a(p).

This was proved by Eichler in 1954 and is the first case of the modularity theorem.
`Challenge.lean` (about 30 lines of definitions) is the only file that needs human review.

## What is proved here

| File | Content | Status |
|---|---|---|
| `Challenge.lean` | Definitions, `Statement`, `StatementUpTo N`, `theorem main : Statement` | `main` is `sorry`: the full theorem is **not** formalised |
| `Verified.lean` | `upTo_100 : StatementUpTo 100` | proved |
| `Tests.lean` | 15 tests of the definitions and hypotheses | proved |
| `CrossCheck.lean` | For primes p ≠ 11, `pointCount p` equals the number of points of the curve in Mathlib's own sense (`WeierstrassCurve.Affine.Point`) | proved |
| `Audit.lean` | `#print axioms` for every result | see below |

`upTo_100` computes the coefficients on integer lists, proves that computation correct against
the power series definition, and lets the kernel evaluate the point counts directly from the
definition (`decide +kernel`, no `native_decide`).

Axiom audit, from the actual build: `main` depends on `sorryAx`; every other listed theorem
depends only on `propext`, `Classical.choice`, `Quot.sound`.

## Design choices in the statement

* `pointCount p` counts solutions in `ZMod p` and adds one for the point at infinity. At p = 11 the
  curve is singular and the singular point is counted once; with that convention the equation also
  holds at 11 (`11 + 1 − 11 = 1 = a 11`), so the statement has no exception.
* `a n` is defined with the product cut off at k = n. `Tests.a_eq_coeff_of_le` proves that any larger
  cut-off gives the same coefficient.
* Primality is needed: `Tests.fails_at_4`. (The equation happens to hold at p = 15; that is a
  coincidence, not part of the claim.)
* `Nat.card` is used so that the definition needs no finiteness instance; it is 0 for an infinite
  type, which only arises at p = 0, excluded by primality.

## Relation to other formalisations

google-deepmind/formal-conjectures (commit 384a0d0) states the general modularity theorem in
`FormalConjectures/Wikipedia/ModularityConjecture.lean`, through Mathlib's `CuspForm` and
`WeierstrassCurve.LFunction`. Our statement is the special case E = 11a3 with the cusp form written
as an explicit product. An equivalence between the two is **not** proved here: it would need the
fact that this product is a cusp form of level 11, which Mathlib does not have.

## Acceptance of a future proof

A solution goes in `Solution.lean` and restates `Modularity11a.main` with the same type.
`comparator.json` is the configuration for leanprover/comparator. Comparator itself was not run
here (it needs `landrun` and `lean4export`); the check used was `#print axioms`.

## Build

Lean 4.37.1, Mathlib v4.37.1 (commit 58f6e1abec, pinned in `lake-manifest.json`).

```bash
lake exe cache get
```

```bash
lake build
```

The full build of both parts takes a few minutes on top of the Mathlib cache; most of it is `upTo_100`.
