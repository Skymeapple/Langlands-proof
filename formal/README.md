# Eichler's theorem for the curve 11a3, in Lean 4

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

The full build takes about two minutes on top of the Mathlib cache; nearly all of it is `upTo_100`.
