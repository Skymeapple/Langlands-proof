# Conjecture loop over elliptic curves mod p

A loop that proposes statements, checks each one exhaustively and exactly, records every failure
with a witness, and writes the next round against that record.

**Every accepted statement is a theorem about the finite universe below and nothing more.**

## Universe

Training: all 1448 elliptic curves y² = x³ + Ax + B over F_p for p ∈ {5, 7, 11, 13, 17, 19, 23}.
Hold-out: all 4714 such curves for p ∈ {29, 31, 37, 41}.

Fourteen exact integer invariants per curve (`universe.py`), computed by brute force. Two are
derived by formula (t = p + 1 − N, e1 = N / e2); the rest each come from their own definition: point count, point count of the twist, group structure from the group law, number
of 3-torsion points, roots of the cubic, j-invariant, discriminant symbol, Hasse invariant, and so on.

## Roles

* **Verifier** (`verifier.py`): whitelisted expression parser, exact arithmetic, no execution of
  proposed text. Acceptance criteria are in its docstring. Validated before use on known theorems,
  known falsehoods and malicious input (`validate_verifier.py`).
* **Generator**: the proposals in `proposals/round_*.json` were written by an AI model, one round at
  a time, each round after reading the verdicts of the previous one. There is no automated model
  call in this folder; `run.py` only verifies. The generator never judges its own output.
* **Memory**: `ledger.jsonl` holds all 62 attempts with verdict, witness and domain.

## Result

| Round | Accepted | Refuted | Rejected as uninteresting |
|---|---|---|---|
| 1 | 14 | 6 | 4 |
| 2 | 18 | 4 | 3 |
| 3 | 4 | 5 | 4 |

36 accepted on the training universe; 35 of them also hold on the hold-out. The one that does not
is `e1 <= 4`: true for p ≤ 23, false at larger p. It is kept in the ledger as an example of why the
domain must travel with the statement.

What the accepted statements are:

* **Rediscoveries of known theorems** (most of them): Hasse invariant ≡ trace mod p; supersingular
  ⇒ trace 0; supersingularity of j = 0 for p ≡ 2 mod 3 and of j = 1728 for p ≡ 3 mod 4; the
  discriminant symbol against the number of roots (Stickelberger); e1 | p − 1 (Weil pairing);
  the group structure of supersingular curves; twist point counts.
* **Short consequences of those**, e.g. t ≡ 2 mod e1, e1² | t² − 4p.
* **One statement not recognised from a reference, then proved by hand**: `abs(t - 2) <= e2`,
  and its corollary `abs(t) <= e2 + 2`, where the group is Z/e1 × Z/e2 with e1 | e2.

  Proof for every elliptic curve over F_p. Write e2 = k·e1, so N = k·e1². The Weil pairing gives
  e1 | p − 1, hence t = p + 1 − N ≡ 2 mod e1; write t − 2 = m·e1. Then
  4p − t² = 4N − (t − 2)², and 4p − t² > 0 by Hasse (p is not a square), so m² < 4k. If |m| ≥ k + 1
  then (k + 1)² < 4k, i.e. (k − 1)² < 0, impossible. So |m| ≤ k and |t − 2| ≤ k·e1 = e2.

  It is an elementary consequence of standard facts and is probably folklore; no literature search
  was done, so no claim of novelty is made.

## Honest limits

* The loop mostly returned known results. That is the expected outcome on a classical universe.
* "New" in the acceptance criteria means a new truth profile within this run, not new to mathematics.
* The novelty test was revised once, after round 1: it used the slack profile for every operator,
  which made all unconditional identities duplicates of each other. The fix is documented in
  `verifier.py`. Truth verdicts were not affected; all rounds were re-run under the final rule.
* The support threshold (20 curves) rejects some true conditional statements with rare hypotheses.
* Three rounds by one generator is a demonstration, not a measurement of the loop's yield.

## Run

```bash
python validate_verifier.py
```

```bash
python run.py
```
