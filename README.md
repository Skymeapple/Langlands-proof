# Langlands-proof

Small, checkable pieces of work around the Langlands programme. Each folder states what is
proved, what is only computed, and what is not done.

| Folder | What it is | How it is checked |
|---|---|---|
| `formal/` | Lean 4: (1) a complete proof, for every prime, that point counts of y² = x³ − x equal the q-expansion coefficients of η(4z)²η(8z)², which is constructed as a weight 2 cusp form on Γ₀(32); (2) the same kind of statement for the curve 11a3, proved for primes up to 100 only | Lean kernel, three standard axioms only |
| `conjecture-loop/` | Conjecture, verify, refute, iterate loop over all elliptic curves over F_p for small p | Exhaustive exact check on a finite universe, plus a hold-out universe |
| `ramanujan/` | Library that builds LPS Ramanujan graphs (expanders whose optimality rests on a proven case of the Ramanujan conjecture) and re-checks their properties | Exact graph checks and a numerical eigenvalue check |
| `pilot-b/` | Inventory of which genus 2 curves over Q are known to be modular | See its README |

The three new folders are one instance each of: formalise a proven result, accumulate
machine-confirmed facts, and package a verified construction for use outside number theory.
