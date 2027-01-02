# Ramanujan graphs you can use without reading the proof

A (p+1)-regular graph is *Ramanujan* if every eigenvalue other than ±(p+1) has absolute value at
most 2√p. That is the best possible spectral gap for a large regular graph, which makes these
graphs optimal expanders: useful for error-correcting codes, network design, derandomisation and
fast-mixing random walks.

The Lubotzky–Phillips–Sarnak graphs X^{p,q} are explicit Ramanujan graphs. The proof that they are
Ramanujan uses the Ramanujan–Petersson conjecture for weight 2 cusp forms (Eichler, Deligne), a
proven part of the Langlands programme. This library is the interface: you get the graph and a
checker, and do not need the number theory.

```python
from lps import lps_graph, verify

g = lps_graph(5, 13)        # p, q distinct primes, both 1 mod 4
report = verify(g)          # re-checks every claimed property on this graph
g.edges()                   # list of (u, v)
g.adjacency_matrix()        # numpy array
```

## What `verify` checks

Exact (integer arithmetic): vertex count q(q²−1) or q(q²−1)/2, (p+1)-regular, symmetric, connected,
bipartite exactly when p is not a square mod q, no loops or multiple edges when q > 2√p, girth and
its published lower bound (optional).

Numerical (float64 eigensolver): the Ramanujan bound. The report gives the margin to the bound.
This is strong evidence for the specific graph, not a formal proof; the proof is the LPS theorem.

The checker can fail: `tests/test_lps.py` feeds it a 3-regular graph that is not Ramanujan and it
is rejected.

## Verified instances

`instances/` holds edge lists and `reports.json` for these graphs, all checks passing:

| p | q | vertices | degree | bipartite | largest nontrivial eigenvalue | bound 2√p | girth | diameter |
|---|---|---|---|---|---|---|---|---|
| 5 | 13 | 2184 | 6 | yes | 4.2497 | 4.4721 | 8 | 7 |
| 13 | 5 | 120 | 14 | yes | 4.0000 | 7.2111 | 4 | 3 |
| 5 | 17 | 4896 | 6 | yes | 4.3089 | 4.4721 | 8 | 9 |
| 17 | 5 | 120 | 18 | yes | 6.0000 | 8.2462 | 4 | 3 |
| 13 | 17 | 2448 | 14 | no | 7.0902 | 7.2111 | 6 | 4 |
| 17 | 13 | 1092 | 18 | no | 7.8509 | 8.2462 | 3 | 4 |
| 5 | 29 | 12180 | 6 | no | 4.4420 | 4.4721 | 9 | 8 |

## Limits

* Only p, q ≡ 1 mod 4. Other cases of the LPS and Morgenstern constructions are not implemented.
* The eigenvalue check is dense, so it is practical up to roughly 15 000 vertices.
* The construction is not formalised in Lean.

```bash
pip install numpy pytest
```

```bash
python -m pytest -q tests
```
