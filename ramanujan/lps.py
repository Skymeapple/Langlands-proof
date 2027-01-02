"""Lubotzky-Phillips-Sarnak Ramanujan graphs X^{p,q}, with an independent check.

Why this exists: the proof that these graphs are Ramanujan uses the Ramanujan-Petersson
conjecture for weight 2 cusp forms (Eichler, Deligne), i.e. a proven piece of the Langlands
programme.  A user from coding theory or network design does not need that proof: build the
graph with `lps_graph`, then call `verify` to re-check every claimed property on the concrete
graph.

Reference: A. Lubotzky, R. Phillips, P. Sarnak, "Ramanujan graphs", Combinatorica 8 (1988).

Scope: p and q distinct primes, both congruent to 1 mod 4.
"""
from __future__ import annotations

import math
from collections import deque
from dataclasses import dataclass

import numpy as np


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    return all(n % d for d in range(2, math.isqrt(n) + 1))


def legendre(a: int, q: int) -> int:
    """Legendre symbol (a/q) for an odd prime q."""
    r = pow(a % q, (q - 1) // 2, q)
    return -1 if r == q - 1 else r


def four_square_generators(p: int) -> list[tuple[int, int, int, int]]:
    """All (a0,a1,a2,a3) with a0^2+a1^2+a2^2+a3^2 = p, a0 > 0 odd, a1,a2,a3 even.

    For p = 1 mod 4 there are exactly p + 1 of them (Jacobi's four square theorem).
    """
    r = math.isqrt(p)
    out = []
    for a0 in range(1, r + 1, 2):
        for a1 in range(-r, r + 1):
            if a1 % 2:
                continue
            for a2 in range(-r, r + 1):
                if a2 % 2:
                    continue
                rest = p - a0 * a0 - a1 * a1 - a2 * a2
                if rest < 0:
                    continue
                a3 = math.isqrt(rest)
                if a3 * a3 != rest or a3 % 2:
                    continue
                out.append((a0, a1, a2, a3))
                if a3:
                    out.append((a0, a1, a2, -a3))
    return out


def _normalize(m: tuple[int, int, int, int], q: int) -> tuple[int, int, int, int]:
    """Canonical representative of a 2x2 matrix up to scalars (an element of PGL2(F_q))."""
    lead = next(x for x in m if x % q)
    inv = pow(lead, -1, q)
    return tuple(x * inv % q for x in m)


def _mul(x, y, q):
    a, b, c, d = x
    e, f, g, h = y
    return ((a * e + b * g) % q, (a * f + b * h) % q, (c * e + d * g) % q, (c * f + d * h) % q)


@dataclass
class Graph:
    """A simple undirected regular graph given by sorted adjacency lists."""

    p: int
    q: int
    adj: list[list[int]]
    labels: list[tuple[int, int, int, int]]  # vertex -> element of PGL2(F_q)

    @property
    def n(self) -> int:
        return len(self.adj)

    def edges(self) -> list[tuple[int, int]]:
        return [(u, v) for u, nb in enumerate(self.adj) for v in nb if u < v]

    def adjacency_matrix(self) -> np.ndarray:
        a = np.zeros((self.n, self.n))
        for u, nb in enumerate(self.adj):
            for v in nb:
                a[u, v] += 1
        return a


def lps_graph(p: int, q: int) -> Graph:
    """Build X^{p,q}: the Cayley graph of PSL2(F_q) (if p is a square mod q) or PGL2(F_q)
    (otherwise) with respect to the p + 1 generators coming from sums of four squares."""
    if not (is_prime(p) and is_prime(q) and p != q and p % 4 == 1 and q % 4 == 1):
        raise ValueError("need distinct primes p, q, both congruent to 1 mod 4")
    i = next(x for x in range(2, q) if x * x % q == q - 1)
    gens = [
        _normalize(((a0 + i * a1) % q, (a2 + i * a3) % q, (-a2 + i * a3) % q, (a0 - i * a1) % q), q)
        for a0, a1, a2, a3 in four_square_generators(p)
    ]
    identity = (1, 0, 0, 1)
    index = {identity: 0}
    labels = [identity]
    adj: list[list[int]] = []
    queue = deque([identity])
    while queue:
        x = queue.popleft()
        row = []
        for g in gens:
            y = _normalize(_mul(x, g, q), q)
            if y not in index:
                index[y] = len(labels)
                labels.append(y)
                queue.append(y)
            row.append(index[y])
        adj.append(sorted(row))
    return Graph(p, q, adj, labels)


def _bfs(adj, src=0):
    dist = [-1] * len(adj)
    dist[src] = 0
    queue = deque([src])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def girth(adj) -> int:
    """Exact girth by BFS from every vertex (the graphs here are vertex transitive, but this
    function does not assume it)."""
    best = math.inf
    for s in range(len(adj)):
        dist = [-1] * len(adj)
        parent = [-1] * len(adj)
        dist[s] = 0
        queue = deque([s])
        while queue:
            u = queue.popleft()
            if 2 * dist[u] + 1 >= best:
                break
            for v in adj[u]:
                if dist[v] < 0:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    queue.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return int(best)


def verify(g: Graph, compute_girth: bool = False) -> dict:
    """Re-check the published properties of X^{p,q} on the graph itself.

    Exact checks (integer arithmetic): vertex count, simple, symmetric, (p+1)-regular,
    connected, bipartite or not.
    Numerical check (float64 symmetric eigensolver): every eigenvalue other than +-(p+1)
    has absolute value at most 2*sqrt(p).  `spectral_margin` is the distance to the bound;
    eigensolver error for these matrices is of order 1e-12, so a margin far above that is
    conclusive in practice, but it is not a formal proof.
    """
    p, q, adj, n = g.p, g.q, g.adj, g.n
    k = p + 1
    square = legendre(p, q) == 1
    expected_n = q * (q * q - 1) // (2 if square else 1)
    simple = all(len(set(nb)) == len(nb) and u not in nb for u, nb in enumerate(adj))
    symmetric = all(u in adj[v] for u, nb in enumerate(adj) for v in nb)
    regular = all(len(nb) == k for nb in adj)
    dist = _bfs(adj)
    connected = min(dist) >= 0
    bipartite = all((dist[u] + dist[v]) % 2 == 1 for u, nb in enumerate(adj) for v in nb)
    eig = np.linalg.eigvalsh(g.adjacency_matrix())
    nontrivial = eig[np.abs(np.abs(eig) - k) > 1e-8]
    lam = float(np.max(np.abs(nontrivial)))
    bound = 2 * math.sqrt(p)
    trivial_count = len(eig) - len(nontrivial)
    report = {
        "p": p, "q": q, "n": n, "degree": k,
        "n_matches_theory": n == expected_n,
        "simple": simple, "symmetric": symmetric, "regular": regular, "connected": connected,
        "bipartite": bipartite, "bipartite_matches_theory": bipartite == (not square),
        "trivial_eigenvalues": trivial_count,
        "trivial_count_ok": trivial_count == (2 if bipartite else 1),
        "lambda": lam, "ramanujan_bound": bound, "spectral_margin": bound - lam,
        "ramanujan": lam <= bound,
        "diameter": max(dist),
    }
    if compute_girth:
        report["girth"] = girth(adj)
        # LPS: girth >= 2 log_p q (non-bipartite), >= 4 log_p q - log_p 4 (bipartite)
        lower = 4 * math.log(q, p) - math.log(4, p) if bipartite else 2 * math.log(q, p)
        report["girth_lower_bound"] = lower
        report["girth_ok"] = report["girth"] >= lower - 1e-9
    checks = ["n_matches_theory", "symmetric", "regular", "connected",
              "bipartite_matches_theory", "trivial_count_ok", "ramanujan"]
    if q * q > 4 * p:  # LPS: no loops or multiple edges once q > 2 sqrt(p)
        checks.append("simple")
    if compute_girth:
        checks.append("girth_ok")
    report["all_checks_pass"] = all(report[c] for c in checks)
    return report
