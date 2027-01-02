"""Exact structural invariants of small reaction networks.

A network is (n, reactions), reactions = tuple of (src, tgt), complexes = tuples of naturals.
All arithmetic is exact (Fractions, or z3 rationals for strict positivity questions).
"""
from fractions import Fraction
from itertools import combinations, product
import random
import z3


def rank(rows):
    rows = [[Fraction(v) for v in r] for r in rows]
    rk = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for i in range(rk + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def positive_kernel(vectors):
    """Is there x > 0 with sum x_i v_i = 0?"""
    s = z3.Solver()
    x = [z3.Real(f"x{i}") for i in range(len(vectors))]
    s.add(*[v > 0 for v in x])
    for c in range(len(vectors[0])):
        s.add(z3.Sum([x[i] * vectors[i][c] for i in range(len(x))]) == 0)
    r = s.check()
    if r == z3.unknown:
        raise RuntimeError("z3 returned unknown")
    return r == z3.sat


def nonneg_law_on(vectors, support):
    """Is there a nonzero w >= 0 supported in `support`, orthogonal to all reaction vectors?"""
    s = z3.Solver()
    w = {i: z3.Real(f"w{i}") for i in support}
    s.add(*[v >= 0 for v in w.values()], z3.Sum(list(w.values())) == 1)
    for v in vectors:
        s.add(z3.Sum([w[i] * v[i] for i in support]) == 0)
    r = s.check()
    if r == z3.unknown:
        raise RuntimeError("z3 returned unknown")
    return r == z3.sat


def invariants(net):
    n, rx = net
    cx = sorted({c for r in rx for c in r})
    idx = {c: i for i, c in enumerate(cx)}
    m = len(cx)
    reach = [[i == j for j in range(m)] for i in range(m)]
    und = [[i == j for j in range(m)] for i in range(m)]
    for a, b in rx:
        reach[idx[a]][idx[b]] = und[idx[a]][idx[b]] = und[idx[b]][idx[a]] = True
    for M in (reach, und):
        for k in range(m):
            for i in range(m):
                if M[i][k]:
                    M[i] = [x or y for x, y in zip(M[i], M[k])]
    link = len({tuple(row) for row in und})
    strong = {frozenset(j for j in range(m) if reach[i][j] and reach[j][i]) for i in range(m)}
    term = sum(all(reach[j][i] for i in c for j in range(m) if reach[i][j]) for c in strong)
    vec = [tuple(b[i] - a[i] for i in range(n)) for a, b in rx]
    s = rank(vec)
    species_vec = [tuple(v[i] for v in vec) for i in range(n)]
    siphons = [P for k in range(1, n + 1) for P in combinations(range(n), k)
               if all(any(a[i] for i in P) for a, b in rx if any(b[i] for i in P))]
    minimal = [P for P in siphons if not any(set(Q) < set(P) for Q in siphons)]
    ints = dict(n=n, m=m, r=len(rx), l=link, t=term, sc=len(strong), s=s, delta=m - link - s)
    R = set(rx)
    bools = dict(
        reversible=all((b, a) in R for a, b in rx),
        weakly_reversible=len(strong) == link,
        conservative=positive_kernel(species_vec),
        consistent=positive_kernel(vec),
        deficiency_zero=ints["delta"] == 0,
        t_eq_l=term == link,
        full_rank=s == n,
        no_critical_siphon=all(nonneg_law_on(vec, P) for P in minimal),
        no_siphon=not siphons,
        monomolecular=all(sum(c) <= 1 for c in cx),
        has_inflow=any(sum(a) == 0 for a, b in rx),
        independent_reactions=s == len(rx),
    )
    return ints, bools


def uses_all(n, rx):
    return all(any(c[i] for r in rx for c in r) for i in range(n))


def canonical(n, rx):
    from itertools import permutations
    return min(tuple(sorted((tuple(a[i] for i in p), tuple(b[i] for i in p)) for a, b in rx))
               for p in permutations(range(n)))


def exhaustive():
    """Every network on n <= 2 species, molecularity <= 2, up to 3 reactions; and on 3 species,
    molecularity <= 1, up to 4 reactions. Up to renaming species."""
    for n, mol, kmax in ((1, 3, 3), (2, 2, 3), (3, 1, 4)):
        cx = [c for c in product(range(mol + 1), repeat=n) if sum(c) <= mol]
        arrows = [(a, b) for a in cx for b in cx if a != b]
        seen = set()
        for k in range(1, kmax + 1):
            for rx in combinations(arrows, k):
                if uses_all(n, rx):
                    c = canonical(n, rx)
                    if c not in seen:
                        seen.add(c)
                        yield (n, c)


def holdout(count, seed=20261231):
    """Random larger networks: 3-5 species, molecularity <= 3, 2-8 reactions. A third are made
    reversible and a third are built from cycles, so the structured cases are represented."""
    rng = random.Random(seed)
    out = 0
    while out < count:
        n = rng.randint(3, 5)
        pool = []
        for _ in range(rng.randint(2, 6)):
            c = [0] * n
            for _ in range(rng.randint(0, 3)):
                c[rng.randrange(n)] += 1
            pool.append(tuple(c))
        pool = sorted(set(pool))
        if len(pool) < 2:
            continue
        rx = set()
        kind = out % 3
        for _ in range(rng.randint(1, 4)):
            if kind == 2:
                cyc = rng.sample(pool, rng.randint(2, min(4, len(pool))))
                rx |= set(zip(cyc, cyc[1:] + cyc[:1]))
            else:
                a, b = rng.sample(pool, 2)
                rx |= {(a, b), (b, a)} if kind == 1 else {(a, b)}
        if uses_all(n, rx):
            out += 1
            yield (n, tuple(sorted(rx)))
