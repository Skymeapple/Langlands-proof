"""Finite universe: every elliptic curve y^2 = x^3 + A x + B over F_p, for a range of primes.

All invariants are exact integers computed by brute force from the definition.  Two are
derived from others by a formula: t = p + 1 - N and e1 = N / e2.  Every other invariant is
computed by its own independent method, so a relation between them is a finding about the
universe and not a tautology.
"""
from math import lcm

VOCAB = {
    "p": "the prime; the curve is over F_p",
    "A": "coefficient A in y^2 = x^3 + A x + B, as an integer in [0, p)",
    "B": "coefficient B, as an integer in [0, p)",
    "N": "number of points on the curve over F_p, including the point at infinity (brute force count)",
    "t": "trace of Frobenius, defined as p + 1 - N",
    "Nt": "number of points on the quadratic twist y^2 = x^3 + A d^2 x + B d^3, d the least non-square (brute force count)",
    "n2": "number of roots of x^3 + A x + B in F_p (0, 1 or 3)",
    "e1": "the group of points is Z/e1 x Z/e2 with e1 dividing e2 (from point orders under the group law)",
    "e2": "exponent of the group of points (lcm of point orders)",
    "tor3": "number of points P with 3P = 0 (1, 3 or 9), from the group law",
    "j": "j-invariant 1728 * 4A^3 / (4A^3 + 27B^2), as an integer in [0, p)",
    "chiD": "Legendre symbol of the discriminant -16(4A^3 + 27B^2) modulo p (+1 or -1)",
    "hasse": "Hasse invariant: coefficient of x^(p-1) in (x^3 + A x + B)^((p-1)/2), as an integer in [0, p)",
    "nj": "number of curves in this universe over the same F_p with the same j-invariant",
}


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def points(A, B, p):
    sq = {}
    for y in range(p):
        sq.setdefault(y * y % p, []).append(y)
    return [(x, y) for x in range(p) for y in sq.get((x * x * x + A * x + B) % p, [])]


def add(P, Q, A, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def order(P, A, p):
    n, Q = 1, P
    while Q is not None:
        Q = add(Q, P, A, p)
        n += 1
    return n


def polypow_coeff(A, B, p):
    """Coefficient of x^(p-1) in (x^3 + A x + B)^((p-1)/2) mod p."""
    poly = [1]
    base = [B, A, 0, 1]
    for _ in range((p - 1) // 2):
        new = [0] * (len(poly) + 3)
        for i, c in enumerate(poly):
            for k, b in enumerate(base):
                new[i + k] = (new[i + k] + c * b) % p
        poly = new
    return poly[p - 1] if p - 1 < len(poly) else 0


def invariants(A, B, p):
    pts = points(A, B, p)
    N = len(pts) + 1
    d = next(x for x in range(2, p) if legendre(x, p) == -1)
    Nt = len(points(A * d * d % p, B * d * d * d % p, p)) + 1
    orders = [order(P, A, p) for P in pts]
    e2 = lcm(1, *orders)
    tor3 = 1 + sum(1 for o in orders if o == 3)
    disc4 = (4 * A ** 3 + 27 * B ** 2) % p
    j = 1728 * 4 * A ** 3 * pow(disc4, -1, p) % p
    return {
        "p": p, "A": A, "B": B, "N": N, "t": p + 1 - N, "Nt": Nt,
        "n2": sum(1 for x in range(p) if (x ** 3 + A * x + B) % p == 0),
        "e1": N // e2, "e2": e2, "tor3": tor3, "j": j,
        "chiD": legendre(-16 * disc4, p), "hasse": polypow_coeff(A, B, p),
    }


def build_universe(primes):
    out = []
    for p in primes:
        rows = [invariants(A, B, p) for A in range(p) for B in range(p)
                if (4 * A ** 3 + 27 * B ** 2) % p]
        count = {}
        for r in rows:
            count[r["j"]] = count.get(r["j"], 0) + 1
        for r in rows:
            r["nj"] = count[r["j"]]
            assert r["N"] % r["e2"] == 0
            out.append((("E", r["p"], r["A"], r["B"]), r))
    return out


TRAIN_PRIMES = [5, 7, 11, 13, 17, 19, 23]
HOLDOUT_PRIMES = [29, 31, 37, 41]

if __name__ == "__main__":
    U = build_universe(TRAIN_PRIMES)
    print(len(U), "curves;", U[0][1])
