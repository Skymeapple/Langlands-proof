"""Automatic conjecture loop on reaction networks: generate, refute, prune, hold-out.

Grammar (enumerated completely, no hand-picked statements):
  A => C,  A & B => C      over the boolean properties
  x <= y,  x <= y + z      over the integer invariants, unconditionally or given one property
Survivors of the exhaustive universe are pruned when a simpler survivor implies them, then tested
on larger random networks. A survivor is an observation on these universes, not a theorem.
"""
import json
import sys
from itertools import combinations
from multiprocessing import Pool
from networks import exhaustive, holdout, invariants

SELF_CHECKS = [  # (network, expected facts), textbook values
    ((2, (((1, 0), (0, 1)), ((0, 1), (1, 0)))),
     dict(delta=0, reversible=True, conservative=True, consistent=True)),
    ((2, (((1, 0), (2, 0)), ((1, 1), (0, 2)), ((0, 1), (0, 0)))),  # Lotka-Volterra
     dict(delta=1, weakly_reversible=False, conservative=False, consistent=True)),
    ((1, (((0,), (1,)),)), dict(delta=0, consistent=False, no_siphon=True)),
]


def table(nets):
    with Pool(4) as p:
        return p.map(invariants, nets, chunksize=200)


def main():
    for net, want in SELF_CHECKS:
        i, b = invariants(net)
        got = {**i, **b}
        assert all(got[k] == v for k, v in want.items()), (net, want, got)
    U = list(exhaustive())
    H = list(holdout(6000))
    TU, TH = table(U), table(H)
    P = list(TU[0][1])
    I = list(TU[0][0])
    bit = {p: sum(1 << k for k, (_, b) in enumerate(TU) if b[p]) for p in P}
    hbit = {p: sum(1 << k for k, (_, b) in enumerate(TH) if b[p]) for p in P}
    first = lambda x: (x & -x).bit_length() - 1
    stats = dict(universe=len(U), holdout=len(H), generated=0, refuted=0, vacuous=0, pruned=0)
    ledger, kept = [], []

    def decide(name, hyp, bad, hbad, implied):
        stats["generated"] += 1
        if bad:
            stats["refuted"] += 1
            ledger.append(dict(statement=name, verdict="refuted", witness=U[first(bad)]))
        elif not hyp:
            stats["vacuous"] += 1
            ledger.append(dict(statement=name, verdict="vacuous"))
        elif implied:
            stats["pruned"] += 1
            ledger.append(dict(statement=name, verdict="pruned", implied_by=implied))
        else:
            ho = "fails" if hbad else "holds"
            kept.append(name)
            ledger.append(dict(statement=name, verdict="survivor", support=bin(hyp).count("1"),
                               holdout=ho, **({"holdout_witness": H[first(hbad)]} if hbad else {})))

    single = {}
    for a in P:
        for c in P:
            if a != c:
                bad = bit[a] & ~bit[c]
                single[a, c] = not bad
    def chain(a, c):
        return next((f"{a}=>{b}=>{c}" for b in P if b not in (a, c) and single[a, b]
                     and single[b, c] and not single[b, a] and not single[c, b]), None)
    for a in P:
        for c in P:
            if a != c:
                decide(f"{a} => {c}", bit[a], bit[a] & ~bit[c], hbit[a] & ~hbit[c], chain(a, c))
    good2 = {(a, b, c) for a, b in combinations(P, 2) for c in P if c not in (a, b)
             and not (bit[a] & bit[b] & ~bit[c])}
    for a, b in combinations(P, 2):
        for c in P:
            if c in (a, b):
                continue
            imp = None
            if single[a, c] or single[b, c]:
                imp = "a single hypothesis suffices"
            elif single[a, b] or single[b, a]:
                imp = "one hypothesis implies the other"
            else:
                for x, y in ((a, b), (b, a)):  # weaken one hypothesis, or strengthen conclusion
                    for w in P:
                        if w in (a, b, c):
                            continue
                        if single[x, w] and not single[w, x] and (tuple(sorted((w, y), key=P.index)) + (c,)) in good2:
                            imp = f"weaker hypothesis {w}"
                        if (a, b, w) in good2 and single[w, c] and not single[c, w]:
                            imp = f"stronger conclusion {w}"
            h, hh = bit[a] & bit[b], hbit[a] & hbit[b]
            decide(f"{a} & {b} => {c}", h, h & ~bit[c], hh & ~hbit[c], imp)

    full = (1 << len(U)) - 1
    base = {}
    forms = [((x,), (y,)) for x in I for y in I if x != y] + \
            [((x,), (y, z)) for x in I for y, z in combinations(I, 2) if x not in (y, z)]
    for lhs, rhs in forms:
        val = lambda i: sum(i[k] for k in rhs) - sum(i[k] for k in lhs)
        viol = sum(1 << k for k, (i, _) in enumerate(TU) if val(i) < 0)
        hv = sum(1 << k for k, (i, _) in enumerate(TH) if val(i) < 0)
        base[lhs, rhs] = (viol, hv)
    for lhs, rhs in forms:
        viol, hv = base[lhs, rhs]
        for g in [None] + P:
            h = full if g is None else bit[g]
            hh = (1 << len(H)) - 1 if g is None else hbit[g]
            imp = None
            if g and not viol:
                imp = "holds unconditionally"
            elif len(rhs) == 2 and any(not (base[lhs, (k,)][0] & h) for k in rhs):
                imp = "a shorter bound suffices"
            elif g:
                w = next((w for w in P if w != g and single[g, w] and not single[w, g]
                          and not (viol & bit[w])), None)
                imp = w and f"weaker hypothesis {w}"
            nm = f"{lhs[0]} <= {' + '.join(rhs)}" + (f"  given {g}" if g else "")
            decide(nm, h, viol & h, hv & hh, imp)

    surv = [e for e in ledger if e["verdict"] == "survivor"]
    stats["survivors"] = len(surv)
    stats["holdout_holds"] = sum(e["holdout"] == "holds" for e in surv)
    assert stats["generated"] == sum(stats[k] for k in ("refuted", "vacuous", "pruned", "survivors"))
    json.dump(stats, open("stats.json", "w"), indent=1)
    with open("survivors.jsonl", "w") as f:
        for e in surv:
            f.write(json.dumps(e) + "\n")
    with open("ledger.jsonl", "w") as f:
        for e in ledger:
            f.write(json.dumps(e) + "\n")
    print(json.dumps(stats))
    for e in surv:
        print(("  " if e["holdout"] == "holds" else "X ") + e["statement"], e["support"])


if __name__ == "__main__":
    sys.exit(main())
