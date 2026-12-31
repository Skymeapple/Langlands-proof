"""Conjecture -> exact verification -> refutation with witness -> memory -> next round.

Proposals are read from proposals/round_*.json in order.  Every attempt, accepted or not, is
appended to ledger.jsonl (the memory the next round is written against).  Statements accepted
on the training universe are then re-checked on a hold-out universe of larger primes.
"""
import glob
import json

from universe import HOLDOUT_PRIMES, TRAIN_PRIMES, build_universe
from verifier import text_of, verify

train = build_universe(TRAIN_PRIMES)
holdout = build_universe(HOLDOUT_PRIMES)
domain = "all %d elliptic curves y^2 = x^3 + Ax + B over F_p, p in %s" % (len(train), TRAIN_PRIMES)
hold_domain = "all %d such curves for p in %s" % (len(holdout), HOLDOUT_PRIMES)

seen, ledger, stats = {}, [], {}
for path in sorted(glob.glob("proposals/round_*.json")):
    rnd = int(path.split("_")[-1].split(".")[0])
    for c in json.load(open(path)):
        v = verify(c, train, seen)
        rec = {"round": rnd, "statement": text_of(c), "status": v["status"], "reason": v["reason"],
               "support": v.get("support"), "rationale": c.get("why", ""), "domain": domain}
        if v["status"] == "refuted":
            rec["n_counterexamples"] = v["n_counterexamples"]
            rec["counterexample"] = v["counterexample"]
        if v["status"] == "accepted":
            h = verify(c, holdout)
            rec["holdout"] = {"domain": hold_domain, "status": "holds" if h["status"] != "refuted" else "FAILS",
                              "support": h.get("support"), "counterexample": h.get("counterexample")}
        ledger.append(rec)
        stats.setdefault(rnd, {}).setdefault(v["status"], 0)
        stats[rnd][v["status"]] += 1

with open("ledger.jsonl", "w") as f:
    for rec in ledger:
        f.write(json.dumps(rec) + "\n")
json.dump({"train_domain": domain, "holdout_domain": hold_domain, "per_round": stats,
           "total": len(ledger),
           "accepted": sum(r["status"] == "accepted" for r in ledger),
           "accepted_and_survive_holdout": sum(r.get("holdout", {}).get("status") == "holds" for r in ledger)},
          open("stats.json", "w"), indent=1)
for rec in ledger:
    tail = ""
    if rec["status"] == "refuted":
        ce = rec["counterexample"]
        tail = "  x%d e.g. p=%d A=%d B=%d" % (rec["n_counterexamples"], ce["p"], ce["A"], ce["B"])
    elif rec["status"] == "accepted":
        tail = "  support=%d holdout=%s" % (rec["support"], rec["holdout"]["status"])
    else:
        tail = "  (" + rec["reason"] + ")"
    print("r%d %-13s %s%s" % (rec["round"], rec["status"], rec["statement"], tail))
print(json.dumps(stats))
