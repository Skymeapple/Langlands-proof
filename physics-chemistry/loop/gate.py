"""The gate of the research loop. A cycle counts only if this passes.

  python3 gate.py --note "what this cycle did" [--physlib PATH] [--dry]

Runs, in this order: full lake build; no sorry / native_decide / axiom in PhysChem or Modularity32;
axiom audit of every task marked proved (check.py); no task lost its "proved" status and no proved
claim or theorem list was altered since the last commit; no proved statement, nor any definition it uses, differs
from any earlier commit (fingerprint.py); the reaction-network survivors re-tested
on a hold-out sample never used before. Appends one line to cycles.jsonl. Exit 0 pass, 1 fail.
"""
import argparse, datetime, json, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
PC, FORMAL = HERE.parent, HERE.parent.parent / "formal"
LOG = HERE / "cycles.jsonl"
FORBIDDEN = re.compile(r"\bsorry\b|\bnative_decide\b|^\s*(private |protected )?axiom\b|\bopaque\b|skipKernelTC", re.M)


def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1; i += 2
        elif depth and s.startswith("-/", i):
            depth -= 1; i += 2
        elif not depth and s.startswith("--", i):
            i = s.find("\n", i) if "\n" in s[i:] else len(s)
        else:
            if not depth:
                out.append(s[i])
            i += 1
    return "".join(out)


def build():
    r = subprocess.run(["lake", "build"], cwd=FORMAL, capture_output=True, text=True)
    return r.returncode == 0, "" if r.returncode == 0 else (r.stdout + r.stderr)[-1500:]


def scan():
    bad = [str(f.relative_to(FORMAL)) for d in ("PhysChem", "Modularity32") for f in (FORMAL / d).glob("*.lean")
           if FORBIDDEN.search(strip_comments(f.read_text()))]
    return not bad, ", ".join(bad)


def audit(physlib):
    r = subprocess.run([sys.executable, str(PC / "check.py"), *(["--physlib", physlib] if physlib else [])],
                       capture_output=True, text=True)
    return r.returncode == 0, "" if r.returncode == 0 else (r.stdout + r.stderr)[-1500:]


def no_regression():
    r = subprocess.run(["git", "show", "HEAD:./tasks.json"], cwd=PC, capture_output=True, text=True)
    if r.returncode:
        return False, "cannot read committed tasks.json: " + r.stderr.strip()
    new = {t["id"]: t for t in json.loads((PC / "tasks.json").read_text())["tasks"]}
    bad = []
    for t in json.loads(r.stdout)["tasks"]:
        n = new.get(t["id"])
        if n is None:
            bad.append(f"{t['id']} deleted")
        elif t["status"] == "proved" and (n["status"] != "proved" or n["claim"] != t["claim"]
                                          or not set(t["theorems"]) <= set(n["theorems"])):
            bad.append(f"{t['id']} weakened")
    return not bad, "; ".join(bad)


def statements():
    sys.path.insert(0, str(HERE))
    import fingerprint
    try:
        return fingerprint.run()
    except RuntimeError as e:
        return False, str(e)


def fresh_holdout(seed):
    sys.path.insert(0, str(PC / "crn-loop"))
    from networks import holdout, invariants
    claims = [json.loads(l) for l in (PC / "crn-loop/survivors.jsonl").open()]
    claims = [c["statement"] for c in claims if c["holdout"] == "holds"]

    def parse(st):
        m = re.fullmatch(r"(\w+) <= ([\w+ ]+?)(?:  given (\w+))?", st)
        if m:
            x, rhs, g = m[1], m[2].split(" + "), m[3]
            return lambda i, b: (g and not b[g]) or i[x] <= sum(i[k] for k in rhs)
        m = re.fullmatch(r"([\w& ]+) => (\w+)", st)
        hyp = m[1].split(" & ")
        return lambda i, b: not all(b[h] for h in hyp) or b[m[2]]
    tests = {s: parse(s) for s in claims}
    broken = {}
    for net in holdout(3000, seed):
        i, b = invariants(net)
        for s, f in tests.items():
            if s not in broken and not f(i, b):
                broken[s] = net
    return broken, len(claims)


def new_proofs(past, ok, proved):
    """Proofs confirmed by this cycle: counted from the last cycle that passed, and 0 if this one fails."""
    if not ok:
        return 0
    passed = [c["proved"] for c in past if c["gate"] == "pass"]
    return proved - passed[-1] if passed else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--note", required=True)
    ap.add_argument("--physlib")
    ap.add_argument("--dry", action="store_true", help="do not write cycles.jsonl")
    a = ap.parse_args()
    past = [json.loads(l) for l in LOG.open()] if LOG.exists() else []
    n = len(past) + 1
    results = {}
    for name, f in (("build", build), ("scan", scan), ("audit", lambda: audit(a.physlib)),
                    ("no_regression", no_regression), ("statements", statements)):
        ok, msg = f()
        results[name] = ok
        print(f"{'PASS' if ok else 'FAIL'} {name}" + (f"\n{msg}" if msg else ""))
        if name == "build" and not ok:
            break
    # A survivor that breaks is a finding about the loop's statements, not a gate failure.
    broken, tested = fresh_holdout(seed=1000 + n)
    for s, net in broken.items():
        print("NEWLY REFUTED", s, net)
    tasks = json.loads((PC / "tasks.json").read_text())["tasks"]
    proved = sum(t["status"] == "proved" for t in tasks)
    ok = len(results) == 5 and all(results.values())
    new = new_proofs(past, ok, proved)
    rec = dict(cycle=n, utc=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
               gate="pass" if ok else "fail", checks=results, proved=proved, tasks=len(tasks),
               new_proofs=new, survivors_retested=tested,
               newly_refuted=sorted(broken), note=a.note)
    print(json.dumps(rec))
    if not a.dry:
        with LOG.open("a") as f:
            f.write(json.dumps(rec) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
