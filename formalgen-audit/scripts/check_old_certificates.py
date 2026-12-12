"""Compile Lean certificates and audit the axioms of every theorem they declare.

usage: python check_old_certificates.py LEAN_PROJECT_DIR OUTDIR CERT.lean [CERT.lean ...]

Each certificate is copied to OUTDIR with one `#print axioms` line appended per
theorem (names qualified by the enclosing namespaces), compiled with
`lake env lean`, and judged: it passes when Lean reports no error and every
theorem depends on no axiom outside propext, Classical.choice and Quot.sound.
"""
import json, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

proj, out = Path(sys.argv[1]), Path(sys.argv[2])
certs = [Path(p) for p in sys.argv[3:]]
out.mkdir(parents=True, exist_ok=True)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def theorem_names(text):
    stack, names = [], []
    for line in text.splitlines():
        m = re.match(r"\s*namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1)); continue
        m = re.match(r"\s*end\s+(\S+)\s*$", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop(); continue
        m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+(\S+)", line)
        if m:
            names.append(".".join(stack + [m.group(1)]))
    return names


def run(cert):
    tag = cert.parent.name + "_" + cert.stem
    text = cert.read_text()
    names = theorem_names(text)
    f = out / f"{tag}.lean"
    f.write_text(text + "\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n")
    t = time.time()
    r = subprocess.run(["lake", "env", "lean", str(f.resolve())], cwd=proj,
                       capture_output=True, text=True)
    log = r.stdout + r.stderr
    (out / f"{tag}.log").write_text(log)
    errors = len(re.findall(r": error", log))
    bad = sorted({a.strip() for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", log)
                  for a in m.group(1).split(",") if a.strip() not in ALLOWED})
    audited = sum(1 for n in names if re.search(r"'" + re.escape(n) + r"' (?:depends on axioms|does not depend on any axioms)", log))
    return {"certificate": str(cert), "theorems": len(names), "audited": audited,
            "errors": errors, "nonstandard_axioms": bad, "exit": r.returncode,
            "seconds": round(time.time() - t),
            "passed": r.returncode == 0 and errors == 0 and not bad and audited == len(names)}


with ThreadPoolExecutor(int(__import__("os").environ.get("JOBS", "2"))) as ex:
    res = list(ex.map(run, certs))
(out / "summary.json").write_text(json.dumps(res, indent=1))
for r in res:
    print(("PASS" if r["passed"] else "FAIL"), r["certificate"], r["theorems"], r["audited"],
          r["errors"], r["nonstandard_axioms"], f'{r["seconds"]}s')
