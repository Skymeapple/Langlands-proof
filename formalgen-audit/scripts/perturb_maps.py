"""Reproduce the paper's single-law perturbation test (Supplementary Methods 4.3)
on the archived sunflower-bamboo certificate.

For each map_i, every computed output (any constructor entry that is not a bare
copy x.cN / p.cN / numeral) is multiplied by 1.01. The file is recompiled and
we record which preserves_map_* theorems fail.

usage: python perturb_maps.py CERT.lean OUTDIR LEAN_PROJECT_DIR [JOBS]

Run -1 is the unmodified baseline.
"""
import json, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

cert, out, proj = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
src = cert.read_text().splitlines(keepends=True)
COPY = re.compile(r"^\s*(?:[xp]\.c\d+|\(?-?\d+(?:\s*:\s*ℝ)?\)?)\s*$")


def split_top(s):
    """Split on commas at bracket depth 0."""
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([⟨{":
            depth += 1
        elif ch in ")]⟩}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur); cur = ""
        else:
            cur += ch
    parts.append(cur)
    return parts


def perturb(line):
    head, body = line.split(":= ⟨", 1)
    body, tail = body.rsplit("⟩", 1)
    parts = split_top(body)
    changed = 0
    new = []
    for p in parts:
        if COPY.match(p):
            new.append(p)
        else:
            new.append(f" ((101 : ℝ) / 100 * ({p.strip()}))")
            changed += 1
    return head + ":= ⟨" + ",".join(new) + "⟩" + tail, changed


maps = {}
for i, l in enumerate(src):
    m = re.match(r"def map_(\d+) ", l)
    if m:
        maps[int(m.group(1))] = i


def run(k):
    lines = list(src)
    changed = 0
    if k >= 0:  # k == -1 is the unmodified baseline
        lines[maps[k]], changed = perturb(lines[maps[k]])
    f = out / f"Perturb{k}.lean"
    f.write_text("".join(lines))
    t = time.time()
    r = subprocess.run(["lake", "env", "lean", str(f.resolve())], cwd=proj,
                       capture_output=True, text=True)
    log = r.stdout + r.stderr
    (out / f"Perturb{k}.log").write_text(log)
    # map each error line number back to the enclosing theorem
    starts = [(i + 1, re.match(r"(?:theorem|lemma|def|noncomputable def) (\S+)", l).group(1))
              for i, l in enumerate(lines)
              if re.match(r"(?:theorem|lemma|def|noncomputable def) \S+", l)]
    failed = set()
    for m in re.finditer(r":(\d+):\d+: error", log):
        ln = int(m.group(1))
        owner = max((s for s in starts if s[0] <= ln), default=(0, "?"))[1]
        failed.add(owner)
    return {"map": k, "computed_outputs_scaled": changed, "exit": r.returncode,
            "seconds": round(time.time() - t), "failed_decls": sorted(failed)}


with ThreadPoolExecutor(int(sys.argv[4]) if len(sys.argv) > 4 else 2) as ex:
    res = list(ex.map(run, [-1] + sorted(maps)))
(out / "perturb_summary.json").write_text(json.dumps(res, indent=1))
for r in res:
    pm = [d for d in r["failed_decls"] if d.startswith("preserves_map_")]
    print(r["map"], r["computed_outputs_scaled"], r["exit"], r["seconds"], "preserves failed:", pm,
          "other failed:", len(r["failed_decls"]) - len(pm))
