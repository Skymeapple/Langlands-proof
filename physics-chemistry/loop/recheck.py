"""Check the proofs again with programs other than the one that produced them. Used by CI; slow.

  python3 recheck.py replay        leanchecker: replay every declaration of this repository in a fresh Lean kernel
  python3 recheck.py kernel2       nanoda (an independent kernel, in Rust): all theorems of proved tasks,
                                   with everything they use, down to the three standard axioms
Both programs are part of the Lean distribution.
"""
import json, pathlib, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
PC, FORMAL = HERE.parent, HERE.parent.parent / "formal"
MODULES = [f"{d}.{f.stem}" for d in ("PhysChem", "Modularity32") for f in sorted((FORMAL / d).glob("*.lean"))]
EXTRA = [("Modularity32.CuspForm", "Modularity32.modularity")]


def sh(*a, **k):
    return subprocess.run(a, cwd=FORMAL, **k)


def replay(batch=1):  # leanchecker works on its modules in parallel, each with its own copy of Mathlib in memory
    ok = True
    for i in range(0, len(MODULES), batch):
        ms = MODULES[i:i + batch]
        good = sh("lake", "env", "leanchecker", *ms).returncode == 0
        print("PASS" if good else "FAIL", *ms, flush=True)
        ok &= good
    return ok


def kernel2(batch=40):
    ts = [t for t in json.loads((PC / "tasks.json").read_text())["tasks"] if t["status"] == "proved"]
    pairs = [(t["module"], n) for t in ts for n in t["theorems"]] + EXTRA
    prefix = pathlib.Path(sh("lean", "--print-prefix", capture_output=True, text=True, check=True).stdout.strip())
    mods, ok = sorted({m for m, _ in pairs}), True
    names = list(dict.fromkeys(n for _, n in pairs))
    with tempfile.TemporaryDirectory() as d:
        export, conf = pathlib.Path(d) / "export.ndjson", pathlib.Path(d) / "conf.json"
        conf.write_text(json.dumps({"export_file_path": str(export), "unpermitted_axiom_hard_error": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "nat_extension": True,
            "string_extension": True, "num_threads": 2, "stack_size_bytes": 1 << 28}))
        for i in range(0, len(names), batch):
            part = names[i:i + batch]
            with export.open("w") as f:
                good = sh("lake", "env", str(prefix / "bin/leanexport"), *mods, "--", *part, stdout=f).returncode == 0
            good = good and sh(str(prefix / "bin/nanoda_bin"), str(conf)).returncode == 0
            print("PASS" if good else "FAIL", f"second kernel, {len(part)} theorems from {part[0]}", flush=True)
            ok &= good
    return ok


if __name__ == "__main__":
    sys.exit(0 if {"replay": replay, "kernel2": kernel2}[sys.argv[1]]() else 1)
