"""Step 2 of the loop: the verifier must accept known theorems and refute known falsehoods."""
from universe import TRAIN_PRIMES, build_universe
from verifier import verify

U = build_universe(TRAIN_PRIMES)
KNOWN_TRUE = [
    # 4p - t^2 is never 0, 1 or 2 (it is 0 or 3 mod 4 and p is prime), so the tight form is:
    ("Hasse bound, tight form", {"lhs": "t**2", "op": "<=", "rhs": "4*p - 3"}),
    ("point count of the twist", {"lhs": "N + Nt", "op": "==", "rhs": "2*p + 2"}),
    ("e1 * e2 = N (true by construction; checks the plumbing)", {"lhs": "e1 * e2", "op": "==", "rhs": "N"}),
]
KNOWN_FALSE = [
    ("point count is at most p + 1", {"lhs": "N", "op": "<=", "rhs": "p + 1"}),
    ("group is always cyclic", {"lhs": "e1", "op": "==", "rhs": "1"}),
    ("trace is always even", {"lhs": "t % 2", "op": "==", "rhs": "0"}),
    ("sharper than Hasse", {"lhs": "t**2", "op": "<=", "rhs": "3*p"}),
]
TRUE_BUT_REJECTED = [
    ("Hasse bound, slack form (never tight)", {"lhs": "t**2", "op": "<=", "rhs": "4*p - 1"}),
    ("a definition restated", {"lhs": "t", "op": "==", "rhs": "p + 1 - N", "when": "eq(p, 3)"}),
]
BAD_INPUT = [
    {"lhs": "__import__('os').system('true')", "op": "==", "rhs": "0"},
    {"lhs": "N.real", "op": "==", "rhs": "0"},
    {"lhs": "unknown_name", "op": "<=", "rhs": "0"},
    {"lhs": "N", "op": "!=", "rhs": "0"},
]
ok = True
for name, c in KNOWN_TRUE:
    v = verify(c, U); print("true :", v["status"], "-", name); ok &= v["status"] == "accepted"
for name, c in KNOWN_FALSE:
    v = verify(c, U); print("false:", v["status"], "-", name, v.get("counterexample")); ok &= v["status"] == "refuted"
for name, c in TRUE_BUT_REJECTED:
    v = verify(c, U); print("dull :", v["status"], "-", name, "-", v["reason"]); ok &= v["status"] == "uninteresting"
for c in BAD_INPUT:
    v = verify(c, U); print("bad  :", v["status"], "-", v["reason"]); ok &= v["status"] == "invalid"
print("VERIFIER VALIDATED" if ok else "VERIFIER FAILED VALIDATION")
raise SystemExit(0 if ok else 1)
