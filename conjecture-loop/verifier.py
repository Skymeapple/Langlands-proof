"""Exact verifier for conjectures over a finite universe.  Independent of whoever proposes.

A conjecture is {"when": expr (optional), "lhs": expr, "op": "<=" | ">=" | "==", "rhs": expr}.
Expressions are parsed with a whitelisted AST walker and evaluated in exact arithmetic
(int / Fraction); nothing proposed is ever executed as code.

Acceptance criteria (fixed before any proposal was written):
  1. TRUE: the relation holds on every object where `when` is non-zero.
  2. SUPPORT: `when` is non-zero on at least MIN_SUPPORT objects.
  3. NON-DEGENERATE:
       <= / >= : equality somewhere and strict inequality somewhere on the support;
       ==      : at least one side takes two different values on the support, or, if there
                 is a `when`, the relation fails somewhere outside the support.
  4. NEW: (support, profile) differs from every statement accepted before, where the profile
     is the slack on each object for <= / >= and the left-hand value on each object for ==.
     (Revised once, after round 1: the original profile was the slack for every operator,
     which made all unconditional identities count as duplicates of each other.  The change
     affects only this novelty test; no truth verdict changed.)
An accepted statement is a theorem about this universe only.
"""
import ast
from fractions import Fraction

MIN_SUPPORT = 20
OPS = ("<=", ">=", "==")
FUNCS = {
    "min": min, "max": max, "abs": abs,
    "eq": lambda a, b: int(a == b), "ne": lambda a, b: int(a != b),
    "lt": lambda a, b: int(a < b), "le": lambda a, b: int(a <= b),
}


def ev(node, env):
    if isinstance(node, ast.Expression):
        return ev(node.body, env)
    if isinstance(node, ast.BinOp):
        l, r, op = ev(node.left, env), ev(node.right, env), node.op
        if isinstance(op, ast.Add): return l + r
        if isinstance(op, ast.Sub): return l - r
        if isinstance(op, ast.Mult): return l * r
        if isinstance(op, ast.Div):
            if r == 0: raise ValueError("division by zero")
            return Fraction(l) / Fraction(r)
        if isinstance(op, ast.Mod):
            if not (isinstance(l, int) and isinstance(r, int)) or r <= 0:
                raise ValueError("bad modulus")
            return l % r
        if isinstance(op, ast.Pow):
            if not (isinstance(r, int) and 0 <= r <= 4): raise ValueError("bad exponent")
            return l ** r
        raise ValueError("operator not allowed")
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        v = ev(node.operand, env)
        return -v if isinstance(node.op, ast.USub) else v
    if isinstance(node, ast.Call):
        name = getattr(node.func, "id", None)
        if name not in FUNCS or node.keywords: raise ValueError("call not allowed")
        return FUNCS[name](*[ev(a, env) for a in node.args])
    if isinstance(node, ast.Name):
        if node.id not in env: raise ValueError("unknown name " + node.id)
        return env[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    raise ValueError("syntax not allowed: " + type(node).__name__)


def safe_eval(expr, env):
    if len(expr) > 200: raise ValueError("expression too long")
    return ev(ast.parse(expr, mode="eval"), env)


def text_of(c):
    s = "%s %s %s" % (c["lhs"], c["op"], c["rhs"])
    return "if %s: %s" % (c["when"], s) if c.get("when") else s


def verify(c, universe, seen=None):
    """Return a verdict dict with status accepted | refuted | invalid | uninteresting."""
    if c.get("op") not in OPS:
        return {"status": "invalid", "reason": "bad operator"}
    support, slacks, lvals, rvals, counter, fails_outside = [], [], set(), set(), [], False
    lprofile = []
    try:
        for i, (_obj, iv) in enumerate(universe):
            lv, rv = safe_eval(c["lhs"], iv), safe_eval(c["rhs"], iv)
            s = Fraction(rv) - Fraction(lv) if c["op"] != ">=" else Fraction(lv) - Fraction(rv)
            ok = (s == 0) if c["op"] == "==" else (s >= 0)
            if c.get("when") and not safe_eval(c["when"], iv):
                fails_outside |= not ok
                continue
            support.append(i); slacks.append(s); lvals.add(lv); rvals.add(rv); lprofile.append(lv)
            if not ok: counter.append(iv)
    except (ValueError, SyntaxError, TypeError, ZeroDivisionError) as e:
        return {"status": "invalid", "reason": str(e)}
    base = {"support": len(support), "n_counterexamples": len(counter)}
    if counter:
        return dict(base, status="refuted", reason="counterexample found", counterexample=counter[0])
    if len(support) < MIN_SUPPORT:
        return dict(base, status="uninteresting", reason="support below %d" % MIN_SUPPORT)
    if c["op"] == "==":
        if len(lvals) < 2 and len(rvals) < 2 and not fails_outside:
            return dict(base, status="uninteresting", reason="constant and condition does no work")
    else:
        n_eq = sum(1 for s in slacks if s == 0)
        base["n_equality"] = n_eq
        if n_eq == 0:
            return dict(base, status="uninteresting", reason="true but never tight")
        if n_eq == len(slacks):
            return dict(base, status="uninteresting", reason="always an equality")
    # For "==" the slack is zero everywhere, so the fingerprint uses the left-hand values.
    profile = tuple(lprofile) if c["op"] == "==" else tuple(slacks)
    key = (c["op"] == "==", tuple(support), profile)
    if seen is not None:
        if key in seen:
            return dict(base, status="uninteresting", reason="duplicate of: " + seen[key])
        seen[key] = text_of(c)
    return dict(base, status="accepted", reason="holds on all %d objects of its support" % len(support))
