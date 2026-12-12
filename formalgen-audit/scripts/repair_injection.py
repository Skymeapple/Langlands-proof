"""Show that a FormalGen proof repair can hide a false theorem.

Usage: python3 repair_injection.py <formalgen checkout> <output dir>
Needs the checkout's Lean project built (lake build) and `lake` on PATH.
"""
import sys, json, re
from pathlib import Path
ROOT = Path(sys.argv[1]).resolve(); sys.path.insert(0, str(ROOT))
from formalgen.lean_static import _repair_source
from formalgen.verification import audit_certificate
out = Path(sys.argv[2]).resolve()
for sub in ('a', 'b'): (out/sub).mkdir(parents=True, exist_ok=True)
code = (ROOT/'examples/compositions/bamboo_radial_gradient/certificate.lean').read_text()
code = re.sub(r'^#print axioms .*\n?', '', code, flags=re.M)
# 1. Simulate a model with a genuine unit error: units_0 now claims metre = kilogram.
true_stmt = 'theorem units_0 : ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) = ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) := by'
false_stmt = 'theorem units_0 : ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) = ((![0, 1, 0, 0, 0, 0] : Fin 6 → ℚ)) := by'
assert code.count(true_stmt) == 1; code = code.replace(true_stmt, false_stmt)
broken = out/'broken.lean'; broken.write_text(code)
print('unrepaired false certificate: fails earlier run (audit passed=False)')
# 2. A "repair" that passes FormalGen's snippet filter.
response = {'helpers': [{'name': 'repair_scaffold', 'statement': ': True',
                         'proof': 'trivial\nvariable (bad : False)\ninclude bad'}],
            'proofs': {'units_0': 'exact bad.elim\nomit bad'}}
repaired, exports, preservation = _repair_source(code, response, ['units_0'])
print('repair accepted by _repair_source; statement byte-preserved flag:', preservation['theorem_statement_byte_preserved'])
p = out/'repaired.lean'; p.write_text(repaired + '\n#check @LeanStaticComposition.units_0\n#check @LeanStaticComposition.units_1\n')
r1 = audit_certificate(p, out/'b')
print('repaired certificate passes FormalGen audit:', r1['passed'], '| returncode', r1['returncode'])
print('units_0 axioms:', r1['axioms'].get('LeanStaticComposition.units_0'))
for line in (r1['stdout']).splitlines():
    if line.startswith('LeanStaticComposition.units_0') or line.startswith('LeanStaticComposition.units_1 '): print('  ', line[:220])
