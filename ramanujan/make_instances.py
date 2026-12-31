"""Build a few LPS graphs, verify each, and write the reports and edge lists."""
import json
import os

from lps import lps_graph, verify

os.makedirs("instances", exist_ok=True)
rows = []
for p, q in [(5, 13), (13, 5), (5, 17), (17, 5), (13, 17), (17, 13), (5, 29)]:
    g = lps_graph(p, q)
    r = verify(g, compute_girth=True)
    rows.append(r)
    with open("instances/lps_%d_%d.edges" % (p, q), "w") as f:
        f.write("# LPS Ramanujan graph X^{%d,%d}: %d vertices, %d-regular\n" % (p, q, g.n, p + 1))
        for u, v in g.edges():
            f.write("%d %d\n" % (u, v))
    print("X^{%d,%d}: n=%d deg=%d bipartite=%s lambda=%.4f <= %.4f  girth=%d diam=%d  pass=%s" % (
        p, q, r["n"], r["degree"], r["bipartite"], r["lambda"], r["ramanujan_bound"],
        r["girth"], r["diameter"], r["all_checks_pass"]))
json.dump(rows, open("instances/reports.json", "w"), indent=1)
