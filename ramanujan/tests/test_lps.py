import math
import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from lps import four_square_generators, girth, legendre, lps_graph, verify


@pytest.mark.parametrize("p", [5, 13, 17, 29, 37])
def test_generator_count(p):
    gens = four_square_generators(p)
    assert len(gens) == len(set(gens)) == p + 1
    assert all(sum(x * x for x in g) == p for g in gens)
    # closed under inversion (a0, a1, a2, a3) -> (a0, -a1, -a2, -a3): the graph is undirected
    assert all((g[0], -g[1], -g[2], -g[3]) in gens for g in gens)


@pytest.mark.parametrize("p,q", [(5, 13), (13, 5), (5, 17), (17, 5), (13, 17), (5, 29)])
def test_published_properties(p, q):
    r = verify(lps_graph(p, q), compute_girth=(q <= 17))
    assert r["all_checks_pass"], r
    assert r["spectral_margin"] > 1e-6


def test_cases_cover_both_kinds():
    assert legendre(5, 29) == 1 and legendre(5, 13) == -1


def test_rejects_bad_parameters():
    for p, q in [(3, 5), (5, 5), (5, 7), (9, 13)]:
        with pytest.raises(ValueError):
            lps_graph(p, q)


def test_verifier_rejects_non_ramanujan_graph():
    """The checker must be able to fail: a long cycle with chords is 3-regular, not Ramanujan."""
    from lps import Graph
    n = 400
    adj = [sorted({(i - 1) % n, (i + 1) % n, (i + n // 2) % n}) for i in range(n)]
    r = verify(Graph(2, 5, adj, [(0, 0, 0, 0)] * n))
    assert not r["ramanujan"] and not r["all_checks_pass"]


def test_girth_on_known_graphs():
    cycle = [[(i - 1) % 7, (i + 1) % 7] for i in range(7)]
    assert girth(cycle) == 7
    k4 = [[j for j in range(4) if j != i] for i in range(4)]
    assert girth(k4) == 3
