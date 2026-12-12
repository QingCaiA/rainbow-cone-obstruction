"""Optional finite checks. This script and its output are never imported by Lean."""
from itertools import combinations, permutations
from collections import Counter
from math import comb
from random import Random

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")


def edge(x, y):
    return min(x, y), max(x, y)


def relabel(edges, p):
    return frozenset(edge(p[x], p[y]) for x, y in edges)


def copies(edges):
    return {relabel(edges, p) for p in permutations(range(5))}


def degeneracy(n, edges):
    left = set(range(n))
    ans = 0
    while left:
        degree, x = min((sum(edge(x, y) in edges for y in left), x) for x in left)
        ans = max(ans, degree)
        left.remove(x)
    return ans


def check_order(n, edges, seq):
    rest = set(range(n))
    left = set(seq)
    assert len(seq) == len(left) and len(rest - left) == 2
    for x in seq:
        neighbours = {y for y in rest if edge(x, y) in edges}
        assert len(neighbours) <= 2 and len(neighbours & left) <= 1
        rest.remove(x)


def bridge(t, extra):
    pages = [1, 2, *range(5, t + 3)]
    edges = {(3, 4), (0, 1)} | {edge(u, v) for u in [3, 4] for v in pages}
    return edges | ({(0, 2)} if extra else set())


def check_graphs():
    targets = copies({(x, y) for x, y in combinations(range(5), 2) if y <= x + 2})
    targets |= copies({(x, y) for x, y in combinations(range(5), 2) if x < 2})
    exception = copies(bridge(2, True))
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            g = frozenset(e for i, e in enumerate(pairs) if mask >> i & 1)
            if degeneracy(n, g) == 2:
                assert (g in exception) != any(g <= t for t in targets)
    print("PASS labelled simple graphs through five vertices, completion test")
    check_order(6, {e for e in combinations(range(6), 2) if e[1] - e[0] <= 2}, [0, 5, 1, 4])
    for t in range(2, 31):
        a, b = bridge(t, False), bridge(t, True)
        assert b - a == {(0, 2)} and not a - b
        for g in (a, b):
            check_order(t + 3, g, [0, *range(5, t + 3), 2, 4])
            assert degeneracy(t + 3, g) == 2
            assert max(sum(edge(x, z) in g and edge(y, z) in g
                           for z in range(t + 3)) for x, y in g) == t
    print("PASS ordered certificates, single edge and book sizes for t from 2 to 30")


def paint(w, n):
    k, b = len(w), n - len(w)
    budget = list(w)
    assert n >= 2 * k and k >= 1 and sum(w) == comb(n, 2) and min(w) >= 0
    c = {}
    for y in range(b - k):
        j = max(range(k), key=budget.__getitem__)
        budget[j] -= b - 1 - y
        assert budget[j] >= 0
        for z in range(y + 1, b):
            c[k + y, k + z] = j
    rows = []
    width = b + k - 1
    for _ in range(k):
        live = [i for i in range(k) if budget[i]]
        j = max(live, key=budget.__getitem__)
        i = min(live, key=budget.__getitem__)
        assert budget[j] >= width
        d = min(width, budget[i])
        budget[i] -= d
        budget[j] -= width - d
        if d > b:
            i, j, d = j, i, width - d
        rows.append((d, i, j))
    assert not any(budget)
    for x, (d, secondary, primary) in enumerate(sorted(rows)):
        for z in range(x + 1, k):
            c[x, z] = primary
        for z in range(b):
            c[x, k + z] = secondary if z < d else primary
        y = n - 1 - x
        for z in range(y + 1, n):
            c[y, z] = primary
    assert set(c) == set(combinations(range(n), 2))
    totals = Counter(c.values())
    assert [totals[i] for i in range(k)] == w
    return c


def check_supply():
    rng = Random(50)
    for k in range(1, 17):
        for n in [2 * k, 2 * k + 1, 3 * k + 4]:
            m = comb(n, 2)
            for _ in range(25):
                cuts = sorted([0, m] + [rng.randrange(m + 1) for _ in range(k - 1)])
                c = paint([y - x for x, y in zip(cuts, cuts[1:])], n)
                if n >= 5:
                    for _ in range(12):
                        p = rng.sample(range(n), 5)
                        assert len({c[e] for e in relabel(bridge(2, True), p)}) < 7
    print("PASS seeded quota checks, complementary stars and sampled copies")


if __name__ == "__main__":
    check_graphs()
    check_supply()
