"""Exact two-round witness and line-count checks for a projected four-factor grid."""

from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random


def carrier(a, b):
    x, y = a
    u, v = b
    coeff = (y - v, u - x, x * v - u * y)
    divisor = gcd(*coeff)
    assert divisor != 0
    if next(z for z in coeff if z) < 0:
        divisor = -divisor
    return tuple(z // divisor for z in coeff)


def pairs_per_line(points):
    return Counter(carrier(a, b) for a, b in combinations(points, 2))


def verify_witness(p, endpoints):
    a, b, c, d = endpoints
    assert len(set(endpoints)) == 4
    assert a[0] + b[0] == c[0] + d[0] == 2 * p[0]
    assert a[1] + b[1] == c[1] + d[1] == 2 * p[1]
    assert carrier(a, b) != carrier(c, d)


def main():
    rng = Random(101)
    # Four data axes, two target-pair tag axes and eight seed-pair tag axes.
    axes = [(rng.randrange(10**12), rng.randrange(10**12)) for _ in range(14)]

    def project(entries):
        return tuple(sum(coeff * axes[i][j] for i, coeff in entries) for j in (0, 1))

    layer = {}
    seed = set()
    for h in range(4):
        sign = 1 if h % 2 == 0 else -1
        first = 0 if sign == 1 else 2
        tag = [(4 + h // 2, sign)]
        for u, v in product(range(4), repeat=2):
            p = project([(first, 2 * u), (first + 1, 2 * v)] + tag)
            layer[h, u, v] = p
            endpoints = []
            for t in (6 + 2 * h, 7 + 2 * h):
                endpoints.append(project([(first, 4 * u), (t, 1)] + tag))
                endpoints.append(project([(first + 1, 4 * v), (t, -1)] + tag))
            verify_witness(p, endpoints)
            seed.update(endpoints)

    targets = set()
    for a, b, c, d in product(range(4), repeat=4):
        p = project(list(enumerate((a, b, c, d))))
        verify_witness(p, [layer[0, a, b], layer[1, c, d],
                           layer[2, a, b], layer[3, c, d]])
        targets.add(p)

    middle = set(layer.values())
    anchors = seed | middle
    union = anchors | targets
    assert (len(seed), len(middle), len(targets), len(union)) == (64, 64, 256, 384)
    counts = pairs_per_line(union)
    assert max(counts.values()) == 6  # C(4, 2) pairs on a four-point line
    target_counts = pairs_per_line(targets)
    for line in pairs_per_line(anchors):
        assert target_counts[line] <= 1  # at most two targets
    assert sum(k == 6 for k in target_counts.values()) == (6**4 - 4**4) // 2 == 520
    print("256 targets, 128 anchors, 64 seeds, 520 four-point target lines.")
    print("All 320 midpoint witnesses verified. No five collinear in the 384-point union.")


if __name__ == "__main__":
    main()
