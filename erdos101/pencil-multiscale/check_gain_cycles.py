"""Check the two constructions in GainCycles.md with rational arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from random import Random


def line(p, q):
    x, y, z = p
    u, v, w = q
    normal = (y*w-z*v, z*u-x*w, x*v-y*u)
    divisor = gcd(*normal)
    sign = 1 if next(t for t in normal if t) > 0 else -1
    return tuple(sign*t//divisor for t in normal)


def affine(p):
    x, y, z = p
    denominator = x + 2*y + z
    return Fraction(x, denominator), Fraction(y, denominator)


def gain(a, b, c):
    return (b[0]-c[0]) / (b[0]-a[0])


def check_pencils(m):
    random = Random(101 + m)
    xs = random.sample(range(1, 10**8), m)
    ys = random.sample(range(1, 10**8), m)
    cell = lambda i, j: (xs[j % m], ys[i % m], 1)
    anchors = ((1, 0, 0), (0, 1, 0))
    marks = list(anchors) + [cell(i, i+k) for i in range(m) for k in range(3)]
    counts = Counter(line(p, q) for p, q in combinations(marks, 2))
    assert max(counts.values()) == 6  # binomial(4,2)
    assert sum(v == 6 for v in counts.values()) == 2*m
    a, other = map(affine, anchors)
    directions, ratios = set(), set()
    for i, k, l in product(range(m), (1, 2), (1, 2)):
        c = affine(cell(i, i))
        b = affine(cell(i, i+k))
        other_b = affine(cell(i-l, i))
        direction = Fraction(ys[i]-ys[(i-l) % m], xs[(i+k) % m]-xs[i])
        ratio = gain(a, b, c) / gain(other, other_b, c)
        directions.add(direction)
        ratios.add(ratio)
    assert len(directions) == len(ratios) == 4*m
    return len(marks), 2*m, len(ratios)


def check_cubic(m):
    anchors, neighbors = range(m+1, 2*m+1), range(3*m+1, 4*m+1)
    for a, other in combinations(anchors, 2):
        ratios = set()
        for c in neighbors:
            b, other_b = -a-c, -other-c
            assert (b**3-a**3)*(c-a) == (c**3-a**3)*(b-a)
            ratios.add(Fraction(b-c, b-a) / Fraction(other_b-c, other_b-other))
        assert len(ratios) == m
    return m*m


if __name__ == "__main__":
    print("marks, four-point carriers, distinct ratios:", check_pencils(19))
    print("edges in the cubic with no balanced rectangle:", check_cubic(32))
