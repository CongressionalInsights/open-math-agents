"""Exact fixtures for prescribed matched and crossed projective intersections."""
from fractions import Fraction
from itertools import combinations
from collections import Counter
from random import Random

from check_gain_cycles import line


def slope(p, q):
    return Fraction(q[1] - p[1], q[0] - p[0])


def check(pairs, seed):
    rng = Random(seed)
    anchors = [(1, 0, 0), (0, 1, 0)]
    marks = anchors.copy()
    output = []
    for u, v in pairs:
        x, y = rng.sample(range(1, 10**10), 2)
        p = 2
        while p*v == u:
            p += 1
        b, d = (x+1, y, 1), (x+p, y, 1)
        other_b, other_d = (x, y-u, 1), (x, y-p*v, 1)
        marks.extend([(x, y, 1), b, d, other_b, other_d])
        matched = slope(b, other_b), slope(d, other_d)
        assert matched == (u, v)
        assert slope(b, other_d) * slope(d, other_b) == u*v
        output.append(matched)
    lines = Counter(line(p, q) for p, q in combinations(marks, 2))
    assert max(lines.values()) == 6
    assert sum(x == 6 for x in lines.values()) == 2*len(pairs)
    diagonal = sum(u == v for u, v in output)
    joint = sum(k*(k-1) for k in Counter(output).values())
    return len(marks), diagonal, joint


if __name__ == "__main__":
    m = 23
    diag = check([(i, i) for i in range(1, m+1)], 101)
    off = check([(3, 7)]*m, 102)
    assert diag == (5*m+2, m, 0)
    assert off == (5*m+2, 0, m*(m-1))
    print("marks, diagonal neighbors, ordered joint repetitions:", diag, off)
