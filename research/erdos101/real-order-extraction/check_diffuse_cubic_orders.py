"""Exact projective separator and rank controls for the uniform cubic sample."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import json

from check_real_order_extraction import cross, dot, optimal_band_hits, primitive


def checked_triples(m):
    marks = {i: (i*m**2, i**3, m**3) for i in range(-m, m+1)}
    by_line = defaultdict(set)
    expected = set()
    for i, j in combinations(marks, 2):
        line = primitive(cross(marks[i], marks[j]))
        analytic = primitive((m*(i*i+i*j+j*j), -m**3, -i*j*(i+j)))
        assert line == analytic
        by_line[line].update((i, j))
        k = -i-j
        if k in marks and k not in (i, j):
            determinant = (2*i+j)*(-(i+2*j)*i) - (i+2*j)*(-(2*i+j)*j)
            assert determinant == (i-k)*(j-k)*(j-i) != 0
            expected.add(tuple(sorted((i, j, k))))
    assert max(map(len, by_line.values())) == 3
    triples = {line: pts for line, pts in by_line.items() if len(pts) == 3}
    assert {tuple(sorted(pts)) for pts in triples.values()} == expected
    assert len(triples) == (m*m+1)//2
    return marks, triples


def rank_control(marks, triples, horizon, separator, tolerance):
    pole = cross(horizon, separator)
    coordinate = next(j for j in range(3) if pole[j])
    signs = {i: dot(horizon, p)*dot(separator, p) for i, p in marks.items()}
    assert all(signs.values())
    rows = []
    for line, pts in triples.items():
        if len({signs[i] > 0 for i in pts}) != 2:
            continue
        left = cross(line, horizon)
        right = cross(line, separator)
        slope = Fraction(left[coordinate], dot(separator, left))
        height = Fraction(right[coordinate], dot(horizon, right))
        rows.append((slope, height, line))
    # Ties use the same fixed integer line key in both independent sorts.
    heights = {line: i for i, (_, _, line) in
               enumerate(sorted(rows, key=lambda r: (r[1], r[2])))}
    permutation = [heights[line] for _, _, line in sorted(rows, key=lambda r: (r[0], r[2]))]
    assert sorted(permutation) == list(range(len(rows)))
    forward = optimal_band_hits(permutation, tolerance)
    reverse = optimal_band_hits([len(rows)-1-y for y in permutation], tolerance)
    return {"split_triples": len(rows), "rank_tolerance": tolerance,
            "best_increasing": forward, "best_decreasing": reverse}


def fixture(m):
    marks, triples = checked_triples(m)
    standard = rank_control(marks, triples, (0, 0, 1), (2*m, 0, -1), 15)
    tilted = rank_control(marks, triples, (1, -1, 4), (6*m**3, 4*m**3, 1-2*m**3), 15)
    collapsing = rank_control(marks, triples, (2*m, 0, 1), (2*m, 0, -1), 0)
    assert standard["split_triples"] == len(triples)
    assert collapsing["split_triples"] == m
    assert max(collapsing["best_increasing"], collapsing["best_decreasing"]) == m
    return {"marks": len(marks), "true_triple_lines": len(triples),
            "standard": standard, "tilted": tilted, "collapsing": collapsing}


if __name__ == "__main__":
    print(json.dumps([fixture(m) for m in (16, 32, 46)], indent=2))
