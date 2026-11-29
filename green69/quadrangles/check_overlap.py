"""Exhaust the marked quadrangles in the four-by-four shared-side example."""
from fractions import Fraction
from itertools import combinations, count
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "erdos101/list-frequency"))
from check_grid import grid, join, normalize, on


def cubic_rank(points):
    rows = [[Fraction(x**i * y**j * z**(3-i-j))
             for i in range(4) for j in range(4-i)] for x, y, z in points]
    rank = 0
    for col in range(10):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for row in rows[rank+1:]:
            scale = row[col] / rows[rank][col]
            if scale:
                row[:] = [a-scale*b for a, b in zip(row, rows[rank])]
        rank += 1
    return rank


def configuration():
    base, triples = grid(Fraction(2), Fraction(5))
    marks = list(base)
    left, right = base[:4], base[4:8]
    prescribed = {frozenset(triple) for _, triple in triples}

    def add(candidates, side=None, forbidden=()):
        lines = {join(p, q) for p, q in combinations(marks, 2)} | set(forbidden)
        if side:
            lines.discard(join(*side))
        for p in candidates:
            if p[2] and p not in marks and all(not on(p, line) for line in lines):
                marks.append(p)
                if side:
                    prescribed.add(frozenset((*side, p)))
                return p
        raise AssertionError("empty candidate stream")

    def private(p, q, forbidden=()):
        return add((normalize(tuple(a+t*b for a, b in zip(p, q))) for t in count(1)),
                   (p, q), forbidden)

    a, b = [add((t, t*t, 1) for t in count(1)) for _ in range(2)]
    sides = {(p, x): private(p, x) for p in (a, b) for x in left+right}
    excluded = []
    for i, c in enumerate(left):
        for j, d in enumerate(right):
            e = base[8+(-i-j) % 4]
            o = join(join(sides[a, c], sides[b, d]), join(sides[a, d], sides[b, c]))
            excluded.append(join(e, o))
    ab = private(a, b, excluded)
    return marks, prescribed, left, right, a, b, ab


def main():
    marks, prescribed, left, right, a, b, ab = configuration()
    shadow = {}
    actual = set()
    for p, q in combinations(marks, 2):
        extra = [r for r in marks if r != p and r != q and on(r, join(p, q))]
        assert len(extra) <= 1
        if extra:
            shadow[frozenset((p, q))] = extra[0]
            actual.add(frozenset((p, q, extra[0])))
    assert actual == prescribed and len(actual) == 33
    quads = []
    for frame in combinations(marks, 4):
        edges = [frozenset(pair) for pair in combinations(frame, 2)]
        if all(edge in shadow for edge in edges):
            points = frozenset(frame) | {shadow[e] for e in edges}
            if len(points) == 10:
                assert cubic_rank(points) == 10
                quads.append((frozenset(frame), points))
    assert {f for f, _ in quads} == {frozenset((a, b, c, d)) for c in left for d in right}
    assert len(quads) == 16 and len(marks) == 31
    assert set.intersection(*(set(s) for _, s in quads)) == {a, b, ab}
    print("31 rational marks, 33 triple lines, cap 3, exactly 16 clean quadrangles.")
    print("All 16 ten-point cubic matrices have rank 10. All share the three marks on AB.")


if __name__ == "__main__":
    main()
