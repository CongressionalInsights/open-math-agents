"""Check a four-anchor connected neighborhood using exact projective arithmetic."""

from collections import defaultdict
from itertools import combinations, product
from math import gcd
from random import Random


def carrier(p, q):
    a, b, c = p
    x, y, z = q
    row = (b * z - c * y, c * x - a * z, a * y - b * x)
    divisor = gcd(*row)
    assert divisor
    if next(value for value in row if value) < 0:
        divisor = -divisor
    return tuple(value // divisor for value in row)


def main():
    rng = Random(101)
    anchors = ((1, 0, 0), (0, 1, 0), (5, 8, 1), (17, 23, 1))
    rows = rng.sample(range(100, 10**9), 7)
    columns = rng.sample(range(100, 10**9), 7)
    points = list(anchors)
    for row in range(len(rows)):
        for offset in range(3):
            col = (row + offset) % len(columns)
            for s, t in product(range(3), repeat=2):
                base = (rows[row], columns[col], 1)
                points.append(tuple(x + 193 * s * y + 1279 * t * z
                                    for x, y, z in zip(base, anchors[2], anchors[3])))

    fibers = defaultdict(set)
    for i, j in combinations(range(len(points)), 2):
        fibers[carrier(points[i], points[j])].update((i, j))
    assert max(map(len, fibers.values())) == 4

    common = set(range(len(anchors), len(points)))
    partners = {i: set() for i in common}
    four_lines = [f for f in fibers.values() if len(f) == 4]
    assert len(four_lines) == len(anchors) * len(common) // 3
    for anchor in range(len(anchors)):
        used = set()
        for line in four_lines:
            if anchor not in line:
                continue
            triple = line - {anchor}
            assert triple <= common and not used.intersection(triple)
            used.update(triple)
            for i in triple:
                partners[i].update(triple - {i})
        assert used == common

    reached = {min(common)}
    pending = list(reached)
    while pending:
        fresh = partners[pending.pop()] - reached
        reached.update(fresh)
        pending.extend(fresh)
    assert reached == common
    print(f"Verified {len(common)} connected common neighbors, "
          f"{len(four_lines)} four-point lines, no five collinear.")


if __name__ == "__main__":
    main()
