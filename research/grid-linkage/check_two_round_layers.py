"""Exact planar audit of two generations of marked intersections on four-lines."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random


# Tag coordinates scaled by four. Lines are y = a*x + b in these units.
def tag_module():
    rows = [(2, 0), (2, 4)]
    columns = [(-2, 0), (-2, 4)]
    sides = [tuple((x, a*x+b) for a, b in rows+columns) for x in [-4, 4]]
    outputs = []
    for a, b in rows:
        for c, d in columns:
            x = (d-b) // (a-c)
            assert a*x+b == c*x+d
            outputs.append((x, a*x+b))
    tags = sum(sides, ()) + tuple(outputs)
    assert len(set(tags)) == 12
    lines = [tuple(z for z in tags if z[1] == a*z[0]+b) for a, b in rows+columns]
    assert all(len(line) == 4 for line in lines)
    return tags, lines


def direction(p, q):
    dx, dy = q[0]-p[0], q[1]-p[1]
    d = gcd(dx, dy)
    assert d
    if dx < 0 or (dx == 0 and dy < 0):
        d = -d
    return dx//d, dy//d


def close(known, lines):
    incidence = Counter(z for line in lines if len(known & line) >= 2 for z in line)
    return known | {z for z, degree in incidence.items() if degree >= 2}


def check():
    tags, pattern = tag_module()
    assert max(sum(direction(p, q) == d for q in tags if q != p)
               for p in tags for d in {direction(p, q) for q in tags if q != p}) == 3
    rng = Random(14791)
    def axis():
        return (rng.randrange(1, 10**11), rng.randrange(1, 10**11))
    time = axis()
    data = [axis() for _ in range(4)]
    root_axes = [axis(), axis()]
    child_axes = {h: [axis(), axis()] for h in tags[:8]}
    points, index = [], {}
    seeds, intermediate, top = set(), set(), set()
    branches, crowns, sections = set(), set(), set()
    def point(t, values, parent, local):
        X, Y = parent
        weights = [4*(4-X)]*2 + [4*(4+X)]*2
        terms = [(16*t, time), (4*X, root_axes[0]), (4*Y, root_axes[1])]
        if local is not None:
            x, y = local
            block = 0 if X == -4 else 2
            weights[block:block+2] = [2*4*(4-x), 2*4*(4+x)]
            terms += [(4*x, child_axes[parent][0]), (4*y, child_axes[parent][1])]
        terms += [(w*v, a) for w, v, a in zip(weights, values, data)]
        xy = tuple(sum(w*a[j] for w, a in terms) for j in [0, 1])
        if xy not in index:
            index[xy] = len(points)
            points.append(xy)
        return index[xy]

    for values in product([-1, 1], repeat=4):
        for h in tags[8:]:
            sections.add(frozenset(point(t, values, h, None) for t in range(4)))
        for t in range(4):
            for h in tags[8:]:
                top.add(point(t, values, h, None))
            for line in pattern:
                crowns.add(frozenset(point(t, values, h, None) for h in line))
            for h in tags[:8]:
                assert point(t, values, h, (0, 0)) == point(t, values, h, None)
                seeds.update(point(t, values, h, z) for z in tags[:8])
                intermediate.update(point(t, values, h, z) for z in tags[8:])
                for line in pattern:
                    branches.add(frozenset(point(t, values, h, z) for z in line))

    assert list(map(len, (seeds, intermediate, top, points))) == [512, 512, 256, 1280]
    assert len(seeds | intermediate | top) == len(points)
    actual = set()
    for i, p in enumerate(points):
        slopes = {}
        for j in range(i+1, len(points)):
            d = direction(p, points[j])
            slopes.setdefault(d, []).append(j)
        assert all(len(row) <= 3 for row in slopes.values())
        actual.update(frozenset([i, *row]) for row in slopes.values() if len(row) == 3)
    assert branches | crowns | sections <= actual
    first = close(seeds, branches)
    second = close(first, crowns)
    assert first == seeds | intermediate and second == set(range(len(points)))
    assert len(sections) == 64
    print(f'{len(points)} distinct real marks, {len(actual)} four-lines, cap four. '
          f'Prescribed rounds {len(seeds)} → {len(first)} → {len(second)}.')
    print(f'{len(branches)} first-round and {len(crowns)} second-round witness lines; '
          f'{len(sections)} designated four-layer target sections.')


if __name__ == '__main__':
    check()
