"""Exact finite checks for local curve capture. Run with Python 3 and SymPy."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product

from check_designated_degree_transfer import marked_carriers


def on_line(a, b, q):
    return (b[0] - a[0]) * (q[1] - a[1]) == (b[1] - a[1]) * (q[0] - a[0])


def optimize_blocks(points, edges, designated):
    """Maximize the partition potential with integer-scaled flag weights."""
    n = len(points)
    weighted = [(sum(1 << i for i in e), len(set(e) & designated)) for e in edges]
    numerator = sum(w for _, w in weighted)
    denominator = n**2

    @cache
    def flags(mask):
        return sum(w for e, w in weighted if mask & e == e)

    @cache
    def partition(mask):
        if not mask:
            return 0, ()
        best = None
        first = mask & -mask
        block = mask
        while block:
            if first & block:
                rest, parts = partition(mask ^ block)
                score = rest + 2 * denominator * flags(block) - numerator * block.bit_count()**2
                if best is None or score > best[0]:
                    best = score, (block, *parts)
            block = (block - 1) & mask
        return best

    full = (1 << n) - 1
    _, blocks = partition(full)
    for block in blocks:
        side = (block - 1) & block
        while side:
            other = block ^ side
            crossing = flags(block) - flags(side) - flags(other)
            assert denominator * crossing >= numerator * side.bit_count() * other.bit_count()
            side = (side - 1) & block
    best = max(blocks, key=lambda b: Fraction(flags(b), b.bit_count()))
    assert 2 * denominator * flags(best) >= numerator * n * best.bit_count()
    return best.bit_count(), flags(best)


def star():
    points = [(-i-j, -i*j) for i, j in combinations(range(1, 6), 2)]
    edges = [ids for _, ids in marked_carriers(points)]
    assert len(edges) == 5
    successors = [[] for _ in points]
    for e in edges:
        for p, q in zip(e, e[1:] + e[:1]):
            successors[p].append(q)

    hits = []
    for p, (a, b) in enumerate(successors):
        hit = {q for q in range(len(points)) if on_line(points[a], points[b], points[q])}
        assert p not in hit
        hits.append(hit)
    for e in edges:
        for q in e:
            assert any(p != q and q in hits[p] for p in e)
    for mask in range(1, (1 << len(points)) - 1):
        side = {i for i in range(len(points)) if mask & (1 << i)}
        for e in edges:
            if side.intersection(e) and set(e) - side:
                assert any(q in hits[p] for q in side.intersection(e) for p in set(e) - side)

    # Enumerate the four independent pin choices from the proof, including repetitions.
    best = max(sum(all(q in hits[f[i]] for i, q in enumerate(e)) for e in edges)
               for f in product(range(len(points)), repeat=4))
    depth = [sum(q in h for h in hits) for q in range(len(points))]
    for k in range(max(depth) + 1):
        good = [e for e in edges if all(depth[q] > k for q in e)]
        assert len(edges) - len(good) <= len(points) * k
        assert len(good) * (k+1)**4 <= len(points)**4 * best

    with_isolate = points + [(0, -1)]
    unchanged = [ids for _, ids in marked_carriers(with_isolate)]
    assert {tuple(e) for e in unchanged} == {tuple(e) for e in edges}
    designated = {0, 2, 4, 6, 8}
    block, flags = optimize_blocks(with_isolate, edges, designated)
    print(f"Star: 5 complete lines, 1022 directed cuts, best ordered tuple captures {best}; "
          f"designated example retains {flags} flags on {block} points.")


def three_marks_only():
    points = [(0, 0)]
    rays = []
    for t in range(1, 9):
        u = Fraction(1-t*t, 1+t*t), Fraction(2*t, 1+t*t)
        ray = [0]
        for r in (1, 2, 3):
            ray.append(len(points))
            points.append((r*u[0], r*u[1]))
        rays.append(tuple(ray))
    original = {tuple(ids) for _, ids in marked_carriers(points)}
    assert set(rays) <= original
    circles = {i for i, (x, y) in enumerate(points) if x*x + y*y in {1, 4, 9}}
    assert all(len(set(e) & circles) == 3 for e in rays)
    assert not any(set(e) <= circles for e in rays)
    print("Three-circle fan: three predicted marks on each of eight original rays, "
          "zero complete rays on the three circles.")


def projected_shells():
    dimension = 5
    inner = [tuple(int(i in pair) for i in range(dimension))
             for pair in combinations(range(dimension), 2)]
    tagged = []
    for p, q in combinations(inner, 2):
        if sum((x-y)**2 for x, y in zip(p, q)) == 2:
            a = tuple(2*x-y for x, y in zip(p, q))
            b = tuple(2*y-x for x, y in zip(p, q))
            assert sum(x*x for x in a) == sum(x*x for x in b) == 6
            tagged.append((a, p, q, b))
    marks = sorted({v for e in tagged for v in e})
    # Distinct exponents encode the coefficients of all projected 2-by-2 minors.
    def project(v):
        return tuple(sum(value * 1000**(step*i) for i, value in enumerate(v))
                     for step in (1, dimension))
    points = [project(v) for v in marks]
    assert len(set(points)) == len(points)
    original = {frozenset(ids) for _, ids in marked_carriers(points)}
    index = {v: i for i, v in enumerate(marks)}
    expected = {frozenset(index[v] for v in e) for e in tagged}
    assert len(expected) == len(tagged) and expected <= original
    for edge in expected:
        for p in edge:
            offsets = {points[q][0] - points[p][0] for q in edge if q != p}
            assert len(offsets) == 3 and 0 not in offsets
            assert any(2*u in offsets for u in offsets)
    print(f"Projected shells: {len(points)} points, {len(tagged)} tagged progressions, "
          f"{len(original)} complete four-point lines, cap four. "
          f"Radial ratio verified at {4*len(tagged)} point-line incidences.")


if __name__ == "__main__":
    star()
    three_marks_only()
    projected_shells()
