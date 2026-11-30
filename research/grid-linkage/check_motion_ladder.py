"""Census every line of a cross-ratio ladder around the 96-mark product."""
from collections import defaultdict
from itertools import combinations
from math import gcd
from random import Random

from check_full_line_rank import tagged_product


def join(p, q):
    x, y, z = p
    a, b, c = q
    v = (y*c-z*b, z*a-x*c, x*b-y*a)
    scale = gcd(*v)
    assert scale
    if next(t for t in v if t) < 0:
        scale = -scale
    return tuple(t // scale for t in v)


def rich_lines(points):
    # A line with at least three marks occurs as a repeated join at a mark.
    result = set()
    for i, p in enumerate(points):
        seen = set()
        for q in points[i+1:]:
            line = join(p, q)
            if line in seen:
                result.add(line)
            seen.add(line)
    return result


def main():
    base, edges = tagged_product()
    base = [(x+100003*y, 100019*x+y, 1) for x, y in base]
    assert all(len({p[k] for p in base}) == len(base) for k in (0, 1))
    old_lines = rich_lines(base)
    rng = Random(10169)
    used = {a for p in base for a in p[:2]}

    def fresh():
        a = rng.randrange(10**11, 10**15)
        assert a not in used
        used.add(a)
        return a

    def spacer():
        return fresh(), fresh(), 1

    corners = [spacer(), spacer()]
    for p in base:
        corners.extend((p, spacer()))
    n = len(corners)
    H, V = (1, 0, 0), (0, 1, 0)
    def cell(i, j):
        return corners[i][0], corners[j][1], 1

    points = {cell(i,j) for i in range(n) for j in range(max(0,i-1),min(n,i+2))}
    points.update((H,V))
    caps = []
    for i in (0, n-1):
        caps.extend(((fresh(), corners[i][1], 1), (corners[i][0], fresh(), 1)))
    points.update(caps)
    rows = [join(H,p) for p in corners]
    cols = [join(V,p) for p in corners]
    assert rich_lines(sorted(points)) == old_lines | set(rows+cols)
    def members(line, marks):
        return {p for p in marks if sum(a*b for a,b in zip(line,p)) == 0}

    assert all(members(e, points) == members(e, base) for e in old_lines)
    assert all(len(members(e, points)) == 4 for e in rows+cols)
    assert sum(len(members(e, base)) == 4 for e in old_lines) == len(edges)

    # Start with a projective frame and propagate uniquely stationary marks.
    fixed = {H, V, corners[0], corners[1]}
    assert all(sum(a*b for a,b in zip(join(p,q),r)) != 0
               for p,q,r in combinations(fixed,3))
    axis_sets = [members(e, points) for e in rows+cols]
    while True:
        size = len(fixed)
        determined = [s for s in axis_sets if len(s & fixed) >= 2]
        for a,b in combinations(determined,2):
            fixed.update(a & b)
        for s in determined:
            if len(s & fixed) >= 3:
                fixed.update(s)
        if size == len(fixed):
            break
    assert fixed == points
    print(len(points), 'projective marks,', len(rows+cols), 'new four-lines,',
          len(edges), 'original four-lines retained, all marks fixed by cross-ratio propagation')


if __name__ == '__main__':
    main()
