"""Check all H2 incidence inputs and all mixed crossings in a rational example."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from random import Random


def cross(p, q):
    a, b, c = p
    x, y, z = q
    v = (b*z-c*y, c*x-a*z, a*y-b*x)
    d = gcd(*v)
    assert d
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)


def four_lines(points):
    """Streaming pair enumeration with at most one point's directions in memory."""
    lines = {}
    for i, (x, y) in enumerate(points):
        buckets = {}
        for j in range(i+1, len(points)):
            dx, dy = points[j][0]-x, points[j][1]-y
            divisor = gcd(dx, dy)
            if dx < 0 or (dx == 0 and dy < 0):
                divisor = -divisor
            key = dx//divisor, dy//divisor
            buckets.setdefault(key, []).append(j)
        for js in buckets.values():
            assert len(js) <= 3
            if len(js) == 3:
                line = cross((x,y,1), (*points[js[0]],1))
                lines[line] = frozenset([points[i]]+[points[j] for j in js])
    return lines


def main():
    rng = Random(76667)
    rows = [[rng.randrange(10**7, 10**8) for _ in range(10)] for _ in range(2)]

    def plane(x, y, h=None, tag=0):
        return tuple(1009*(r[0]*x+r[1]*y+(0 if h is None else r[h+2]*tag)) for r in rows)

    domain = range(4)
    targets = {(x,y): plane(x,y) for x,y in product(domain, repeat=2)}
    seeds = [set() for _ in range(4)]
    base = set(targets.values())
    for h in range(8):
        left = {plane(2*x, 0, h, 1) for x in domain}
        right = {plane(0, 2*y, h, -1) for y in domain}
        seeds[h//2].update(left | right)
        base.update(left | right)
        base.update(plane(3*x, -y, h, 2) for x,y in product(domain, repeat=2))
    square = list(product(range(3), repeat=2))
    points = sorted((x+i,y+j) for x,y in sorted(base) for i,j in square)
    assert len(set(points)) == len(points) == 1872
    assert all(v == 3 for v in Counter(x for x,y in points).values())
    assert all(v == 3 for v in Counter(y for x,y in points).values())
    lines = four_lines(points)
    old = four_lines(sorted(base))
    assert len(lines) == 9*len(old)
    for (a,b,c), marks in old.items():
        for i,j in square:
            # Line normalization of a translate can change its common factor.
            moved = frozenset((x+i,y+j) for x,y in marks)
            p,q = sorted(moved)[:2]
            assert lines[cross((*p,1),(*q,1))] == moved

    W = set.union(*seeds)
    assert len(W) == sum(map(len,seeds)) == 64 and len(W)**3 <= len(points)**2
    assert W.isdisjoint(targets.values())
    color = {p:x for (x,y),p in targets.items()}
    witnesses = {p: [g for g,marks in lines.items()
                     if p in marks and len(marks & seeds[i]) >= 2]
                 for p,i in color.items()}
    assert all(len(ws) >= 2 and all(g[1] for g in ws) for ws in witnesses.values())
    retained = [marks for g,marks in lines.items() if g[1] and marks <= color.keys()
                and len({color[p] for p in marks}) == 4]
    assert len(retained) == 6
    tests = 0
    for marks in retained:
        for p,q in ((a,b) for a in marks if color[a] < 2 for b in marks if a != b):
            diagonals = [cross((p[0]+u,p[1],1),(p[0],p[1]+v,1))
                         for u,v in product((1,2),repeat=2)]
            for g,h in product(witnesses[p], witnesses[q]):
                z = cross(g,h)
                assert all(sum(a*b for a,b in zip(diag,z)) != 0 for diag in diagonals)
                tests += len(diagonals)
    print(f"{len(points)} marks; {len(W)} disjoint-color seeds; {len(lines)} four-point lines; "
          f"{len(retained)} rainbow carriers. Every row and column has size 3.")
    print(f"{min(map(len,witnesses.values()))} to {max(map(len,witnesses.values()))} "
          f"eligible witnesses per target. Zero closures in {tests} projective tests.")


if __name__ == "__main__":
    main()
