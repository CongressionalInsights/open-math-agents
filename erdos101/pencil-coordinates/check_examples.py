"""Exact projective pencil identities and an exhaustive small shell example."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, count, permutations, product
from math import gcd
from pathlib import Path
import runpy


def determinant(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def chart_test():
    prior = runpy.run_path(str(Path(__file__).parents[1] / 'pinned-carriers' / 'check_examples.py'))
    edges = prior['rainbow']()
    # The original fixture adds the first four parabola candidates avoiding
    # all pair lines of the base and of the previously inserted anchors.
    points = {p for e in edges for p in e}
    anchors = []
    for t in count(1):
        new = (t, t*t, 1)
        if all(determinant(x, y, new) for x, y in combinations(points, 2)):
            anchors.append(new)
            points.add(new)
            if len(anchors) == 4:
                break
    u, v, p, q = anchors

    def coords(w):
        a = Q(determinant(w,q,u), determinant(v,q,u))
        b = Q(determinant(p,w,u), determinant(p,v,u))
        c = Q(determinant(p,q,w), determinant(p,q,v))
        return a/c, b/c

    for edge in edges:
        (x,y),(X,Y),(c,cy),(d,dy) = map(coords, edge)
        m = (Y-y)/(X-x)
        k = y-m*x
        h = m-1
        assert k and h+k and cy != c and dy != d
        s, t = c/(cy-c), d/(dy-d)
        for i, j in [(c,cy),(d,dy)]:
            S, T = i/(j-i),(i-1)/(j-i)
            assert (i,j) == (S/(S-T),(S+1)/(S-T))
            assert T == (m+k-1)*S/k-1/k
        r = (d-c)*(X-x)/((d-x)*(X-c))
        assert r == k*(t-s)*(X-x)/(((k+h*x)*t-x)*(X-(k+h*X)*s))
    print('116-point frame: rational mixed-chart identities hold on all 16 original carriers.')


def norm_sq(v):
    return sum(x*x for x in v)


def interpolate(p, q, t):
    return tuple(a + t*(b-a) for a,b in zip(p,q))


def line_key(p, q):
    diff = tuple(y-x for x,y in zip(p,q))
    pivot = next(j for j,v in enumerate(diff) if v)
    unit = reduce(gcd, diff)
    if diff[pivot] < 0:
        unit = -unit
    direction = tuple(v//unit for v in diff)
    intercept = tuple(direction[pivot]*y-direction[j]*p[pivot] for j,y in enumerate(p))
    return direction, intercept


def shell_test():
    k = 2
    U = [(1,0,0),(0,1,0),(0,0,1)]
    points = {b+p for b in product(range(2),repeat=k) for p in U}
    planted = {}
    for i in range(k):
        t = i+2
        for b in product(range(2),repeat=k):
            if b[i]:
                continue
            for p,q in permutations(U,2):
                marks = []
                for s in [0,1,t,t+1]:
                    tag = b[:i]+(s,)+b[i+1:]
                    val = interpolate(p,q,s)
                    assert norm_sq(val) == 1-s*(1-s)*2
                    marks.append(tag+val)
                points.update(marks)
                planted[frozenset(marks)] = i
    lines = defaultdict(set)
    for p,q in combinations(points,2):
        lines[line_key(p,q)].update([p,q])
    assert max(map(len,lines.values())) == 4
    rich = {frozenset(v) for v in lines.values() if len(v)==4}
    assert rich == set(planted)
    assert Counter(planted.values()) == {0:12,1:12}
    for b in product(range(2),repeat=k):
        for p in U:
            assert Counter(i for e,i in planted.items() if b+p in e) == {0:2,1:2}
    print('Two directions: 60 points, exactly 24 four-point lines, 12 per shape; '
          'each binary endpoint has two incident lines of each shape.')
    assert len(points)==60
    # Exhaust all finite-point lines after a two-dimensional three-tag lift.
    # The four marked directions at infinity are all of P(B2).
    lift = [p+z for p in points for z in product(range(3),repeat=2)]
    counts = Counter(line_key(p,q) for p,q in combinations(lift,2))
    dirs = {(0,)*5+d for d in [(1,0),(0,1),(1,1),(1,-1)]}
    finite_rich = sum(v==6 for (d,_),v in counts.items() if d not in dirs)
    through_ideal = sum(v==3 for (d,_),v in counts.items() if d in dirs)
    assert max(counts.values())==6 and all(v<=3 for (d,_),v in counts.items() if d in dirs)
    assert finite_rich == 9*24 and through_ideal == (3+3+1+1)*len(points)
    print(f'Two direction anchors and both diagonal anchors: {finite_rich} old-shape lines, '
          f'{through_ideal} lines through one anchor and one line containing all four ideal marks.')


if __name__ == '__main__':
    chart_test()
    shell_test()
