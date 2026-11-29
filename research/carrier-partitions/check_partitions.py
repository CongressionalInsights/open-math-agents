"""Exact carrier counts. Each tuple lists the three designated parameters on y=x^3."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import atan, comb, pi


def panel(m):
    return [(m+i, 2*m+j, -3*m-i-j) for i,j in product(range(m),repeat=2)]


def chamber_check(pts, edges):
    assert len(pts) % 3 == 0
    # Projection x -> d*x+x^3 changes orders precisely at these d.
    breaks = sorted({-(a*a+a*b+b*b) for a,b in combinations(pts,2)})
    counts = []
    angular = 0.0
    for i, left in enumerate(breaks):
        if i+1 < len(breaks):
            right = breaks[i+1]
            d = (left+right)*Fraction(1,2)
            measure = atan(right)-atan(left)
        else:
            d = left+1
            measure = pi-atan(left)+atan(breaks[0])
        ordered = sorted(pts, key=lambda x: x*(d+x*x))
        cell = {p:j//(len(pts)//3) for j,p in enumerate(ordered)}
        count = sum(len({cell[a],cell[b],cell[c]}) == 3 for a,b,c in edges)
        counts.append(count)
        angular += measure*count/pi
    return len(counts), min(counts), max(counts), Fraction(sum(counts),len(counts)), angular


def carrier_cuts(pts, edges):
    order = {p:i for i,p in enumerate(sorted(pts))}
    ranks = [sorted(order[p] for p in e) for e in edges]
    pairs = Counter((u,v) for i,j,k in ranks for u in range(i,j) for v in range(j,k))
    total = sum((j-i)*(k-j) for i,j,k in ranks)
    assert total == sum(pairs.values())
    weighted = Fraction(sum(m*m for m in pairs.values()),total)
    return max(pairs.values()), Fraction(total,comb(len(pts)-1,2)), weighted


def optimum(m):
    a = range(m,2*m)
    c = range(2*m,3*m)
    best = m
    for small,large in combinations(a,2):
        rows = [x for x in a if x <= small or x == large]
        for low,high in combinations(c,2):
            cols = [x for x in c if x == low or x >= high]
            value = sum(bisect_left(cols,low+high-x)-bisect_left(cols,small+large-x+1)
                        for x in rows)
            best = max(best,value)
    return best


def exhaustive(m):
    # Independent test: arbitrary subsets of the two endpoint roles and of all sum labels.
    e = panel(m)
    roles = [sorted(set(p)) for p in zip(*e)]
    def subsets(s):
        return [part for k in range(1,len(s)+1) for part in combinations(s,k)]
    best = 0
    for a,c,b in product(*map(subsets,roles)):
        if len(a)*len(c) <= best:
            continue
        def good(first,second):
            return all(not min(second) <= -x-y <= max(second) for x,y in combinations(first,2))
        if all(good(first,second) for first,second in ((a,c),(a,b),(b,a),(b,c),(c,a),(c,b))):
            best = max(best,sum(-x-y in b for x,y in product(a,c)))
    return best


def common_cubic(m):
    e = set(panel(m))
    pts = set()
    for i in range(0,m-2,3):
        tri = (0,1,2)
        grid = [(m+i+a,2*m+i+b,-3*m-2*i-a-b) for a,b in product(tri,repeat=2) if a != b]
        assert len(set(grid)) == 6 and set(grid) <= e
        lines = [set(t) for t in grid]
        rows = [set(grid[k]) for k in (0,3,4)]
        cols = [line for line in lines if line not in rows]
        assert len(set.union(*rows)) == len(set.union(*cols)) == 9
        assert all(len(row & col) == 1 for row,col in product(rows,cols))
        pts.update(set.union(*lines))
    # A nonzero cubic restricts on (t,t^3) to a polynomial of degree at most 9.
    # More than nine different roots force the cubic to contain y=x^3.
    assert len(pts) > 9
    return len(pts)


def twin_panels(m):
    # Scale by a common factor so that cubic coordinates and translations are integers.
    assert m % 10 == 0
    a = list(range(10*m,11*m))
    b = list(range(30*m,31*m))
    c = list(range(-42*m+2,-40*m+1))
    d = Fraction(5443*m*m,4) + Fraction(1,1001)
    dx,dy = d.denominator,d.numerator
    scale = 10**15
    def copies(ts):
        return [(scale*t+h*dx,scale*t**3+h*dy,t,h) for t in ts for h in (0,1)]
    roles = [copies(ts) for ts in (a,b,c)]
    def orient(p,q,r):
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    bad = []
    for i,j in ((0,1),(0,2),(1,0),(1,2),(2,0),(2,1)):
        count = 0
        for p,q in combinations(roles[i],2):
            vals = [orient(p,q,r) for r in roles[j]]
            if min(vals) <= 0 <= max(vals):
                assert p[2] == q[2]
                count += 1
        bad.append(count)
    low = [p for p in roles[1] if p[2] < 30*m+m//5]
    high = [p for p in roles[1] if p[2] >= 31*m-m//5]
    for i in range(2*m//5,3*m//5):
        p,q = roles[0][2*i:2*i+2]
        assert max(orient(p,q,r) for r in low) < 0 < min(orient(p,q,r) for r in high)
    # Count every determined line to verify the global cap, including cross-copy pairs.
    from math import gcd
    def key(p,q):
        u,v = q[1]-p[1],p[0]-q[0]
        w = -u*p[0]-v*p[1]
        h = gcd(u,v)*(1 if (u,v)>(0,0) else -1)
        return u//h,v//h,w//h
    counts = Counter(key(p,q) for p,q in combinations(sum(roles,[]),2))
    assert max(counts.values()) == 3
    return bad


if __name__ == '__main__':
    m = 16
    e = panel(m)
    pts = sorted(set().union(*e))
    assert all(sum(line)==0 for line in e)
    print('Single cubic, 256 lines. Chambers/min/max/mean/angular mean:',chamber_check(pts,e))
    print('Vertical cut pairs: max/uniform mean/carrier-weighted mean:',carrier_cuts(pts,e))
    assert exhaustive(3) == optimum(3)
    values = [optimum(k) for k in (4,8,12,16,20)]
    assert values == [k*k//2 + 3*k//4 for k in (4,8,12,16,20)]
    print('Exact mutually avoiding optimum for m=4,8,12,16,20:', values)
    print('Distinct marks certified on one cubic by selected grids:',common_cubic(m))
    m = 4
    e = [tuple(Fraction(t,10**8*m) for t in edge) for edge in panel(m)]
    active = sorted(set().union(*e))
    shield = active + [j+Fraction(i,10**9*len(active)) for j in range(1,7)
                       for i in range(len(active))]
    # Integer centers (j,j^3) have triangle width >= 1/217. All perturbed marks
    # are within 1/10000 of their centers, so no projection band this narrow hits three centers.
    assert 2*len(active) < len(shield)//3 and carrier_cuts(shield,e)[0] == m*m
    centers = [(j,j**3) for j in range(7)]
    for u,v,w in combinations(centers,3):
        area2 = abs((v[0]-u[0])*(w[1]-u[1])-(v[1]-u[1])*(w[0]-u[0]))
        longest2 = max((a-c)**2+(b-d)**2 for (a,b),(c,d) in combinations((u,v,w),2))
        assert area2**2 * 217**2 >= longest2
    assert all(any((t-x)**2+(t**3-y)**2 < Fraction(1,10000)**2 for x,y in centers) for t in shield)
    # A different balanced model: first chop off a third, then bisect the rest using a new direction.
    first = set(sorted(shield,key=lambda t:t**3-Fraction(25,4)*t)[:35])
    rest = set(shield)-first
    second = set(sorted(rest,key=lambda t:t**3-Fraction(81,4)*t)[:35])
    third = rest-second
    count = sum(all(any(t in block for t in edge) for block in (first,second,third)) for edge in e)
    assert count > 0
    print(f'Shield: parallel balanced 0, one nonparallel balanced split {count}, carrier maximum 16')
    print('Exact bad secant counts in the six directions of the two cubic panels:',twin_panels(20))
