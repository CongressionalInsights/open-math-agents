"""Small exact tests of the supported-row certificate for R1.H1."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
from sympy import Matrix


def line(p, q):
    x,y = p
    u,v = q
    raw = (y-v, u-x, x*v-y*u)
    den = lcm(*(a.denominator for a in raw))
    ints = [int(a*den) for a in raw]
    div = gcd(*ints)
    if next(a for a in ints if a) < 0:
        div = -div
    return tuple(a//div for a in ints)


def check(power, m=8):
    rng = Random(61041)
    points = [(F(i),F(i**power)) for i in range(1,m+1)]
    intended = []
    for i,j in combinations(range(m),2):
        x,y = points[i]
        u,v = points[j]
        new = []
        for _ in range(2):
            t = F(rng.randrange(1,10**8),10**8+7)
            new.append(len(points))
            points.append((x+t*(u-x),y+t*(v-y)))
        intended.append((i,j,*new))
    n = len(points)
    assert n == m*m and len(set(points)) == n
    joins = defaultdict(set)
    for i,j in combinations(range(n),2):
        joins[line(points[i],points[j])].update((i,j))
    assert max(map(len,joins.values())) == 4
    assert {tuple(sorted(s)) for s in joins.values() if len(s) == 4} == set(intended)
    rows = []
    for carrier in intended:
        t = {i:points[i][0] for i in carrier}
        row = [0]*n
        for i in carrier:
            row[i] = 1/prod(t[i]-t[j] for j in carrier if i!=j)
        rows.append(row)
    A = Matrix(rows)
    V = Matrix([[1,x,y,x*x,x*y,y*y] for x,y in points])
    assert (A*V).is_zero_matrix
    # A diagonal square minor outside T already has full row rank.
    pivots = A[:,[carrier[2] for carrier in intended]]
    assert pivots.is_diagonal() and all(pivots[i,i] for i in range(len(intended)))
    assert all(sum(i in e for e in intended)==m-1 for i in range(m))
    rank = V[:m,:].rank()
    assert rank == (5 if power==2 else 6)
    if power == 3:
        assert all(V.extract(ids,range(6)).det() != 0 for ids in combinations(range(m),6))
    print(f't^{power}: n={n}, |T|={m}, four-point lines={len(rows)}, '
          f'degree on T={m-1}, supported row dimension=0, quadratic evaluation rank={rank}')


if __name__ == '__main__':
    check(2)
    check(3)
