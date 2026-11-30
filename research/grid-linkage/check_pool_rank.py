"""Exact ranks for two disjoint reconstructions of all marks of the 4 by 4 grid."""
from fractions import Fraction as Q
from itertools import product


def rank(rows):
    basis = {}
    for r in rows:
        v = list(map(Q, r))
        for j in sorted(basis):
            if v[j]:
                c = v[j]
                v = [a-c*b for a,b in zip(v, basis[j])]
        j = next((i for i,x in enumerate(v) if x), None)
        if j is not None:
            c = v[j]
            basis[j] = [a/c for a in v]
    return len(basis)


def main():
    pts = list(product(range(4), repeat=2))
    color = {p: sum(p) % 2 for p in pts}
    def unit(p, j):
        return [int(i == 2*pts.index(p)+j) for i in range(32)]
    def interpolate(p, a, b, j, va, vb):
        t = Q(p[j]-a[j], b[j]-a[j])
        return [(1-t)*x+t*y for x,y in zip(va, vb)]
    def velocity(p, j, pool):
        if color[p] == pool:
            return unit(p, j)
        # On a vertical line the normal is horizontal and conversely.
        a, b = [q for q in pts if color[q] == pool and q[j] == p[j]]
        return interpolate(p, a, b, 1-j, unit(a, j), unit(b, j))
    same = [[x-y for x,y in zip(velocity(p,j,0), velocity(p,j,1))]
            for p in pts for j in [0,1]]
    diagonals = [[(i,i) for i in range(4)], [(i,3-i) for i in range(4)]]
    crossed = []
    for a,b,c,d in diagonals:
        normal = (a[1]-b[1], b[0]-a[0])
        for p in [c,d]:
            rows = []
            for j in [0,1]:
                expected = interpolate(p, a, b, 0, velocity(a,j,0), velocity(b,j,0))
                rows.append([x-y for x,y in zip(velocity(p,j,1),expected)])
            crossed.append([normal[0]*x + normal[1]*y for x,y in zip(*rows)])
    r0, r1 = rank(same), rank(same+crossed)
    assert r0 == 16 and r1 > r0
    # Slide column x=2 to the right. The two pools still reconstruct the same
    # grid exactly; the same change is transverse to both original diagonals.
    motion = [int(j == 0 and p[0] == 2) for p in pts for j in [0,1]]
    response = lambda row: sum(x*y for x,y in zip(row,motion))
    assert not any(map(response,same)) and any(map(response,crossed))
    print(f'32 seed coordinates: point-agreement rank {r0}, with diagonal joins {r1}.')
    print('Sliding column 2 preserves every point agreement and breaks both diagonal four-lines.')


if __name__ == '__main__':
    main()
