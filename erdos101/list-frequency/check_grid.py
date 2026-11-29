"""Check a rational rainbow 4 by 4 grid with neither extra role private."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm

def normalize(v):
    n = lcm(*(w.denominator for w in v))
    v = [int(n*w) for w in v]
    d = gcd(*v)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)


def join(p, q):
    a,b,c = p
    x,y,z = q
    return normalize((b*z-c*y, c*x-a*z, a*y-b*x))


def on(p, line):
    return sum(a*b for a,b in zip(p,line)) == 0


def point(t):
    return normalize((1+t*t, t*(1+t*t), 1))


def shifts(t):
    return (t, (t+1)/(1-t), -1/t, (t-1)/(1+t))


def abscissas(marks):
    for u in (0, 1, 2, 3, 4, 5, 6):
        xs = [Q(x+u*y, z) for x,y,z in marks]
        if len(set(xs)) == 4:
            return xs
    raise AssertionError("no separating coordinate")


def color(marks):
    a,b,c,d = abscissas(marks)
    r = (d-c)*(b-a)/((d-a)*(b-c))
    return min(r,1/r,1-r,1/(1-r),r/(r-1),(r-1)/r)


def cap(marks):
    return max(sum(on(p,L) for p in marks) for L in
               {join(p,q) for p,q in combinations(marks,2)})


def grid(u, v):
    a,b = [list(map(point, shifts(t))) for t in (u,v)]
    c = list(map(point,shifts((1-u*v)/(u+v))))
    edges = []
    for i,j in product(range(4), repeat=2):
        k = (-i-j)%4
        L = join(a[i],b[j])
        assert on(c[k],L)
        edges.append((L,(a[i],b[j],c[k])))
    assert len({e[0] for e in edges}) == 16
    return a+b+c, edges


def matching(base, edges):
    candidates = {i: [] for i in range(16)}
    for i,j in combinations(range(16),2):
        L, e = edges[i]
        M, f = edges[j]
        if set(e)&set(f):
            continue
        p = join(L,M)
        if not p[2] or sum(on(p,N) for N,_ in edges) != 2:
            continue
        colors = {color(e+(p,)),color(f+(p,))}
        if len(colors) == 2:
            for x,y in ((i,j),(j,i)):
                candidates[x].append((y,p,colors))
    def walk(rest, points, used, pairs):
        if not rest:
            return pairs if cap(base+points) == 4 else None
        i = min(rest)
        for j,p,colors in candidates[i]:
            if j in rest and used.isdisjoint(colors):
                result = walk(rest-{i,j},points+[p],used|colors,pairs+[(i,j,p)])
                if result:
                    return result
        return None
    return walk(set(range(16)), [], set(), [])


if __name__ == '__main__':
    base, edges = grid(Q(2), Q(5))
    pairs = matching(base, edges)
    assert pairs
    fourth = [p for _,_,p in pairs]
    marks = set(base+fourth)
    assert len(marks) == 20 and cap(marks) == 4
    colors = set()
    for L, e in edges:
        d, = [p for p in fourth if on(p,L)]
        colors.add(color(e+(d,)))
    assert len(colors) == 16
    print("20 rational marks; cap 4; 16 carriers; 16 distinct shape orbits.")
    print("Fourth points cover carrier pairs (zero-based row-major indices):",
          [(i,j) for i,j,_ in pairs])
