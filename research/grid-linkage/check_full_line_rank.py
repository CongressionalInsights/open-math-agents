"""Exact original-line Jacobians, affine lifts, and cross-ratio differentials."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd


def census(points, k, lower):
    lines = []
    for i, (x,y) in enumerate(points):
        slopes = defaultdict(list)
        for j in range(i+1, len(points)):
            a,b = points[j][0]-x, points[j][1]-y
            g = gcd(a,b)
            assert g
            if a < 0 or (a == 0 and b < 0):
                g = -g
            slopes[a//g,b//g].append(j)
        assert all(len(rest) < k for rest in slopes.values())
        # A direction seen only from i onward may be a suffix of a longer line.
        for rest in slopes.values():
            if len(rest)+1 >= lower:
                h = rest[0]
                dx,dy = points[h][0]-x, points[h][1]-y
                if not any(dx*(v-y) == dy*(u-x) for u,v in points[:i]):
                    lines.append((i,*rest))
    return lines


def rank(rows, prime=None):
    pivots = {}
    for row in rows:
        a = {i:(v % prime if prime else Q(v)) for i,v in row.items() if v}
        a = {i:v for i,v in a.items() if v}
        while a:
            i = min(a)
            c = a[i]
            if i not in pivots:
                inv = pow(c,-1,prime) if prime else 1/c
                pivots[i] = {j:(x*inv % prime if prime else x*inv) for j,x in a.items()}
                break
            for j,v in pivots[i].items():
                val = a.get(j,0)-c*v
                if prime:
                    val %= prime
                if val:
                    a[j] = val
                else:
                    a.pop(j,None)
    return len(pivots)


def matrices(points, edges):
    jac, lift, ratios = [], [], []
    for e in edges:
        p,q,*rest = e
        x,y = points[p]
        dx,dy = points[q][0]-x, points[q][1]-y
        axis = 0 if dx else 1
        val = {i:points[i][axis] for i in e}
        for r in rest:
            row = {p:val[q]-val[r], q:val[r]-val[p], r:val[p]-val[q]}
            lift.append(row)
            jac.append({2*i+j:c*n for i,c in row.items() for j,n in enumerate((-dy,dx))})
        if len(e) == 4:
            den = {i:prod_int(val[i]-val[j] for j in e if j!=i) for i in e}
            common = prod_int(den.values())
            ratios.append({2*i+axis:common//v for i,v in den.items()})
    return jac,lift,ratios


def prod_int(xs):
    z=1
    for x in xs:
        z*=x
    return z


def report(name, points, edges):
    jac,lift,ratios = matrices(points,edges)
    prime=10007
    ranks = [rank(m,prime) for m in (jac,lift,jac+ratios)]
    # Exact elimination independently excludes rank loss modulo this prime.
    assert ranks == [rank(m) for m in (jac,lift,jac+ratios)]
    comps = [{i} for i in range(len(points))]
    for e in edges:
        S = set(e)
        old, comps = comps, []
        for C in old:
            if C & S:
                S |= C
            else:
                comps.append(C)
        comps.append(S)
    n=len(points)
    j,a,jx=ranks
    ell=n-a
    cam=3*ell-len(comps)
    answer=(n,len(edges),j,2*n-j-8,ell,cam-8,2*n-jx-cam,jx-j)
    print(name,answer)
    assert all(i>=0 for i in answer)
    return answer


def tagged_product():
    # Same four-time, two-sphere proper-grid fixture as CarrierWitness.
    def plus(p,q,a,b):
        return tuple(a*x+b*y for x,y in zip(p,q))
    def four(p,q):
        return plus(p,q,2,-1),p,q,plus(q,p,2,-1)
    w = [(2,-2,0,0,0,0),(0,2,-2,0,0,0),(-2,0,2,0,0,0)]
    b=(0,0,0,1,1,2)
    template=[four(plus(b,tuple(x//2 for x in w[j]),1,-1),w[k]) for _,j,k in permutations(range(3))]
    initial=[four(p,q) for p,q in permutations(product([-1,1],repeat=2),2)
             if sum((x-y)**2 for x,y in zip(p,q))==4]
    columns=((101,337),(211,547),(311,929),(487,797),(599,229),
             (677,43),(937,283),(353,739),(787,457))
    def image(p):
        return tuple(sum(x*c[i] for x,c in zip(p,columns)) for i in [0,1])
    sections = {frozenset(image((t,)+a[t]+b[t]) for t in range(4)) for a,b in product(initial,template)}
    points=sorted(set.union(set(),*sections))
    edges=census(points,4,4)
    assert len(points)==96 and len(edges)==48
    assert {frozenset(points[i] for i in e) for e in edges}==sections
    return points,edges


def translation_residual(points, edge, group, shifts):
    a,b,*rest = edge
    ox,oy = points[a]
    dx,dy = points[b][0]-ox, points[b][1]-oy
    normal = lambda i: -dy*shifts[group[i]][0]+dx*shifts[group[i]][1]
    axis = 0 if dx else 1
    h = points[b][axis]-points[a][axis]
    return any(h*(normal(i)-normal(a)) != (points[i][axis]-points[a][axis])*(normal(b)-normal(a))
               for i in rest)


def slab_control(P,E):
    offset = (39827,310617)
    points = [(x+j*offset[0],y+j*offset[1]) for j in range(4) for x,y in P]
    group = [i//len(P) for i in range(len(points))]
    edges = census(points,4,4)
    vertical = [e for e in edges if len({i%len(P) for i in e})==1]
    internal = [e for e in edges if len({group[i] for i in e})==1]
    mixed = set(edges)-set(vertical)-set(internal)
    assert (len(vertical),len(internal),len(mixed)) == (len(P),4*len(E),2*len(E))
    affine = [(j,2*j-1) for j in range(4)]
    shifted = [(0,0),(0,0),(3,7),(0,0)]
    assert not any(translation_residual(points,e,group,affine) for e in edges)
    failures = [sum(translation_residual(points,e,group,shifted) for e in cat)
                for cat in [internal,mixed,vertical]]
    assert failures == [0,len(mixed),len(vertical)]
    print('Four slabs:', len(edges), 'full four-lines; failed internal, mixed, fiber', failures)


def cusp_families():
    points=[(t,t**3) for t in range(-25,26)]
    edges=census(points,3,3)
    a=report('intact cusp', points,edges)
    assert a[3]==2
    shifts=[(0,0),(100003,1000231),(-310019,712693)]
    moved=[(t+shifts[t%3][0],y+shifts[t%3][1]) for t,y in points]
    split=census(moved,3,3)
    assert set(split)=={e for e in edges if len({points[i][0]%3 for i in e})==1}
    assert report('three translated classes', moved,split)[3]==22
    for j in [-1,0,1]:
        labels = [3*u+j for u in range(-8,9)]
        P=[(t,t**3) for t in labels]
        assert report('base class '+str(j), P,census(P,3,3))[3]==2

    # Glue a single point of the second copy to an ordinary secant of the first.
    P=[(t,t**3) for t in range(-8,9)]
    a,b=P[-2:]
    v=(a[0]+113*(b[0]-a[0]),a[1]+113*(b[1]-a[1]))
    B=[(v[0]+101*x+37*y,v[1]+71*x+239*y) for x,y in P]
    Z=P+B
    lines=census(Z,3,3)
    mixed=[e for e in lines if e[0]<len(P)<=e[-1]]
    assert len(mixed)==1
    assert report('two cusps, one bridge', Z, lines)[3]==11
    group = [int(i>=len(P)) for i in range(len(Z))]
    assert [e for e in lines if translation_residual(Z,e,group,[(0,0),(0,1)])] == mixed
    def period(cycle):
        e2=e3=0
        for p,q in zip(cycle,cycle[1:]+cycle[:1]):
            slope, intercept = p*p+p*q+q*q, -p*q*(p+q)
            assert -p-q in range(-8,9) and len({p,q,-p-q})==3
            e2 += 2*intercept*(q-p)
            e3 += 6*slope*intercept*(q-p)
        return e2,e3
    a,b=period([0,1,2])
    c,d=period([0,1,3])
    assert a*d-b*c == 10368
    print('One-bridge translation fails exactly one full triple; cusp period determinant', a*d-b*c)


if __name__=='__main__':
    print('(marks, original lines, Jacobian rank, nullity minus PGL, lift dimension, '
          'camera minus PGL, period rank, cross-ratio rank)')
    P,E=tagged_product()
    assert report('four-time product',P,E) == (96,48,96,88,12,26,14,48)
    slab_control(P,E)
    cusp_families()
