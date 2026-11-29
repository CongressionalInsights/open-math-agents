"""Exact integer incidence tests and modular lower bounds on real matrix ranks."""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt
from random import Random


def basis(rows, prime, limit):
    """A nonzero minor modulo a prime certifies the same lower bound in characteristic zero."""
    pivots = {}
    for row in rows:
        row = [v % prime for v in row]
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                scale = pow(row[i], -1, prime)
                pivots[i] = [v*scale % prime for v in row]
                break
            scale = row[i]
            row = [(x-scale*y) % prime for x,y in zip(row,pivots[i])]
        if len(pivots) == limit:
            break
    return list(pivots.values())


def monomials(p, mod):
    x,y = p
    return [pow(x,i,mod)*pow(y,j,mod) % mod for i in range(4) for j in range(4-i)]


def tensor(a,b):
    return [x*y for x in a for y in b]


def carrier(p,q):
    x,y = p
    u,v = q
    L = (v-y,x-u,u*y-v*x)
    d = gcd(*L)
    if next(k for k in L if k) < 0:
        d = -d
    return tuple(k//d for k in L)


def cusp_union(m=20):
    q = 2*m+1
    shifts = (10*q,30*q,-40*q)
    marks = [[(t,t**3) for t in range(s-m,s+m+1)] for s in shifts]
    origin = marks[0][m]
    def transform(M, p):
        x,y = p[0]-origin[0],p[1]-origin[1]
        a,b,c,d = M
        return a*x+b*y,c*x+d*y
    rng = Random(69)
    pieces = []
    for _ in range(3):
        while True:
            M = [rng.randrange(-10000,10001) for _ in range(4)]
            if M[0]*M[3] == M[1]*M[2]:
                continue
            roles = [[transform(M,p) for p in role] for role in marks]
            edges = [(a,b,roles[2][3*m-i-j]) for i,a in enumerate(roles[0])
                     for j,b in enumerate(roles[1]) if m <= i+j <= 3*m]
            all_edges = [e for _,old in pieces for e in old]+edges
            all_marks = {p for e in all_edges for p in e}
            if len(all_marks) != (len(pieces)+1)*3*q-len(pieces):
                continue
            counts = Counter(carrier(p,z) for p,z in combinations(sorted(all_marks),2))
            targets = {carrier(e[0],e[1]) for e in all_edges}
            if max(counts.values()) == 3 and targets == {L for L,k in counts.items() if k==3}:
                break
        pieces.append((roles,edges))
    prime = 1000003
    ev = {p:monomials(p,prime) for p in all_marks}
    for a,b in combinations(range(3),2):
        bases = [basis((tensor(ev[e[a]],ev[e[b]]) for e in edges),prime,81) for _,edges in pieces]
        assert all(len(x)==81 for x in bases)
        assert len(basis((v for space in bases for v in space),prime,100))==100
    for roles,edges in pieces:
        star = [e for e in edges if e[2]==roles[2][m]]
        assert len(basis((tensor(ev[e[0]],ev[e[1]]) for e in star),prime,100))==18
    degrees = Counter(p for e in all_edges for p in e)
    assert min(degrees.values()) == m+1 and len(all_edges)==3*(3*m*m+3*m+1)
    print(f'{len(all_marks)} integer marks, {len(all_edges)} distinct original exact-three lines, '
          f'minimum degree {m+1}. All three role-pair ranks are 100; each piece has rank 81.')

    return pieces


def local_windows(A,B,C,adjacent):
    """Check actual pairs on two local charts sharing each side block."""
    charts = {}
    pairs = set()
    for i,a in enumerate(A):
        for j,b in enumerate(B):
            if not adjacent(i,j):
                continue
            third = [C(i,j,h) for h in range(len(a)+len(b)-1)]
            assert len(set(third))==len(third)
            labels = set(a+b+third[1:-1])
            assert len(labels)==len(a)+len(b)+len(third)-2
            for u,p in enumerate(a):
                for v,q in enumerate(b):
                    assert (p,q) not in pairs
                    pairs.add((p,q))
            charts[i,j] = labels
    for (i,j),chart in charts.items():
        for (k,l),other in charts.items():
            if i==k or j==l:
                assert len(chart & other)>9
    return len(charts),len(pairs)


def box_windows():
    m,r,t = 20,10,10
    side = range(-10,0)
    tails = [(0,)*(r-1),(1,)*(r-1)]
    offsets = (1,3,-4)
    def label(k,x):
        b = 6*m+5
        u = offsets[k]*b**r + sum(v*b**j for j,v in enumerate(x))
        return (u,u**3)
    A = [[label(0,(x,)+a) for x in side] for a in tails]
    B = [[label(1,(x,)+b) for x in side] for b in tails]
    def C(i,j,h):
        return label(2,(20-h,)+tuple(-a-b for a,b in zip(tails[i],tails[j])))
    charts,pairs = local_windows(A,B,C,lambda i,j: True)
    assert charts==4 and pairs==400
    for i,j in product(range(2),repeat=2):
        for u,v in product(range(t),repeat=2):
            p,q,w=A[i][u],B[j][v],C(i,j,u+v)
            assert p[0]+q[0]+w[0]==0 and carrier(p,q)==carrier(p,w)
    print('Ten-dimensional seed box: four exact 10-by-10 charts, 400 original pairs, '
          '10 shared marks along each incident pair of blocks.')


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def cyclic_table(m=127):
    # A cyclotomic reduction of a real nodal cubic, z=exp(2i theta), t=tan(theta).
    # m is odd prime, so images of i and the primitive m-th root can be chosen independently.
    for p in range(4*m+1,200000,4*m):
        if not prime(p):
            continue
        unit=next(x for x in range(2,p) if x*x%p==p-1)
        root=next(w for v in range(2,p) if (w:=pow(v,(p-1)//m,p))!=1)
        def coset(t):
            z=(1+unit*t)*pow((1-unit*t)%p,-1,p)%p
            return [z*pow(root,h,p)%p for h in range(m)]
        if any((1-unit*t)%p==0 for t in (2,5,-9*pow(7,-1,p)%p)):
            continue
        zs=[coset(t) for t in (2,5,-9*pow(7,-1,p)%p)]
        if any(p-1 in s for s in zs) or len(set().union(*zs))!=3*m:
            continue
        break
    else:
        raise AssertionError('no good reduction')
    def param(z):
        return (z-1)*pow(unit*(z+1)%p,-1,p)%p
    roles = [[param(z) for z in group] for group in zs]
    assert all((t*u+(t+u)*roles[2][(-i-j)%m]-1)%p==0
               for i,t in enumerate(roles[0]) for j,u in enumerate(roles[1]))
    def ev(t):
        x=(1+t*t)%p
        return monomials((x,t*x),p)
    A,B = [[ev(t) for t in role] for role in roles[:2]]
    assert len(basis((tensor(a,b) for a in A for b in B),p,81))==81
    def degree_ten(t):
        x=(1+t*t)%p
        y=t*x%p
        return [pow(x,h,p)*pow(y,k,p)%p for h in range(11) for k in range(11-h)]
    local_rank=len(basis((tensor(degree_ten(a),degree_ten(roles[1][-i%m]))
                          for i,a in enumerate(roles[0])),p,66))
    assert local_rank==60
    t=10
    blocks=[[[(side,i) for i in range(s,s+t)] for s in range(0,m-t+1,t)] for side in (0,1)]
    charts,pairs=local_windows(*blocks,lambda i,j,h:(2,(-t*(i+j)-h)%m),lambda i,j:True)
    assert charts==144 and pairs==14400
    print(f'Order-{m} real cyclic table, good reduction mod {p}: {m*m} original pairs, rank 81; '
          f'{charts} overlapping interval charts account for {pairs} pairs; degree-10 pinned rank {local_rank} mod {p}.')


def elevated_star(d=10):
    # Coefficients after substituting b=7-a. Rows for all powers appearing on the cusp.
    exponents=sorted({i+3*j for i in range(d+1) for j in range(d+1-i)})
    def coefficients(i,j):
        row=[0]*(6*d+1)
        for k in range(j+1):
            row[i+k]=comb(j,k)*7**(j-k)*(-1)**k
        return row
    rank=len(basis((coefficients(i,j) for i in exponents for j in exponents),1000003,6*d+1))
    assert rank==6*d < comb(d+2,2)
    print(f'Degree-{d} cusp star: exact rank {rank} on at least {6*d+1} distinct parameters; '
          f'one plane endpoint has {comb(d+2,2)} monomials.')


def full_concurrent_template():
    rng = Random(101)
    mod = 1000003
    while True:
        pairs = []
        nodes = {(0,0)}
        for ratio in (2,3,4,5):
            block = []
            for _ in range(28):
                x,y = rng.randrange(10**7),rng.randrange(10**7)
                a,b = (x,y),(ratio*x,ratio*y)
                pairs.append((a,b))
                nodes.update((a,b))
                block.append([pow(x,i,mod)*pow(y,j,mod)%mod
                              for i in range(7) for j in range(7-i)])
            if len(basis(block,mod,28))!=28:
                break
        else:
            counts = Counter(carrier(a,b) for a,b in combinations(sorted(nodes),2))
            if len(nodes)==225 and max(counts.values())==3 and sum(k==3 for k in counts.values())==112:
                break
    rank=len(basis((tensor(monomials(a,mod),monomials(b,mod)) for a,b in pairs),mod,100))
    assert rank==64
    print('225-mark tag configuration, 112 exact-three lines through the hub; '
          'cubic tensor rank 64, the full rank allowed by concurrency.')


if __name__=='__main__':
    assert prime(1000003)
    cusp_union()
    box_windows()
    cyclic_table()
    elevated_star()
    full_concurrent_template()
