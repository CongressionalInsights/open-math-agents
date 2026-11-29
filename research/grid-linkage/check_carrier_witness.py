"""Exact real controls for four-line visibility, proper grids, and the anchor overlap."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
import sympy as sp


def line(p,q):
    a,b = q[1]-p[1], p[0]-q[0]
    c = -a*p[0]-b*p[1]
    g = gcd(gcd(a,b),c) * (1 if (a,b)>(0,0) else -1)
    return (a//g,b//g,c//g)


def original_lines(pts):
    counts = Counter(line(x,y) for x,y in combinations(pts,2))
    assert max(counts.values()) == 6
    return {frozenset(p for p in pts if a*p[0]+b*p[1]+c==0)
            for (a,b,c),k in counts.items() if k==6}


def visibility(pts,edges):
    neighbors = {p:set() for p in pts}
    for e in edges:
        for p in e: neighbors[p].update(e-{p})
    hits = Counter(len(neighbors[p]&e) for e in edges for p in pts-e)
    rectangles = sum(any(all(y in neighbors[x] for x,y in product(s,t))
                         for s in combinations(e,2) for t in combinations(f,2))
                     for e,f in combinations(edges,2) if not e&f)
    return hits,rectangles


def combine(a,b,k,l):
    return tuple(k*x+l*y for x,y in zip(a,b))


def four(p,q):
    return combine(p,q,2,-1),p,q,combine(q,p,2,-1)


def template():
    w = [(2,-2,0,0,0,0),(0,2,-2,0,0,0),(-2,0,2,0,0,0)]
    b = (0,0,0,1,1,2)
    functions = {}
    for i,j,k in permutations(range(3)):
        p = combine(b,tuple(x//2 for x in w[j]),1,-1)
        f = four(p,w[k])
        assert f[0] == combine(b,w[i],2,1)
        functions[i,j,k] = f
    return functions


def check_products():
    # Fixed integer map; enumerate every pair afterwards to check the line cap.
    base = list(product((-1,1),repeat=2))
    A = [four(p,q) for p,q in permutations(base,2)
         if sum((x-y)**2 for x,y in zip(p,q))==4]
    G = template()
    def project(t,v):
        p = (t,)+v
        cols = ((101,337),(211,547),(311,929),(487,797),(599,229),
                (677,43),(937,283),(353,739),(787,457))
        return tuple(sum(x*col[j] for x,col in zip(p,cols)) for j in (0,1))
    def mark(a,g,t):
        return project(t,a[t]+G[g][t])
    edges = {frozenset(mark(a,g,t) for t in range(4)) for a in A for g in G}
    pts = set.union(set(),*edges)
    assert len(pts)==96 and len(edges)==48 and edges==original_lines(pts)
    rows = [(0,1,2),(1,2,0),(2,0,1)]
    for a in A:
        triples = {g:set(mark(a,g,t) for t in range(3)) for g in G}
        assert len(set.union(*(triples[g] for g in rows)))==9
        assert all(len(triples[r]&triples[c])==1 for r in rows for c in G if c not in rows)
        assert all(not (triples[i]&triples[j]) for side in (rows,set(G)-set(rows))
                   for i,j in combinations(side,2))
    hits,rect = visibility(pts,edges)
    assert rect==0 and max(hits)==1
    print('Tagged real product:',len(pts),'marks,',len(edges),'four-lines,',
          len(A),'displayed proper grids; external visibility counts',dict(sorted(hits.items())))
    square = set(product(range(4),repeat=2))
    E = original_lines(square)
    hits,rect = visibility(square,E)
    assert len(E)==10 and rect>0 and max(hits)>=2
    print('Planar 4 by 4 square:',len(E),'four-lines;',rect,'unordered disjoint pairs with four cross joins; external visibility',dict(sorted(hits.items())))


def check_fourth_column():
    # Three row sections and four column sections f(t)=a+t*b.
    # Subtract row zero everywhere. The remaining twelve unknowns have twelve equations.
    P = list(permutations(range(4)))
    determinants = Counter()
    for a,b in product(P,repeat=2):
        table=(P[0],a,b)
        if not all(len(set(col))==3 for col in zip(*table)): continue
        M=[]
        for i,row in enumerate(table):
            for j,t in enumerate(row):
                eq=[0]*12
                if i: eq[2*i-2:2*i]=[1,t]
                eq[4+2*j:6+2*j]=[-1,-t]
                M.append(eq)
        determinants[abs(int(sp.Matrix(M).det(method='domain-ge')))]+=1
    assert sum(determinants.values())==24 and 0 not in determinants
    print('All three-by-four tag rectangles: absolute determinants',dict(sorted(determinants.items())))


def overlap():
    X,Y=sp.symbols('X Y')
    base0=(0,3,11);base1=(2,7,18)
    def pencil(perm,height):
        cols = [X-a-(base1[j]-a)*Y for a,j in zip(base0,perm)]
        third = tuple(a+(base1[j]-a)*height for a,j in zip(base0,perm))
        points = set(zip(base0,[0]*3))|set(zip(base1,[1]*3))|set(zip(third,[height]*3))
        assert len(points)==9
        return points,[sp.Poly(v,X,Y) for v in (Y*(Y-1)*(Y-height),sp.prod(cols))]
    u,F=pencil((0,1,2),2)
    # Tilt the last row so the three row factors of the two grids do not all
    # belong to the one pencil of horizontal lines.
    cols=[X-a-(base1[j]-a)*Y for a,j in zip(base0,(1,2,0))]
    last=X+4*Y-71
    extra={tuple(sp.linsolve([l,last],(X,Y)))[0] for l in cols}
    v=set(zip(base0,[0]*3))|set(zip(base1,[1]*3))|extra
    H=F+[sp.Poly(z,X,Y) for z in (Y*(Y-1)*last,sp.prod(cols))]
    rank=sp.Matrix([[p.coeff_monomial(X**i*Y**j) for i in range(4) for j in range(4-i)] for p in H]).rank()
    assert len(v)==9 and len(u&v)==6 and rank==4
    print('Two proper skew pencils:',len(u|v),'distinct base marks, six shared; generator rank',rank)


if __name__=='__main__':
    check_products()
    check_fourth_column()
    overlap()
