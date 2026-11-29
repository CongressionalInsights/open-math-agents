"""Exact projective pair-lines and genuine two-pivot reuse on original carriers."""
from collections import Counter
from itertools import combinations, product
from math import gcd


def line(p, q):
    a,b,c = p
    d,e,f = q
    coeff = (b*f-c*e, c*d-a*f, a*e-b*d)
    div = gcd(*coeff)
    if next(k for k in coeff if k) < 0:
        div = -div
    return tuple(k//div for k in coeff)


def rectangular_lift():
    base = [(i+5*j, 7*i+j, 1) for i,j in product(range(4),repeat=2)]
    blocks = [base[i:i+4] for i in range(0,16,4)] + [base[i::4] for i in range(4)]
    horiz, vert = (1,0,0), (0,1,0)
    lifted, graphs = set(), set()
    offsets = (0,-1,3)
    for s,t in product(offsets,repeat=2):
        def shift(p):
            return p[0]+1009*s, p[1]+10007*t, 1
        lifted.update(map(shift,base))
        for block in blocks:
            u,v,w,z = [shift(p)[0] for p in block]
            assert 3*(z-w)*(v-u) == -(z-u)*(v-w)
            graphs.add(line(*map(shift,block[:2])))
    axis = [{line(p,k) for p in lifted} for k in (horiz,vert)]
    counts = Counter(line(p,q) for p,q in combinations(lifted|{horiz,vert},2))
    assert len(lifted)==144 and len(graphs)==72 and max(counts.values())==6
    assert all(counts[l]==6 for l in graphs|axis[0]|axis[1])
    for p in lifted:
        for i in (0,1):
            values = sorted(q[i] for q in lifted if q[1-i]==p[1-i])
            a,b,c = values
            assert 3*(b-a)==c-b
        assert sum(a*p[0]+b*p[1]+c==0 for a,b,c in graphs)==2
    print('144 finite marks, 2 ideal pivots, 72 distinct copied ratio graphs, full bilateral reuse at all 144.')


def original_panel(m=20):
    # A_i, B_j and C_s are distinct real points P(t)=(t,t^3).
    def mark(t):
        return t,t**3,1
    A=[mark(10*m+i) for i in range(m)]
    B=[mark(30*m+j) for j in range(m)]
    C=[mark(-40*m-s) for s in range(2*m-1)]
    incidence = {(i,j):line(A[i],B[j]) for i,j in product(range(m),repeat=2)}
    for (i,j),(a,b,c) in incidence.items():
        x,y,_ = C[i+j]
        assert a*x+b*y+c==0
    assert len(set(incidence.values()))==m*m
    # All four lines touch only high-degree marks after the central choice.
    i,d=8,2
    rescued=0
    for j in range(d,m-d):
        keys = [(i,j),(i+d,j),(i+d,j-d),(i,j+d)]
        assert len({incidence[k] for k in keys})==4
        assert all(min(s+1,2*m-1-s)>=8 for s in (i+j,i+d+j))
        rescued+=1
    print(f'Two original pivots in a 400-line cusp panel reuse a further common neighbor on both lines at {rescued} second-role marks.')


if __name__=='__main__':
    rectangular_lift()
    original_panel()
