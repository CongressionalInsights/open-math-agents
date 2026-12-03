"""Exact controls for adaptive cubic selection and repeated opposite mate chords."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import json
import sys

import sympy as sp

siblings = Path(__file__).resolve().parent.parent
for folder in ("marked-ray-planes-partner-growth", "grid-incidences-reciprocal-partners",
               "pinned-grids-carrier-spectra", "corridor-interpolation", "pencil-agreement-faces"):
    sys.path.append(str(siblings / folder))
from check_corridor_interpolation import cross, dot, integer_vector, primitive
from check_grid_incidences_reciprocal_partners import forms, parameters
from check_marked_ray_planes_partner_growth import secants
from check_pinned_grids_carrier_spectra import A, AP, B, BP, BASE, coefficient, grid, meet


def cusp(t):
    return t, t**3, 1


def adaptive_blocks():
    left, right, moving = range(5, 30, 5), range(40, 70, 5), range(100, 140, 5)
    successful = 0
    for a,b in product(left,right):
        o = -a-b-1
        p,q,r = cusp(a),cusp(b),cusp(o)
        def baseline(t):
            v = cusp(t)
            return dot(v,cross(q,r)),dot(v,cross(r,p)),dot(v,cross(p,q))
        ap,bp = baseline(a+1),baseline(b+1)
        scales = (Q(bp[2],bp[0]), Q(ap[2],ap[1]), 1)
        def mark(t):
            return integer_vector([s*x for s,x in zip(scales,baseline(t))])
        assert [mark(t) for t in (a,a+1,b,b+1,o)] == [A,AP,B,BP,BASE]
        anchors = []
        for t in moving:
            z,zp = mark(t),mark(t+1)
            pts,_,_,u,v = grid(z,zp)
            assert (u,v)==(mark(-b-t-1),mark(-a-t-1))
            assert dot(cross(A,z),mark(-a-t)) == dot(cross(B,z),mark(-b-t)) == 0
            anchors.append((pts,parameters(z,zp)))
        for idx,(pts,params) in enumerate(anchors):
            for j,t in enumerate(moving):
                if idx==j:
                    continue
                z,w = mark(t),mark(-a-t-1)
                assert z not in pts and w not in (z,AP) and dot(cross(AP,z),w)==0
                f,g = forms(params,z)
                h,k = forms(params,w)
                assert (f,g)!=(0,0) and f*k==g*h
                successful+=1
    return dict(fixed_links=len(left)*len(right), grids_per_link=len(moving),
                verified_ordered_hits=successful)


def six_real_crossings():
    a,t = sp.symbols("a t")
    # Off-cusp W=(-1,-2). The two translated secants through W have these equations.
    p = (a+2)*(t+1)*(a+t)-1
    q = (a+1)*(t+3)*(a+t+1)-1
    sextic = -2*a**6-6*a**5+10*a**4+44*a**3+22*a**2-32*a-23
    coef, offset = 3*a**2+9*a+6, 2*a**3+9*a**2+13*a+5
    assert sp.expand(sp.resultant(p,q,t)-sextic)==0
    for f in (p,q):
        num = sp.together(f.subs(t,-offset/coef)).as_numer_denom()[0]
        assert sp.rem(num,sextic,a)==0
    assert sp.gcd(sextic,coef)==1
    for s in (a,a-2,a+1,a-1):
        assert sp.gcd(sextic,offset+coef*s)==1
    t_eliminant=sp.resultant(p,q,a)
    assert sp.expand(t_eliminant-(t**3+3*t**2-t-5)**2)==0
    t_values=a**3+3*a**2-a-5
    assert sp.Poly(t_values,a).count_roots(-sp.oo,sp.oo)==3
    endpoint_sets=(sextic,sextic.subs(a,a-1),t_values,t_values.subs(a,a-2))
    assert all(sp.gcd(f,g)==1 for f,g in combinations(endpoint_sets,2))
    bounds = [((-5,2),(-7,3)),((-2,1),(-9,5)),((-3,2),(-4,3)),
              ((-1,1),(-4,5)),((6,7),(1,1)),((5,2),(8,3))]
    for lo,hi in bounds:
        assert sextic.subs(a,sp.Rational(*lo))*sextic.subs(a,sp.Rational(*hi)) < 0
    return dict(real_proper_preimages=len(bounds), first_primary_pairs=6, second_primary_pairs=3,
                fixed_point=[-1,-2], shifts=[1,2])


def recover_third_pairs():
    aa,zz=range(5,45,5),range(100,145,5)
    records={}
    for a,z in product(aa,zz):
        records.setdefault(-1-a-z,[]).append((a,z))
    good=set()
    bad=0
    recovered=0
    for idx,(b,cells) in enumerate(sorted(records.items())):
        if idx%5==1:
            cells=cells[:1]
            a,z=cells[0]
            mate=primitive(tuple(17*x+19*y for x,y in zip(cusp(a),cusp(z))))
            assert mate[1]*mate[2]**2!=mate[0]**3
            bad+=1
        else:
            mate=cusp(b+1)
            good.update((a,z,b) for a,z in cells)
        for a,z in cells:
            assert dot(cross(cusp(a+1),cusp(z)),cusp(b))==0
            assert dot(cross(cusp(a),cusp(z+1)),cusp(b))==0
            assert dot(cross(cusp(a),cusp(z)),mate)==0
        if len(cells)>1:
            (a,z),(a1,z1)=cells[:2]
            assert meet(cusp(a),cusp(z),cusp(a1),cusp(z1))==primitive(cusp(b+1))
            recovered+=1
    az={(a,z) for a,z,b in good}
    ab={(a,b) for a,z,b in good}
    zb={(z,b) for a,z,b in good}
    triangles=0
    for a,z,b in product(aa,zz,records):
        if (a,z,b) in good or not ((a,z) in az and (a,b) in ab and (z,b) in zb):
            continue
        points={cusp(s) for s in (a,a+1,z,z+1,b,b+1)}
        for x,y in combinations((a,z,b),2):
            w=meet(cusp(x+1),cusp(y),cusp(x),cusp(y+1))
            assert w==primitive(cusp(-1-x-y))
            points.add(cusp(-1-x-y))
        assert len(points)==9
        triangles+=1
    return dict(retained_records=len(good), faulty_single_record_mates=bad,
                mates_recovered_from_two_true_secants=recovered, proper_cubic_grids=triangles)


def opposite_rectangle():
    rng = Random(1016912)
    nr,nc,ns = 3,4,3
    marks,carriers = set(),[]
    def free():
        p=(rng.randrange(1000,999999),rng.randrange(1000,999999),1)
        assert p not in marks
        marks.add(p)
        return p
    rows,cols = [free() for _ in range(nr)],[free() for _ in range(nc)]
    def complete(i,p,k,q):
        line=[None]*4
        line[i],line[k]=p,q
        scale=rng.randrange(2003,9999991)
        for h in sorted(set(range(4))-{i,k}):
            s=scale*Q(h-i,k-h)
            line[h]=integer_vector([x+s*y for x,y in zip(p,q)])
            assert line[h] not in marks
            marks.add(line[h])
        carriers.append(tuple(line))
        return tuple(line)
    partners=[complete(0,free(),1,free()) for _ in range(ns)]
    chord_hits={(u,v):set() for u,v in product(rows,cols)}
    all_hits=[]
    for f in partners:
        q,w=f[2],f[3]
        ds={v:complete(1,v,2,q) for v in cols}
        gs={u:complete(0,u,2,q) for u in rows}
        hs={v:complete(0,ds[v][0],3,w) for v in cols}
        back={}
        for u,v in product(rows,cols):
            root,other,side=ds[v],gs[u],hs[v]
            a,b=root[0],other[1]
            e=complete(0,a,1,b)
            T=meet(a,b,u,v)
            reverse=meet(q,w,root[3],side[2])
            assert T not in e and reverse not in f
            assert meet(a,v,b,u)==q
            assert coefficient(a,q,v)*coefficient(q,b,u)==-coefficient(a,b,T)
            assert coefficient(q,a,root[3])*coefficient(a,w,side[2])==-coefficient(q,w,reverse)
            assert dot(T,cross(root[3],other[3]))!=0
            assert dot(reverse,cross(root[1],side[1]))!=0
            assert back.setdefault(v,reverse)==reverse
            chord_hits[u,v].add(T)
            all_hits.append(T)
        assert len(set(back.values()))==nc
    assert all(len(v)==ns for v in chord_hits.values())
    assert len(set(all_hits))==nr*nc*ns
    all_secants=secants(marks)
    assert {frozenset(z) for z in all_secants.values() if len(z)>2}==set(map(frozenset,carriers))
    for u,v in chord_hits:
        assert all_secants[primitive(cross(u,v))]=={u,v}
    for T in all_hits:
        assert sum(dot(T,line)==0 for line in all_secants)==2
    assert all(coefficient(l[0],l[1],l[2])/coefficient(l[0],l[1],l[3])==Q(4,3)
               for l in carriers)
    hist=Counter(map(len,all_secants.values()))
    assert hist[2]+6*hist[4]==comb(len(marks),2)
    return dict(mate_rows=nr,mate_columns=nc,partners=ns,marks=len(marks),four_lines=hist[4],
                ordinary_secants=hist[2],ordinary_common_chords=nr*nc,
                different_true_bases_per_chord=ns,measured_sites_on_exactly_two_secants=len(all_hits),
                checked_directed_nonconcurrences=2*len(all_hits))


if __name__=="__main__":
    print(json.dumps(dict(blocks=adaptive_blocks(),third_pairs=recover_third_pairs(),six=six_real_crossings(),
                          mates=opposite_rectangle()),indent=2))
