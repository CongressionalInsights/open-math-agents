"""Check two physical pencils and four-point shapes by integer projective geometry."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,product
from math import lcm
from pathlib import Path
import json

here=Path(__file__).resolve().parent
helper="check_trimmed_rows_shared_spectra.py"
path=next(p for p in (here/helper,here.parent/"trimmed-rows-shared-spectra"/helper) if p.exists())
spec=spec_from_file_location("integer_geometry",path)
geo=module_from_spec(spec)
spec.loader.exec_module(geo)
det,cross=geo.det,geo.cross


def singular(rows):
    return not geo.full_rank_mod(rows) and geo.singular_exact(rows)


def conic_vector(c,p,z):
    e,f=(1,0,0),(0,1,0)
    assert det(c,e,f)
    a,b=det(c,p,e),det(c,p,f)
    d,h=det(c,z,e),det(c,z,f)
    assert a*h!=b*d
    u,v,w=a*d,a*h+b*d,b*h
    return geo.primitive((u*u,u*v,u*w,v*v,v*w,w*w))


def verify_green(rows,cols,outs,expected,pivots,controls=None):
    points={p for ls in (rows,cols,outs) for pair in ls for p in pair}
    assert len(points)==2*(len(rows)+len(cols)+len(outs))
    cap,_=geo.line_cap(points)
    assert cap==3
    byout={p:(k,pp) for k,(p,pp) in enumerate(outs)}
    actual=set()
    for (i,(p,pp)),(j,(z,zp)) in product(enumerate(rows),enumerate(cols)):
        a,b=cross(pp,z),cross(p,zp)
        if a!=b:
            point=cross(a,b)
            if point in byout:
                k,bp=byout[point]
                if not det(p,z,bp): actual.add((i,j,k))
    assert actual==expected
    bank={k for i,j,k in actual if i==0}
    row_neighbors=[{k for a,j,k in actual if a==i} & bank for i in range(len(rows))]
    col_neighbors=[{k for i,a,k in actual if a==j} & bank for j in range(len(cols))]
    counts=Counter()
    for k in pivots:
        b,bp=outs[k]
        origin=(0,0,1)
        def xy(p):
            return Q(det(p,bp,origin),det(b,bp,p)),Q(det(b,p,origin),det(b,bp,p))
        edges=[(i,j) for i,j,o in actual if o==k]
        readings={e:(*xy(rows[e[0]][0]),xy(cols[e[1]][0])[1]) for e in edges}
        alts={e:row_neighbors[e[0]] & col_neighbors[e[1]]-{k} for e in edges}
        if controls is not None:
            assert all(a==controls[k] for a in alts.values())
        coords={(c,e):conic_vector(outs[c][0],rows[e[0]][0],cols[e[1]][0]) for e in edges for c in alts[e]}
        for six in combinations(edges,6):
            eligible=set.intersection(*(alts[e] for e in six))
            if len(eligible)<2: continue
            passed={c:singular([coords[c,e] for e in six]) for c in eligible}
            pairs=sum(1 for c,d in combinations(eligible,2) if passed[c] and passed[d])
            counts["unordered_sixes_with_two_alternatives"]+=1
            counts["six_and_alternative_pairs"]+=len(eligible)*(len(eligible)-1)//2
            counts["two_conic_successes"]+=pairs
            for anchor in six:
                t=readings[anchor][1]
                matrix=[]
                for e in six:
                    if e==anchor: continue
                    x,y,z=readings[e]
                    w=(t-y)*(t-z)
                    vec=[1,x,x*x,w,x*w]
                    den=lcm(*(a.denominator for a in vec))
                    matrix.append([int(a*den) for a in vec])
                hit=singular(matrix)
                counts["distinguished_sixth_probes"]+=1
                counts["sixth_probe_successes"]+=hit
    return dict(marks=len(points),records=len(actual),cap=cap,tested_pivots=len(pivots),**counts)


def green():
    m=7
    A=list(map(frozenset,combinations(range(m),2)))
    Z=list(map(frozenset,combinations(range(m),3)))
    B=list(map(frozenset,combinations(range(m),5)))
    bits=list(product(range(2),repeat=2))
    project=geo.projection(m+5,457801)
    def mark(w,S,extra,tag,h):
        return project((w,*(int(i in S) for i in range(m)),*extra,tag,h))
    rows=[(mark(0,S,v,1,1),mark(0,S,v,1,0)) for S,v in product(A,bits)]
    cols=[(mark(1,S,v,0,0),mark(1,S,v,0,-1)) for S,v in product(Z,bits)]
    outs=[(mark(1,S,v,1,0),mark(1,S,v,1,1)) for S,v in product(B,bits)]
    true=set()
    for i,j in product(range(len(rows)),range(len(cols))):
        a,z=A[i//4],Z[j//4]
        w=tuple(x+y for x,y in zip(bits[i%4],bits[j%4]))
        if not a&z and w in bits: true.add((i,j,4*B.index(a|z)+bits.index(w)))
    pivots=[4*k for k,b in enumerate(B) if A[0]<=b]
    sparse=verify_green(rows,cols,outs,true,pivots,{k:{k+1,k+2,k+3} for k in pivots})
    assert sparse["sixth_probe_successes"]==0
    def pair(t):
        return (t,t**3,1),(t+1,(t+1)**3,1)
    n=9
    rows=[pair(100+10*i) for i in range(n)]
    outs=[pair(403+10*i) for i in range(n)]
    cols=[pair(-504-10*i) for i in range(2*n-1)]
    true={(i,i+j,j) for i,j in product(range(n),repeat=2)}
    good=verify_green(rows,cols,outs,true,range(n))
    assert good["two_conic_successes"]==good["six_and_alternative_pairs"]>0
    assert good["sixth_probe_successes"]==good["distinguished_sixth_probes"]
    return dict(sphere_with_bits=sparse,cubic=good)


def erdos():
    side,shift=18,12
    project=geo.projection(4,789302)
    def mark(x,y,h):
        return project((1,x,y,x*x+y*y+h))
    pts={(x,y,h):mark(x,y,h) for x,y,h in product(range(side),range(side),(0,shift))}
    assert len(set(pts.values()))==2*side**2
    cap,four=geo.line_cap(pts.values())
    assert cap==4
    counts=Counter()
    pins=0
    used=set()
    for x,y in product(range(side-13),repeat=2):
        pins+=1
        freq=Counter()
        K=pts[x,y,0]
        for j,q in ((1,12),(2,6),(3,4)):
            for u,v in ((1,0),(0,1)):
                a=pts[x+(j+q)*u,y+(j+q)*v,0]
                b=pts[x+j*u,y+j*v,shift]
                l=pts[x+q*u,y+q*v,shift]
                assert det(a,K,b)==det(a,K,l)==0 and len({a,K,b,l})==4
                off=(0,0,1)
                shape=Q(det(a,b,off)*det(l,K,off),det(b,K,off)*det(a,l,off))
                assert shape==Q(q*q,j*j)
                freq[shape]+=1
                line=cross(a,K)
                assert line not in used
                used.add(line)
        assert sorted(freq.values())==[2,2,2]
        counts.update(freq)
    return dict(marks=len(pts),cap=cap,all_four_point_lines=four,common_pins=pins,
                selected_distinct_lines=len(used),per_shape={str(k):v for k,v in sorted(counts.items())})


if __name__=="__main__":
    print(json.dumps(dict(green=green(),erdos=erdos()),indent=2))
