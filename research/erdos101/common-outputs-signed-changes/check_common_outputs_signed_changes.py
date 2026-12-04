"""Exact induced Green incidences and changes at genuinely marked Erdős references."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path
import json

here = Path(__file__).resolve().parent
name = "check_trimmed_rows_shared_spectra.py"
path = next(p for p in (here/name, here.parent/"trimmed-rows-shared-spectra"/name) if p.exists())
spec = spec_from_file_location("integer_geometry", path)
geo = module_from_spec(spec)
spec.loader.exec_module(geo)
cross,det = geo.cross,geo.det


def green_table(rows,cols,outs,expected,tag):
    points = {p for family in (rows,cols,outs) for pair in family for p in pair}
    assert len(points)==2*(len(rows)+len(cols)+len(outs))
    cap,_ = geo.line_cap(points)
    assert cap==3
    by_b = {p:(i,pp) for i,(p,pp) in enumerate(outs)}
    actual = set()
    for i,(p,pp) in enumerate(rows):
        for j,(z,zp) in enumerate(cols):
            l,m = cross(pp,z),cross(p,zp)
            if l==m: continue
            b = cross(l,m)
            if b in by_b and det(p,z,by_b[b][1])==0:
                actual.add((i,j,by_b[b][0]))
    assert actual==expected
    bank = {k for i,j,k in actual if i==0}
    row_out = [{k for l,j,k in actual if l==i} & bank for i in range(len(rows))]
    col_out = [{k for i,l,k in actual if l==j} & bank for j in range(len(cols))]
    counts = Counter()
    for k in sorted(bank):
        b,bp = outs[k]
        origin = (0,0,1)
        assert det(b,bp,origin)
        def xy(p):
            H = det(b,bp,p)
            return Q(det(p,bp,origin),H), Q(det(b,p,origin),H)
        t = xy(rows[0][0])[1]
        ev = {}
        for i,j,kk in actual:
            if kk!=k: continue
            x,y = xy(rows[i][0])
            xx,z = xy(cols[j][0])
            assert x==xx and xy(rows[i][1])[1]==z and xy(cols[j][1])[1]==y
            w = (t-y)*(t-z)
            vector = [1,x,x*x,w,x*w]
            den = lcm(*(a.denominator for a in vector))
            ev[i,j] = [int(a*den) for a in vector]
        ra = {r:row_out[r[0]]-{k} for r in ev}
        ca = {r:col_out[r[1]]-{k} for r in ev}
        counts["individual_joint_alternatives"] += sum(len(ra[r] & ca[r]) for r in ev)
        for sample in combinations(ev,5):
            mat = [ev[r] for r in sample]
            success = not geo.full_rank_mod(mat) and geo.singular_exact(mat)
            R = set.intersection(*(ra[r] for r in sample))
            C = set.intersection(*(ca[r] for r in sample))
            counts["samples"] += 1
            counts["anchored_passes"] += success
            counts["two_separate_alternatives_each"] += min(len(R),len(C))>=2
            counts["passing_with_two_separate_each"] += success and min(len(R),len(C))>=2
            counts["joint_samples"] += bool(R & C)
            counts["joint_sample_output_incidences"] += len(R & C)
            counts["joint_flags_with_sixth_anchor"] += sum(
                sum(c in ra[r] and c in ca[r] for r in ev if r not in sample) for c in R & C)
    if tag=="spheres":
        assert counts["individual_joint_alternatives"]==counts["joint_samples"]==0
        assert counts["two_separate_alternatives_each"] and counts["anchored_passes"]==0
    else:
        assert counts["anchored_passes"]==counts["samples"] and counts["joint_samples"]>0
    return dict(marks=len(points),cap=cap,records=len(actual),designated_pivots=len(bank),**counts)


def green():
    d,s,q = 8,3,6
    project = geo.projection(d+3,129038)
    def layer(w,S,t,h):
        return project((w,*(int(i in S) for i in range(d)),t,h))
    A = list(map(frozenset,combinations(range(d),s)))
    B = list(map(frozenset,combinations(range(d),q)))
    rows = [(layer(0,a,1,1),layer(0,a,1,0)) for a in A]
    cols = [(layer(1,z,0,0),layer(1,z,0,-1)) for z in A]
    outs = [(layer(1,b,1,0),layer(1,b,1,1)) for b in B]
    true = {(i,j,B.index(a|z)) for i,a in enumerate(A) for j,z in enumerate(A) if a.isdisjoint(z)}
    spheres = green_table(rows,cols,outs,true,"spheres")
    def cusp(t):
        return (t,t**3,1)
    def pair(t):
        return cusp(t),cusp(t+1)
    m = 9
    rows = [pair(100+10*i) for i in range(m)]
    outs = [pair(403+10*j) for j in range(m)]
    cols = [pair(-504-10*k) for k in range(2*m-1)]
    true = {(i,i+j,j) for i,j in product(range(m),repeat=2)}
    return dict(spheres=spheres,cubic=green_table(rows,cols,outs,true,"cubic"))


def erdos(scales):
    s,tau=3,5
    project=geo.projection(2+2*s+3,23097)
    points=set()
    def mark(p):
        image=project(p)
        points.add(image)
        return image
    zeros=(0,)*s
    def lift(X,Y,tag,h,w=1):
        return (w,*X,*Y,*(int(j==tag) for j in range(3)),h)
    def digits(mask,r=None):
        return tuple(2 if j==r else (mask>>j)&1 for j in range(s))
    def outside(x,y,rx=None,ry=None):
        return lift(digits(x,rx),tuple(tau*c*v for c,v in zip(scales,digits(y,ry))),0,0)
    def bank(side,x,r=None):
        steps = (13,17,19) if side==0 else tuple(c*v for c,v in zip(scales,(37,41,43)))
        Z = tuple(a*b for a,b in zip(steps,digits(x,r)))
        return lift(Z if side==0 else zeros, Z if side==1 else zeros,1+side,1)
    def inf(X,Y):
        return lift(X,Y,None,0,0)
    def coordinate(z,infp,one,p,off):
        return Q(det(z,p,off)*det(one,infp,off),det(p,infp,off)*det(z,one,off))
    def horizontal(p):
        return Q(p[0],p[2])
    def shape(i,k,m):
        return (horizontal(m)-horizontal(i))/(horizontal(k)-horizontal(i))

    masks=range(1<<s)
    even=[x for x in masks if x.bit_count()%2==0]
    odd=[x for x in masks if x not in even]
    columns,roots={},{}
    for x,y in product(masks,repeat=2):
        a=outside(x,y)
        p=mark(a)
        if (x.bit_count()+y.bit_count())%2: roots[x,y]=a
        else: columns[x,y]=p
        for r in range(s):
            mark(outside(x,y,rx=r)); mark(outside(x,y,ry=r))
    bases=[set(),set()]
    for side in (0,1):
        for x in masks:
            mark(bank(side,x))
            for r in range(s): mark(bank(side,x,r))
        for a,x in product(roots.values(),even):
            b=bank(side,x)
            A,B=project(a),project(b)
            M,N=mark(geo.combine(a,b)),mark(geo.combine(a,b,1,2))
            assert len({A,B,M,N})==4 and det(A,B,M)==det(A,B,N)==0
            bases[side].add(cross(A,B))
    readings={}
    partners=[]
    total=0
    for r in range(s):
        u=digits(1<<r)
        I,J,K,L=[mark(w) for w in (inf(u,u),inf(u,tuple(-v for v in u)),inf(u,zeros),inf(zeros,u))]
        F=cross(K,L)
        partners.append({I,J,K,L})
        seen=[set(),set()]
        for (x,y),v in columns.items():
            root=project(roots[x^(1<<r),y])
            ld=project(outside(x,y,rx=r))
            e=project(outside(x^(1<<r),y,ry=r))
            w=columns[x^(1<<r),y^(1<<r)]
            assert det(root,K,v)==det(root,K,ld)==det(root,L,e)==det(root,L,w)==0
            sf,sd,ud,sh=shape(I,K,L),shape(root,K,ld),shape(root,K,v),shape(root,e,L)
            j=Q(det(v,I,L)*det(v,e,K),det(v,I,K)*det(v,e,L))
            assert j==sf*(1-ud)/(ud*(sh-1))
            assert j==coordinate(root,K,v,cross(cross(root,K),cross(I,e)),L)
            xi=ud*(1-sd)/(sd*(1-ud))
            true_gain=coordinate(K,L,I,cross(F,cross(ld,e)),root)
            assert xi*j==true_gain and j not in (0,1)
            readings[r,(x,y)]=j
            total+=1
            for side,pivot in enumerate((K,L)):
                for mate in odd:
                    a=project(bank(side,mate)); b=project(bank(side,mate^(1<<r)))
                    last=project(bank(side,mate,r))
                    assert len({a,b,last,pivot})==4 and det(pivot,a,b)==det(pivot,b,last)==0
                    base=cross(root,b)
                    assert base in bases[side] and all(sum(t*v for t,v in zip(base,p)) for p in partners[-1])
                    seen[side].add(base)
        assert seen==bases
    assert all(not (P & R) for P,R in combinations(partners,2))
    cap,four=geo.line_cap(points)
    assert cap==4
    def change(j,k):
        return j/k,(1-j)/(1-k)
    counts=Counter(repetitions_at_different_references=0)
    for F,G,H in permutations(range(s)):
        for v,w in permutations(columns,2):
            a,b,c,d=readings[F,v],readings[G,v],readings[F,w],readings[H,w]
            first,second=change(a,b),change(c,d)
            counts["two_column_three_partner_trials"]+=1
            counts["different_reference_values"]+=b!=d
            if first==second and b!=d:
                assert a==b and c==d and first==(1,1)
                counts["repetitions_at_different_references"]+=1
    separated=all(not ({readings[r,v] for v in columns}&{readings[t,v] for v in columns})
                  for r,t in combinations(range(s),2))
    if len(set(scales))==s: assert separated and counts["repetitions_at_different_references"]==0
    else: assert not separated and counts["repetitions_at_different_references"]>0
    contexts=len(odd)**2*len(bases[0])*len(bases[1])
    return dict(marks=len(points),cap=cap,four_lines=four,scaled_axes=scales,
                verified_horizontal_and_rotated_readings=total,columns=len(columns),partners=s,
                mates_per_bank=len(odd),actual_bases_per_bank=list(map(len,bases)),
                common_contexts_per_trial=contexts,pairwise_disjoint_partner_reading_sets=separated,**counts)


if __name__=="__main__":
    print(json.dumps(dict(green=green(),erdos=[erdos((1,1,1)),erdos((1,4,16))]),indent=2))
