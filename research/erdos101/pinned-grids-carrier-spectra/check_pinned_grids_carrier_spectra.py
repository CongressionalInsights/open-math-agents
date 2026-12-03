"""Exact computations for grids with fixed primary pairs and chord intersections on a carrier."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / 'corridor-interpolation'))
sys.path.append(str(Path(__file__).resolve().parent.parent / 'pencil-agreement-faces'))
sys.path.append(str(Path(__file__).resolve().parent.parent / 'ordered-grids-gains'))
from check_corridor_interpolation import cross, cubic_kernel, cubic_row, dot, integer_vector, primitive
from check_pencil_agreement_faces import rich_lines
from check_ordered_grids_gains import cusp_table


A, B, BASE = (1,0,0), (0,1,0), (0,0,1)
AP, BP, BASEP = (0,1,1), (1,0,1), (1,2,0)
fixed_marks = {A,B,BASE,AP,BP}


def meet(p,q,r,s):
    return primitive(cross(cross(p,q),cross(r,s)))


def grid(z,zp):
    u=meet(B,zp,BP,z)
    v=meet(A,zp,AP,z)
    points=fixed_marks | {z,zp,u,v}
    assert len(points)==9
    rows=((AP,B,BASE),(A,v,zp),(u,BP,z))
    cols=((A,BP,BASE),(u,B,zp),(AP,v,z))
    assert all(dot(cross(p,q),r)==0 for p,q,r in (*rows,*cols))
    assert all(len(set(row) & set(col))==1 for row,col in product(rows,cols))
    assert cubic_kernel([cubic_row(p) for p in points],modular=False)[0]==8
    x,y,w=z
    s,t,h=zp
    a,b,c,d=Q(h,t),Q(w-x,y),Q(h,s),Q(w-y,x)
    f=(-a,-a*b,a+b)
    g=(-c*d,-c,c+d)
    return points,f,g,u,v


def compatible(one,two):
    f=tuple(x-y for x,y in zip(one[1],two[1]))
    g=tuple(x-y for x,y in zip(one[2],two[2]))
    same=not any(cross(f,g))
    rank=cubic_kernel([cubic_row(p) for p in one[0] | two[0]],modular=False)[0]
    assert rank==(9 if same else 10)
    return same


def grid_checks():
    rng=Random(1016904)
    samples=[]
    all_marks=set(fixed_marks)|{BASEP}
    for i in range(10):
        z=primitive((rng.randint(100,9999),rng.randint(-9000,-100),1))
        zp=primitive((rng.randint(-9500,-140),rng.randint(30,9127),1))
        record=grid(z,zp);u,v=record[3:]
        up=primitive(tuple(1009*x+(2*i+1)*y for x,y in zip(z,B)))
        vp=primitive(tuple(1231*x+(2*i+3)*y for x,y in zip(z,A)))
        assert dot(cross(up,B),z)==dot(cross(A,vp),z)==0
        movable=(z,zp,u,v,up,vp)
        assert all(dot(cross(p,q),r)!=0 for p,q,r in combinations(movable,3))
        all_marks.update(movable);samples.append(record)
    assert len(all_marks)==66
    assert all(a[0]&b[0]==fixed_marks and not compatible(a,b) for a,b in combinations(samples,2))
    pts=list(all_marks)
    rich=list(rich_lines(pts))
    assert max(map(len,rich))==3
    # In type II a complementary pair of h-values gives a complete bipartite
    # agreement graph. The alternative A-role marks are collinear within a part.
    exceptional=[]
    for h in (Q(4),Q(3,2)):
        group=[]
        for a in map(Q,(7,11,17,29,43)):
            c=1-h/(1-a)
            b=2/(1-a);d=3/(1-c)
            z=integer_vector((1-b,1-d,1-b*d))
            zp=integer_vector((1/c,1/a,1))
            item=grid(z,zp)
            assert 2*item[3][1]==-h*item[3][0]
            group.append(item)
        assert len({item[3] for item in group})==5
        exceptional.append(group)
    for part in exceptional:
        assert all(not compatible(i,j) for i,j in combinations(part,2))
    assert all(compatible(i,j) for i,j in product(*exceptional))
    first_exception=[]
    for ratio in (Q(2),Q(3)):
        part=[]
        for a in map(Q,(7,11,17,29,43)):
            c=ratio*a
            b=1+2/a;d=1+12/c
            z=integer_vector((1-b,1-d,1-b*d));zp=integer_vector((1/c,1/a,1))
            assert zp[1]==ratio*zp[0]
            part.append(grid(z,zp))
        assert all(not compatible(i,j) for i,j in combinations(part,2))
        first_exception.append(part)
    assert all(compatible(i,j) for i,j in product(*first_exception))
    def cusp(t):return (t,t**3,1)
    shared={cusp(v) for v in (100,101,213,214,-314)}
    cubics=[]
    for t in range(1001,1136,17):
        properties=[(cusp(100),cusp(101),cusp(-214-t)),(cusp(213),cusp(214),cusp(-101-t)),
                    (cusp(t),cusp(t+1),cusp(-314))]
        pts={p for row in properties for p in row}
        for perm in permutations(range(3)):
            p,q,r=(properties[i][j] for i,j in enumerate(perm))
            assert dot(cross(p,q),r)==0
        assert len(pts)==9 and all(y==x**3 for x,y,_ in pts)
        assert cubic_kernel([cubic_row(p) for p in pts],modular=False)[0]==8
        cubics.append(pts)
    assert all(one&two==shared for one,two in combinations(cubics,2))
    assert cubic_kernel([cubic_row(p) for p in set.union(*cubics)],modular=False)[0]==9
    return dict(cuspidal_link=dict(grids=len(cubics),common_cubic=True,marks=len(set.union(*cubics))),
                first_exceptional_link=dict(grids=10,compatible_pairs=25,collinear_primary_mates_in_each_part=5),
                generic_link=dict(marks=len(all_marks),true_triple_lines=len(rich),cap=3,grids=len(samples),
                                   shared_base_marks=5,incompatible_pairs=comb(10,2)),
                exceptional_link=dict(grids=10,compatible_pairs=25,skew_pairs=20,
                                      collinear_alternative_marks_in_each_part=5))


def radius_fixture():
    # Lexicographic indices in the primitive Euclidean ball, with first nonzero coordinate positive.
    indices=(1,2,6,7,8,9,10,11,13,15,17,18,22,26,27,28,29,30,32,33,35,37,38,39,40,41,42,43,45,46,47,48)
    radius=[v for v in product(range(-3,4),repeat=3) if dot(v,v)<=9 and gcd(*v)==1 and next(x for x in v if x)>0]
    points=[radius[i] for i in indices]
    chart=[(y,z,x+5*y+25*z) for x,y,z in points]
    assert len(radius)==49 and all(p[2]!=0 for p in chart)
    def secants(marks):
        lines=defaultdict(set)
        for (i,a),(j,b) in combinations(enumerate(marks),2):
            lines[primitive(cross(a,b))].update((i,j))
        return {tuple(sorted(row)) for row in lines.values()}
    before,after=secants(points),secants(chart)
    assert before==after
    hist=Counter(map(len,before));assert hist=={2:163,3:45,4:33}
    lines=sorted(e for e in before if len(e)==4)
    edges={pair for e in lines for pair in combinations(e,2)}
    degrees=Counter(i for e in lines for i in e)
    incidence=lambda i,j: tuple(sorted((i,j))) in edges
    counts=[]
    for e in lines:
        counts.append(min(sum(q not in e and incidence(i,q) and incidence(j,q) for q in range(32))
                          for i,j in combinations(e,2)))
    best=[]
    for e,f in combinations(lines,2):
        if not set(e)&set(f):
            best.append(max(sum(incidence(p,q) for i,p in enumerate(e) for j,q in enumerate(order) if j!=i)
                            for order in permutations(f)))
    assert max(best)==8 and sum(n<2 for n in counts)==18
    return dict(marks=32,pair_lines_checked=496,line_sizes=dict(sorted(hist.items())),pairs_on_four_lines=len(edges),
                degree_histogram=dict(sorted(Counter(degrees.values()).items())),
                min_outside_common_neighbors_per_carrier=dict(sorted(Counter(counts).items())),
                carriers_failing_two_outside_roles_before_any_coloring=18,disjoint_carrier_pairs=len(best),
                maximum_of_twelve_cross_connections_under_any_pairing=max(best))


stations=(0,1,2,4)

def coefficient(p,q,r):
    # The ratio v/u for an actual dependence u*p+v*q+w*r=0,
    # also valid when an endpoint is at infinity.
    pr=cross(p,r);qr=cross(q,r)
    j=next(i for i,x in enumerate(qr) if x)
    return -Q(pr[j],qr[j])


def planted_partners(m=14):
    rng=Random(697231)
    base=[(1,h,0) for h in stations]
    coords=list(base);carriers=[tuple(base)];bundles=[]
    counter=1009
    def new_prime():
        nonlocal counter
        while any(counter%j==0 for j in range(2,1+int(counter**0.5))):counter+=1
        value=counter;counter+=1
        return value
    for t in range(m):
        org=[rng.randrange(100000,10**8) for _ in range(2)]
        v=[rng.randrange(-90000,90000) for _ in range(2)]
        raw=[(org[0]+h*v[0],org[1]+h*v[1],1) for h in stations]
        partners=tuple(raw);coords.extend(partners);carriers.append(partners)
        fans={}
        for i,k in permutations(range(4),2):
            p,q=base[i],raw[k];g=new_prime()
            line=[None]*4;line[i],line[k]=p,q
            for j in set(range(4))-{i,k}:
                # Affine chart with base line at infinity. This is the image of
                # the template station j under the two-endpoint projectivity.
                weight=Q(stations[k]-stations[j],(stations[j]-stations[i])*g)
                s=integer_vector((q[0]+weight*p[0],q[1]+weight*p[1],1))
                line[j]=s;coords.append(s)
            fans[i,k]=line;carriers.append(tuple(line))
        bundles.append((raw,fans))
    assert len(set(coords))==28*m+4
    rich={frozenset(coords[j] for j in ids) for ids in rich_lines(coords)}
    assert rich=={frozenset(e) for e in carriers}
    assert {coefficient(e[0],e[1],e[2])/coefficient(e[0],e[1],e[3]) for e in carriers}=={Q(3,2)}
    hits=defaultdict(list);ratios=defaultdict(list)
    for local,(qs,fans) in enumerate(bundles):
        for i,j in combinations(range(4),2):
            for k in set(range(4))-{i,j}:
                p,r,q=base[i],base[j],qs[k]
                a=fans[i,k][j];b=fans[j,k][i]
                target=meet(p,r,a,b)
                beta=coefficient(p,r,base[k])
                actual=coefficient(p,q,a)*coefficient(q,r,b)/beta
                assert actual==-coefficient(p,r,target)/beta
                hits[i,j,k].append(target);ratios[i,j,k].append(actual)
    assert len(hits)==12 and all(len(set(v))==m for v in hits.values())
    assert all(len(set(v))==m for v in ratios.values())
    # The twelve one-entry menus deliberately hit twelve different true partners.
    bad=[set() for _ in range(m)]
    for z,(test,values) in enumerate(sorted(hits.items())):
        menu={values[z%m]}
        for i,pt in enumerate(values):
            if pt in menu:bad[i].add(test)
    assert sum(not row for row in bad)==m-12
    return dict(marks=len(coords),all_complete_lines=len(rich),outside_partner_lines=m,
                common_labeled_cross_ratio='3/2',tested_intercepts=12*m,distinct_intercepts_per_test=m,
                partners_escaping_twelve_deliberately_distinct_singletons=m-12)


def pair_menus():
    # Exact three-index trial test with independent lists for individual pairs.
    roles,records=cusp_table(3)
    pq,qr,pr={},{},{}
    for p,q,r in records:
        P,Q0,R=roles[0][p],roles[1][q],roles[2][r]
        pq[p,q]=coefficient(P,Q0,R)
        qr[q,r]=coefficient(Q0,R,P)
        pr[p,r]=coefficient(P,R,Q0)
    values={(p,q,r):v*qr[q,r]/pr[p,r] for (p,q),v in pq.items() for r in range(len(roles[2]))
            if (q,r) in qr and (p,r) in pr}
    menus=defaultdict(list)
    for (p,q,r),v in values.items():
        if v!=1:menus[p,r].append(v)
    chosen={e:{Q(1),*(sorted(menus[e])[:1])} for e in pr}
    # Also exercise a trial where all three triangle lists cover deliberate,
    # generically non-factoring entries. These additions are per base pair.
    trials=[]
    for c in range(len(roles[2])):
        sub=[(p,q,r) for p,q,r in records if (p,q,c) in values]
        aq={(p,q) for p,q,r in sub};ar={(p,r) for p,q,r in sub}
        for p,q,r in sub:
            if r==c:continue
            for a in range(len(roles[0])):
                if a!=p and (a,q) in aq and (a,r) in ar:
                    trials.append((a,c,p,q,r))
    a,c,p,q,r=trials[0]
    for i,j,h in ((p,q,c),(a,q,r),(a,q,c)):chosen[i,h].add(values[i,j,h])
    bad=0
    for a,c,p,q,r in trials:
        one,two,three=[values[e] for e in ((p,q,c),(a,q,r),(a,q,c))]
        tp,tq,tr=1/pr[p,c],1/qr[q,c],pr[a,r]/pr[a,c]
        assert all(tp*x/one+tq*y+(two/three)*tr*z==0 for x,y,z in zip(roles[0][p],roles[1][q],roles[2][r]))
        bad+=one not in chosen[p,c] or two not in chosen[a,r] or three not in chosen[a,c]
    outside=sum(v not in chosen[p,r] for (p,q,r),v in values.items())
    assert 0<bad<len(trials) and bad<=3*max(map(len,roles))*outside
    return dict(trials=len(trials),covered_trials=len(trials)-bad,escaping_trials=bad,
                triangles_outside_their_pair_list=outside,max_pair_list=max(map(len,chosen.values())))


def sphere_directions(r=2):
    # Each true line is a sign vector. Its r signs at a given station are invisible there.
    dims=4*r;directions=list(product((-1,1),repeat=dims))
    roles=[set() for _ in range(4)];edges=[]
    for direction in directions:
        e=tuple((s,*(v*(s-j//r) for j,v in enumerate(direction))) for s in range(4))
        edges.append(e)
        for s in range(4):roles[s].add(e[s])
    rng=Random(42101)
    proj=[[rng.randrange(-10**8,10**8) for _ in range(1+dims)] for _ in range(2)]
    pts=sorted(set.union(*roles));image=[(dot(v,proj[0]),dot(v,proj[1]),1) for v in pts]
    assert len(pts)==len(set(image))==4*2**(3*r)
    found=rich_lines(image)
    complete=set()
    for ids in found:
        a,b=(pts[j] for j in ids[:2]);axis=next(i for i in range(1+dims) if a[i]!=b[i])
        for j in ids[2:]:
            c=pts[j];assert all((c[i]-a[i])*(b[axis]-a[axis])==(b[i]-a[i])*(c[axis]-a[axis]) for i in range(1+dims))
        assert len(ids)<=4
        if len(ids)==4:complete.add(tuple(sorted(pts[j] for j in ids)))
    assert complete==set(edges)
    adj=defaultdict(set)
    for e in complete:
        for i,j in permutations(range(4),2):adj[e[i],j].add(e[j])
    assert {len(v) for v in adj.values()}=={2**r}
    tests=0
    for e in complete:
        for i,j in combinations(range(4),2):
            for k in set(range(4))-{i,j}:
                assert adj[e[i],k]&adj[e[j],k]=={e[k]};tests+=1
    return dict(marks=len(pts),four_lines=len(complete),degree_at_every_mark=2**r,
                per_carrier_tests_checked=tests,nonrecord_shadow_triangles=0)


if __name__=='__main__':
    print(json.dumps(dict(grids=grid_checks(),radius_three=radius_fixture(),
                          genuine_partners=planted_partners(),pair_menus=pair_menus(),slope_example=sphere_directions()),indent=2,sort_keys=True))
