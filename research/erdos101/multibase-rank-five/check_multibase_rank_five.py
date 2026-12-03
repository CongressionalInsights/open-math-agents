"""Exact tests for simultaneous reversing maps and propagated rank-five secant rows."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
sys.path.append(str(here.parent/"second-base-row-cubics"))
from check_second_base_rows import (
    complete_carriers, cross, digit_record, dot, dyad, echelon, incident, integer_point, line_cap, pairing_poles,
    primitive, symmetric_det,
)


def all_rich_lines(marks):
    lines = defaultdict(set)
    for p,q in combinations(marks,2):
        lines[cross(p,q)].update((p,q))
    return {key:pts for key,pts in lines.items() if len(pts)>=3}


def compatible_bases(points, carriers):
    overlaps = defaultdict(set)
    best_single = 0
    for center in points:
        drop = next(i for i,v in enumerate(center) if v)
        keep = [i for i in range(3) if i!=drop]
        by_map = defaultdict(list)
        for idx,group in enumerate(carriers):
            if incident(cross(group[0],group[1]),center):
                continue
            directions = [cross(center,p) for p in group]
            coords = [(g[keep[0]],g[keep[1]]) for g in directions]
            def binary_dyad(i,j):
                x,y=coords[i]
                u,v=coords[j]
                return (x*u,x*v+y*u,y*v)
            reversals=0
            for i in (1,2,3):
                rest=[j for j in (1,2,3) if j!=i]
                a,b,c=cross(binary_dyad(0,i),binary_dyad(*rest))
                if a*c-b*b<0:
                    by_map[a,b,c].append(idx)
                    reversals+=1
            assert reversals==2
        for fits in by_map.values():
            best_single=max(best_single,len(fits))
            for line_pair in combinations(fits,2):
                overlaps[line_pair].add(center)
    maximum=max(map(len,overlaps.values()),default=0)
    assert maximum<=8
    return dict(carriers=len(carriers),marked_points=len(points),best_carriers_at_one_map=best_single,
                pairs_with_a_shared_base=len(overlaps),max_shared_bases_on_two_carriers=maximum)


def previous_controls():
    perm={i:13-i for i in range(1,13)}
    perm[1],perm[2]=perm[2],perm[1]
    a,h,v=(0,0,1),(1,0,0),(0,1,0)
    starts,ends,corners={},{},{}
    for t,j in perm.items():
        x,y=37*t**3+149*t+131,71*t**5+103*t**2+59
        starts[t]=(x,t*x,1)
        ends[j]=(F(y,j),y,1)
        corners[t]=(x,y,1)
    core=[a,h,v,*starts.values(),*ends.values(),*corners.values()]
    groups=[{a,starts[t],ends[t]} for t in perm]
    groups.extend({h,corners[t],ends[j]} for t,j in perm.items())
    groups.extend({v,corners[t],starts[t]} for t in perm)
    groups.extend([{a,h},{a,v}])
    points={integer_point(p) for p in complete_carriers(core,groups)}
    pencil=compatible_bases(points,[sorted(map(integer_point,g)) for g in groups])
    digits=list(product(range(3),repeat=4))
    records=[digit_record(r,u,3) for r,u in product(digits,repeat=2)
             if dot(r,r)==5 and dot(u,u)==5 and dot(r,u)==2]
    digit_points={integer_point(p) for record in records for p in record}
    all_four=[sorted(g) for g in all_rich_lines(digit_points).values() if len(g)==4]
    assert len(points)==79 and len(digit_points)==96 and len(records)==48
    return dict(pencil_79=pencil,digit_96=compatible_bases(digit_points,all_four),
                named_digit_carriers=len(records))


def disjoint_pairings(coords):
    """Return the two orientation-reversing pairings via their poles and residues."""
    return [(a,u) for a,u in pairing_poles(coords) if u>0]


def eight_bases():
    # Conjugating -x and 1/x by rational maps keeps all four fixed points rational.
    seed = (F(-2),F(-1,2),F(1,2),F(2))
    left = [(3*x+1)/(x+4) for x in seed]
    right = [(7*x+3)/(2*x+9) for x in seed]
    groups = [{integer_point((x,y,1)) for x in xs} for y,xs in enumerate((left,right))]
    centers = set()
    for (a,u),(b,v) in product(disjoint_pairings(left),disjoint_pairings(right)):
        ratio = v/u
        pos = F(isqrt(ratio.numerator),isqrt(ratio.denominator))
        assert pos*pos == ratio
        for m in (pos,-pos):
            c = b-m*a
            center = integer_point((c,1,1-m))
            for x in left:
                mate = a+u/(x-a)
                assert mate in left and mate != x
                mapped = m*x+c
                dest = m*mate+c
                assert b+v/(mapped-b) == dest
                assert incident(cross(center,integer_point((x,0,1))),integer_point((mapped,1,1)))
            for y in right:
                assert y != b and b+v/(y-b) in right
            centers.add(center)
    marks = centers | groups[0] | groups[1]
    assert len(centers)==8 and line_cap(marks)==4
    return dict(marks=len(marks),cap=4,complete_carriers=2,marked_common_bases=len(centers))


def concurrent_family():
    # Three affine reflections and the reciprocal map in the view y-x.
    bases = {(0,1,0),(1,0,0),(1,1,0),(1,2,0)}
    marks = set(bases)
    lines = set()
    for m in range(3,15):
        r = F(37*m**3+23*m+1)
        coords = {r,-r,1/r,-1/r}
        pts = {integer_point((w/(m-1),m*w/(m-1),1)) for w in coords}
        for w in coords:
            assert -w in coords and 1/w in coords and -w!=1/w
        line = (m,-1,0)
        assert len(pts)==4 and all(incident(line,p) for p in pts)
        assert all(not incident(line,b) for b in bases)
        lines.add(line)
        marks.update(pts)
    rich=all_rich_lines(marks)
    assert len(marks)==52 and max(map(len,rich.values()))==4
    assert all(len(rich[line])==4 for line in lines)
    return dict(marks=len(marks),cap=4,shared_carriers=len(lines),marked_bases=4,
                different_physical_pairings=2)


def many_ellipses():
    # On the carrier y=0 the red action is -x and the blue action is 1/x.
    marks = {integer_point((x,0,1)) for x in (F(-2),F(-1,2),F(1,2),F(2))}
    fixed_red = ((0,0,1),(1,0,0))
    fixed_blue = ((1,0,1),(-1,0,1))
    red = [(t,t*t+1,1) for t in range(5,10)]
    blue = [(t,t*t+1,1) for t in range(10,15)]
    marks.update(red+blue)
    conics = set()
    for a,b in product(red,blue):
        line=(0,1,0)
        directions=[line,*(cross(a,z) for z in fixed_red),*(cross(b,z) for z in fixed_blue)]
        assert all(not incident(cross(a,b),z) for z in (*fixed_red,*fixed_blue))
        rank,ker=echelon([dyad(l,l) for l in directions])
        assert rank==5
        conic=integer_point(ker[0])
        assert symmetric_det(conic)!=0
        conics.add(conic)
    assert len(conics)==25 and line_cap(marks)==4
    return dict(marks=len(marks),cap=4,shared_carriers=1,red_bases=len(red),
                blue_bases=len(blue),distinct_nonsingular_dual_conics=len(conics))


def polar_at(p):
    x,y,z=p
    return (3*x,0,0,0,-z,-y)


def mate(s,u):
    m=polar_at(s)
    a,b=dot(m,dyad(s,u)),dot(m,dyad(u,u))
    return primitive(tuple(a*v-b*w for v,w in zip(u,s)))


def projection_tangents():
    # In the original affine chart the mate curve has the quartic equation below.
    lines_checked=0
    points_checked=0
    for k in (2,3,4):
        h=k*k
        s=(1,3*h,0)
        def quartic(x,y,z):
            return x**3*y-3*h*x**4+3*h*h*x*x*z*z-h**3*z**4
        assert quartic(*s)==0
        for t in (-k,k):
            p=(t,t**3,1)
            cubic_tangent=primitive((3*t*t,-1,-2*t**3))
            quartic_tangent=primitive((3*t*t*p[1]-12*h*t**3+6*h*h*t,
                                       t**3,6*h*h*t*t-4*h**3))
            assert quartic(*p)==0 and cubic_tangent==quartic_tangent
            assert incident(cubic_tangent,s)
            lines_checked+=1
        for t in (1,5,7,11):
            u=(t,t**3,1)
            x=mate(s,u)
            assert quartic(*x)==0 and incident(cross(s,u),x)
            points_checked+=1
    return dict(distinct_quartics=3,smooth_common_tangents=lines_checked,physical_mates=points_checked)


def max_low_rank_subrow(rows,prime):
    """A rational rank-at-most-four subset also has rank at most four after reduction."""
    assert echelon(rows,prime)[0]==5
    seen=set()
    maximum=0
    for four in combinations(rows,4):
        rank,kernel=echelon(four,prime)
        if rank<4:
            continue
        key=tuple(tuple(v) for v in kernel)
        if key in seen:
            continue
        seen.add(key)
        size=sum(all(dot(row,v)%prime==0 for v in kernel) for row in rows)
        maximum=max(maximum,size)
    return maximum


def rich_cusp_rows(m=12):
    indices=tuple(t for t in range(-m,m+1) if t)
    U={t:integer_point((t,t**3,1)) for t in indices}
    # A small rational perturbation of the center [1:303:0].
    s=(1000033,303*1000033,1)
    outputs={t:mate(s,u) for t,u in U.items()}
    marks={s,*U.values(),*outputs.values()}
    assert len(marks)==4*m+1
    original=[tuple(U[t] for t in triple) for triple in combinations(indices,3) if sum(triple)==0]
    stars=[(s,U[t],outputs[t]) for t in indices]
    designated={cross(a,b):{a,b,c} for a,b,c in original+stars}
    rich=all_rich_lines(marks)
    assert rich==designated and all(len(pts)==3 for pts in rich.values())
    rows=defaultdict(list)
    for a,b,c in original+stars:
        assert dot(polar_at(a),dyad(b,c)) == dot(polar_at(b),dyad(a,c)) == dot(polar_at(c),dyad(a,b)) == 0
        for center,pair in [(a,(b,c)),(b,(a,c)),(c,(a,b))]:
            rows[center].append(pair)
    degrees=[]
    for u in U.values():
        pairs=rows[u]
        retained=[dyad(*pair) for pair in pairs if s not in pair]
        assert len(retained)>=4 and len(retained)==len(pairs)-1
        assert echelon(retained)[0]==4 and echelon([dyad(*pair) for pair in pairs])[0]==5
        assert symmetric_det(polar_at(u))!=0
        degrees.append(len(retained))
    assert all(len(rows[q])==1 for q in outputs.values())
    full=[dyad(*pair) for pair in rows[s]]
    assert echelon(full)[0]==5 and symmetric_det(polar_at(s))!=0
    low=max_low_rank_subrow(full,1000003)
    assert low<=7
    if m==12:
        assert low==4
    return dict(marks=len(marks),cap=3,cubic_marks=len(U),cubic_triples=len(original),
                total_triples=len(rich),full_rank_five_pivots=len(U)+1,
                retained_rank_four_pivots=len(U),core_row_sizes=[min(degrees),max(degrees)],
                robust_row_size=len(full),upper_bound_on_rank_four_subrow=low,rank_bound_prime=1000003,
                distinct_projective_witnesses=len({integer_point(polar_at(v)) for v in [s,*U.values()]}))


if __name__=="__main__":
    print(json.dumps(dict(two_carriers=eight_bases(),fixed_baseline=concurrent_family(),
                          changing_pairings=many_ellipses(),rank_five=rich_cusp_rows(),
                          prior_controls=previous_controls(),projection=projection_tangents()),indent=2))
