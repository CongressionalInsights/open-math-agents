"""Exact planar examples for pairwise cubic agreement and four synchronized triangle ratios."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / 'corridor-interpolation'))
sys.path.append(str(Path(__file__).resolve().parent.parent / 'real-order-extraction'))
from check_corridor_interpolation import cross, cubic_kernel, cubic_row, dot, integer_vector, primitive


def exact_rank(points):
    return cubic_kernel([cubic_row(p) for p in points], modular=False)[0]


def green_grids():
    # Two affine cuspidal cubics, with disjoint permutation grids on each.
    grids = []
    for bank, j in product(range(2), range(5)):
        a, b = 100+11*j, 400+17*j
        rows = [[(t, t**3+bank*(31*t+59), 1) for t in range(start,start+3)]
                for start in (a,b,-a-b-3)]
        for perm in permutations(range(3)):
            p,q,r = (rows[i][k] for i,k in enumerate(perm))
            assert dot(cross(p,q),r) == 0
        grid = {p for row in rows for p in row}
        assert len(grid) == 9 and exact_rank(grid) == 8
        grids.append(grid)
    assert len(set.union(*grids)) == 90
    neighbors = [set() for _ in grids]
    for i,j in combinations(range(len(grids)),2):
        rank = exact_rank(grids[i] | grids[j])
        assert rank == (9 if i//5 == j//5 else 10)
        if rank == 9:
            neighbors[i].add(j)
            neighbors[j].add(i)
    assert sum(len(row)*(len(row)-1) for row in neighbors) == sum(
        len(neighbors[i] & neighbors[j]) for i,j in permutations(range(10),2))
    # A web spanned by four line products contains six different tested pencils.
    groups = [[2**(3*i+j) for j in range(3)] for i in range(4)]
    pairs, certificates = {}, set()
    for i,j in combinations(range(4),2):
        grid = {(-(a+b),-a*b,1) for a,b in product(groups[i],groups[j])}
        assert len(grid) == 9 and exact_rank(grid) == 8
        values = {p: [product_eval(g,p) for g in groups] for p in grid}
        a,b = sorted(set(range(4))-{i,j})
        witness = next((p,q) for p,q in combinations(sorted(grid),2)
                       if values[p][a]*values[q][b] != values[p][b]*values[q][a])
        assert all(values[p][i] == values[p][j] == 0 for p in grid)
        assert witness not in certificates
        certificates.add(witness)
        pairs[i,j] = grid
    assert len(set.union(*pairs.values())) == 54
    for (first, one), (second,two) in combinations(pairs.items(),2):
        assert exact_rank(one | two) == (9 if set(first) & set(second) else 10)
    tri = [pairs[0,1],pairs[1,2],pairs[0,2]]
    assert all(exact_rank(a|b)==9 for a,b in combinations(tri,2)) and exact_rank(set.union(*tri))==10
    return dict(two_cubics=dict(marks=90, pencils=10, compatible_pairs=20, incompatible_pairs=25,
                                pencils_through_each_of_the_two_cubics=5),
                four_dimensional_system=dict(marks=54,pencils=6,distinct_two_mark_certificates=len(certificates),
                                              three_pairwise_compatible_with_no_common_cubic=True))


def product_eval(slopes,point):
    x,y,z = point
    a,b,c = [y-s*x-s*s*z for s in slopes]
    return a*b*c


stations = (0,1,2,4)
faces = tuple(combinations(range(4),3))
role_pairs = tuple(combinations(range(4),2))


def gain(a,b,c):
    return (c-a)/(b-c)


def weights(i,j,k,scale):
    u = Q(stations[j]-stations[k],stations[j]-stations[i])
    v = (1-u)*scale
    return u/(u+v), v/(u+v)


def lerp(a,b,w):
    u,v = w
    return tuple(u*x+v*y for x,y in zip(a,b))


def template(m):
    rng=Random(1016983)
    role = [[(i,a) for a in range(m)] for i in range(4)]
    coords={p:(Q(rng.randrange(10**9)),Q(rng.randrange(10**9))) for group in role for p in group}
    scales, lines = {}, {}
    candidate=1009
    for i,j in role_pairs:
        for p,r in product(role[i],role[j]):
            while any(candidate%v==0 for v in range(2,1+isqrt(candidate))):
                candidate+=1
            scale=Q(candidate);candidate+=1
            scales[p,r]=scale
            marks = [None]*4
            marks[i],marks[j] = p,r
            for k in set(range(4))-{i,j}:
                name=(k,p,r)
                marks[k]=name
                coords[name]=lerp(coords[p],coords[r],weights(i,j,k,scale))
                actual=gain(coords[p][0],coords[r][0],coords[name][0])
                assert actual/gain(Q(stations[i]),Q(stations[j]),Q(stations[k]))==scale
            lines[p,r]=tuple(marks)
    return role,coords,lines,scales


def rich_lines(points):
    # Only retain lines with at least three marks; integer homogeneous coordinates.
    found={}
    for i,p in enumerate(points):
        through=defaultdict(list)
        for j in range(i+1,len(points)):
            through[primitive(cross(p,points[j]))].append(j)
        for line,js in through.items():
            if len(js)>=2 and line not in found:
                found[line]=(i,*js)
    return found.values()


def face_values(clique,scales):
    out={}
    for i,j,k in faces:
        p,q,r = [clique[t] for t in (i,j,k)]
        out[i,j,k]=scales[p,q]*scales[q,r]/scales[p,r]
    assert out[0,1,2]*out[0,2,3] == out[0,1,3]*out[1,2,3]
    return out


def cross_ratio(xs):
    a,b,c,d=xs
    return gain(a,b,c)/gain(a,b,d)


def template_checks(m=4):
    role,coords,lines,scales=template(m)
    keys=list(coords)
    pts=[integer_vector((*coords[k],1)) for k in keys]
    rich={frozenset(keys[j] for j in row) for row in rich_lines(pts)}
    assert rich=={frozenset(v) for v in lines.values()}
    cross_ratios={cross_ratio([coords[p][0] for p in line]) for line in lines.values()}
    assert cross_ratios=={cross_ratio(list(map(Q,stations)))}
    fibers=defaultdict(set)
    cliques={xs:face_values(xs,scales) for xs in product(*role)}
    for xs,values in cliques.items():
        for face,v in values.items():
            for omitted in face:
                i,j=sorted(set(face)-{omitted})
                fibers[face,omitted,xs[i],xs[j]].add(v)
    assert all(len(s)==m for s in fibers.values())
    # Every menu is nonempty, and each right endpoint is assigned an observed ratio.
    picked={}
    for (face,mid,p,r),values in sorted(fibers.items()):
        picked.setdefault((face,mid,r),min(values))
    passing=0
    for xs,values in cliques.items():
        missed=[]
        for face,v in values.items():
            for mid in face:
                right=max(set(face)-{mid})
                missed.append(v!=picked[face,mid,xs[right]])
        passing+=all(missed)
    assert 0<passing<len(cliques)
    return dict(marks=len(coords),all_complete_lines=len(rich),maximum_collinear=4,
                common_labeled_cross_ratio=str(next(iter(cross_ratios))),synchronized_quartets=len(cliques),
                base_fibers_checked=len(fibers),different_ratios_in_every_base_fiber=m,
                quartets_escaping_all_twelve_chosen_nonempty_menus=passing)


def variable_cross_ratios():
    # The same four principal endpoints, but six genuinely different line laws.
    principal=[(Q(t),Q(t*t)) for t in (1,11,37,83)]
    physical={}
    constants={}
    edge_scale={}
    marks=list(principal)
    complete=set()
    ratios=set()
    for h,(i,j) in enumerate(role_pairs):
        template_x=list(map(Q,(0,1,2,5+h)))
        scale=Q((17,23,31,43,59,73)[h]);edge_scale[i,j]=scale
        line=list(principal)
        for k in set(range(4))-{i,j}:
            u=(template_x[j]-template_x[k])/(template_x[j]-template_x[i])
            v=(1-u)*scale
            line[k]=lerp(principal[i],principal[j],(u/(u+v),v/(u+v)))
            marks.append(line[k])
            physical[i,j,k]=gain(line[i][0],line[j][0],line[k][0])
            constants[i,j,k]=gain(template_x[i],template_x[j],template_x[k])
            assert physical[i,j,k]/constants[i,j,k]==scale
        ratios.add(cross_ratio([v[0] for v in line]))
        complete.add(frozenset(line))
    rich={frozenset(marks[i] for i in row) for row in rich_lines([integer_vector((*p,1)) for p in marks])}
    assert rich==complete and len(ratios)==6
    normalized=face_values((0,1,2,3),edge_scale)
    observed={}
    total=0
    for face in faces:
        i,j,k=face
        missing,=set(range(4))-set(face)
        observed[face]=physical[i,j,k]*physical[j,k,i]/physical[i,k,j]
        for w1,w2,w3 in product((k,missing),(i,missing),(j,missing)):
            word=physical[i,j,w1]*physical[j,k,w2]/physical[i,k,w3]
            factor=constants[i,j,w1]*constants[j,k,w2]/constants[i,k,w3]
            assert word==factor*normalized[face]
            total+=1
    defect=observed[0,1,2]*observed[0,2,3]/(observed[0,1,3]*observed[1,2,3])
    assert defect!=1
    return dict(marks=len(marks),complete_lines=len(rich),different_labeled_cross_ratios=len(ratios),
                witness_switches_checked=total,raw_alternating_product=str(defect),normalized_alternating_product=1)


def sphere_checks():
    role,coords,lines,scales=template(2)
    digits=[tuple(Q(i==j) for j in range(4)) for i in range(4)]
    digit_quartets=list(permutations(digits))
    points={}
    for i,part in enumerate(role):
        for p,d in product(part,digits):
            points[p,d]=(*coords[p],*d)
    for (p,r),line in lines.items():
        i,j=p[0],r[0]
        for dp,dr in permutations(digits,2):
            for k in set(range(4))-{i,j}:
                d=lerp(dp,dr,weights(i,j,k,scales[p,r]))
                key=line[k]
                points[key,d]=(*coords[key],*d)
    norms=defaultdict(set)
    projection={}
    xx=(971693,3276731,-534749,932159,109739,587497)
    yy=(32143,-423869,618799,410623,-281921,1193969)
    for key,v in points.items():
        norms[key[0]].add(dot(v[2:],v[2:]))
        projection[key]=(dot(v,xx),dot(v,yy))
    assert all(len(s)==1 for s in norms.values()) and len(set(projection.values()))==len(points)
    keys=list(points)
    rich=rich_lines([integer_vector((*projection[k],1)) for k in keys])
    complete=set()
    pair_owner={}
    for row in rich:
        xs=[keys[j] for j in row]
        a,b=(points[xs[j]] for j in (0,1))
        axis=next(i for i in range(len(a)) if a[i]!=b[i])
        for k in xs[2:]:
            z=points[k]
            frac=(z[axis]-a[axis])/(b[axis]-a[axis])
            assert lerp(a,b,(1-frac,frac))==z
        assert len(xs)<=4
        if len(xs)==4:
            xs.sort(key=lambda k:k[0][0])
            xvals=[projection[k][0] for k in xs]
            assert cross_ratio(xvals)==cross_ratio(list(map(Q,stations)))
            principal=[k for k in xs if len(k[0])==2]
            assert len(principal)==2
            p,r=principal
            expected=scales[p[0],r[0]]
            for k in set(range(4))-{p[0][0],r[0][0]}:
                assert gain(xvals[p[0][0]],xvals[r[0][0]],xvals[k])==expected*gain(
                    Q(stations[p[0][0]]),Q(stations[r[0][0]]),Q(stations[k]))
            pair_owner[p,r]=tuple(xs)
            complete.add(tuple(xs))
    # Every one of the ten tests with a private template endpoint stays on one
    # template line. Recompute its face ratios from the observed planar edges.
    edge_gain={}
    next_role=defaultdict(set)
    for carrier in complete:
        for i,j in role_pairs:
            p,r=carrier[i],carrier[j]
            next_role[p,j].add(r)
            next_role[r,i].add(p)
            for k in set(range(4))-{i,j}:
                edge_gain[p,r,k]=gain(projection[p][0],projection[r][0],projection[carrier[k]][0])
    def directed(p,r,k):
        return edge_gain[p,r,k] if p[0][0]<r[0][0] else 1/edge_gain[r,p,k]
    private_tests=observations=0
    for carrier in complete:
        for i,j in role_pairs:
            p,r=carrier[i],carrier[j]
            if len(p[0])==len(r[0])==2:
                continue
            for k in set(range(4))-{i,j}:
                private_tests+=1
                for q in next_role[p,k] & next_role[r,k]:
                    assert directed(p,q,j)*directed(q,r,i)/directed(p,r,k)==1
                    observations+=1
    assert private_tests==10*len(complete) and observations>=private_tests
    quartets=0
    for ds,labels in product(digit_quartets,product(*role)):
        xs=tuple(zip(labels,ds))
        carriers={pair_owner[xs[i],xs[j]] for i,j in role_pairs}
        assert len(carriers)==6
        face_values(labels,scales)
        quartets+=1
    return dict(marks=len(points),full_four_point_lines=len(complete),all_complete_lines_same_labeled_cross_ratio=True,
                shell_fibers=len(norms),maximum_collinear=4,gram_class=len(digit_quartets),
                synchronized_quartets_on_six_distinct_carriers=quartets,
                private_base_tests_with_only_unit_ratios=private_tests,private_test_observations=observations,
                projection_preserves_every_noncollinear_triple=True)


if __name__=='__main__':
    print(json.dumps(dict(pencils=green_grids(),template=template_checks(),variable_laws=variable_cross_ratios(),shell=sphere_checks()),indent=2,sort_keys=True))
