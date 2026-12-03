"""Exact controls for complete-carrier interpolation and cubic spoke validation."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb, lcm, prod
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "real-order-extraction"))
from check_real_order_extraction import all_lines, cross, dot, guides, packets, primitive, tensor

PRIME = 1000000007
POWERS = [(i, j, 3-i-j) for i in range(4) for j in range(4-i)]


def cubic_row(p):
    x, y, z = p
    return tuple(x**i * y**j * z**k for i, j, k in POWERS)


def integer_vector(values):
    coordinates = [Q(v) for v in values]
    scale = lcm(*(v.denominator for v in coordinates))
    return primitive(tuple(int(v*scale) for v in coordinates))


def cubic_kernel(rows, modular=True):
    """Get the rank and, in rank nine, a normalized cubic through the input."""
    basis = {}
    for row in rows:
        v = [c % PRIME for c in row] if modular else [Q(c) for c in row]
        for k, old in sorted(basis.items()):
            if v[k]:
                f = v[k]
                v = [(x-f*y) % PRIME for x, y in zip(v, old)] if modular else [
                    x-f*y for x, y in zip(v, old)]
        k = next((j for j, x in enumerate(v) if x), None)
        if k is not None:
            if modular:
                inv = pow(v[k], -1, PRIME)
                basis[k] = [x*inv % PRIME for x in v]
            else:
                basis[k] = [x/v[k] for x in v]
    if len(basis) != 9:
        return len(basis), None
    free, = set(range(10)) - set(basis)
    out = [0]*10
    out[free] = 1
    for k in sorted(basis, reverse=True):
        value = -sum(basis[k][j]*out[j] for j in range(k+1, 10))
        out[k] = value % PRIME if modular else value
    return 9, tuple(out) if modular else integer_vector(out)


def secants(points):
    lines = defaultdict(set)
    for i, j in combinations(range(len(points)), 2):
        lines[primitive(cross(points[i], points[j]))].update((i, j))
    return lines


def station_control(H=6):
    lines = [(a,b) for a in range(-H,H+1) for b in range(-H,H+1)]
    marks = sorted({(x,a*x+b,1) for a,b in lines for x in (-2,-1,1,2)})
    all_sets = secants(marks)
    over = [v for v in all_sets.values() if len(v)>4]
    assert len(over)==4 and all(len({marks[i][0] for i in v})==1 for v in over)
    at = defaultdict(list)
    for a,b in lines:
        p = (-2,-2*a+b)
        vertices = all_sets[primitive((a,-1,b))]
        assert len(vertices)==4
        local = sorted((marks[i][0]-p[0],marks[i][1]-p[1]) for i in vertices)
        for x,y in local[1:]:
            assert Q(y,x)==a
        z = [Q(1,x) for x,_ in local[1:]]
        r=(z[2]-z[1])/(z[1]-z[0])
        intercept=z[1]-r*z[0]
        assert (r,intercept)==(Q(1,8),Q(5,24))
        at[p].append(a)
    return {"marks":len(marks),"specified_complete_lines":len(lines),"overfull_stations":len(over),
            "two_carrier_fits":sum(comb(len(l),2) for l in at.values()),
            "three_carrier_fits":sum(comb(len(l),3) for l in at.values())}


def capped_star():
    p=(0,0,1)
    rng=Random(52116)
    data=[]
    points=[p]
    for t in range(-7,8):
        h=Q(5,24)+Q(t*t,100000)
        a=1+Q(rng.randrange(-400,401),100000)
        b=a/8+h
        c=b/8+h
        assert a>Q(1,2)>b>c>0
        data.append((t,a,b,c))
        points.extend(integer_vector((1,t,z)) for z in (a,b,c))
    rich=[v for v in secants(points).values() if len(v)>=3]
    assert len(rich)==len(data) and all(0 in v and len(v)==4 for v in rich)
    maps=set()
    for (t,a,b,c),(u,x,y,z) in combinations(data,2):
        r=(c-b)/(b-a)
        assert r==(z-y)/(y-x)==Q(1,8)
        intercept,other=b-r*a,y-r*x
        slope=(other-intercept)/(u-t)
        constant=intercept-slope*t
        maps.add((r,constant,slope))
        support=[j for j,f,g,h in data if (r*f+constant+slope*j,r*g+constant+slope*j)==(g,h)]
        assert support==[t,u]
    assert len(maps)==comb(len(data),2)
    return {"marks":len(points),"complete_rays":len(data),"global_cap":4,
            "unique_two_ray_maps":len(maps),"three_ray_maps":0}


def determinant_four(rows):
    result = 0
    for j, value in enumerate(rows[0]):
        minor = [row[:j]+row[j+1:] for row in rows[1:]]
        result += (-1)**j * value * dot(minor[0], cross(minor[1], minor[2]))
    return result


def mixed_orientations():
    s = 1
    sources = [-10,-7,7,8]
    matrix = [[(t+2*s)*v for v in (1,t,t**3)] for t in sources[:3]]
    target = [-(2*t+s) for t in sources[:3]]
    denominator = dot(matrix[0], cross(matrix[1],matrix[2]))
    coeff = []
    for j in range(3):
        replaced = [[target[i] if k==j else row[k] for k in range(3)] for i,row in enumerate(matrix)]
        coeff.append(Q(dot(replaced[0],cross(replaced[1],replaced[2])),denominator))
    assert 1+dot(coeff,(1,s,s**3)) != 0
    matched = []
    for t in range(-10,11):
        u = -s-t
        if abs(u)>10 or len({s,t,u})<3:
            continue
        k = dot(coeff,(1,t,t**3))
        image = (1+k,t+k*s,t**3+k*s**3)
        if cross(image,(1,u,u**3)) == (0,0,0):
            matched.append(t)
    assert matched == sources
    return {"pivot":s,"sources":sources,"axis_coefficients":[str(q) for q in coeff]}


def cusp_control(m, exhaustive):
    ids=list(range(-m,m+1))
    points=[(1,i,i**3) for i in ids]
    rows={i:cubic_row(p) for i,p in zip(ids,points)}
    through=defaultdict(list)
    for marks in secants(points).values():
        assert len(marks)<=3
        if len(marks)==3:
            triple=sorted(ids[i] for i in marks)
            assert sum(triple)==0
            for s in triple: through[s].append(tuple(t for t in triple if t!=s))
    successful=ambiguous=recovered=covered=quartets=0
    for s in ids:
        pairs=through[s];d=len(pairs)
        count=comb(d,4)
        quartets+=count
        if s:
            assert all(2*min(t,u)<-s for t,u in pairs)
            successful+=count*max(0,d-4)
            recovered+=int(d>=4)
        else:
            ambiguous=count
        covered+=int(d>=(4 if s else 5))
        samples=combinations(pairs,4) if exhaustive else [tuple(pairs[j:j+4]) for j in (0,d-4) if d>=4]
        for sample in samples:
            flat=[s]+[z for pair in sample for z in pair]
            assert len(set(flat))==9 and sum(flat)==-3*s
            small_sources = [min(pair) for pair in sample]
            system = [[t+2*s,(t+2*s)*t,(t+2*s)*t**3,2*t+s] for t in small_sources]
            det = determinant_four(system)
            differences = prod(y-x for x,y in combinations(small_sources,2))
            assert det == 3*s*(sum(small_sources)+2*s)*differences
            assert (det==0) == (s==0)
            readings=[]
            for t,u in sample:
                direction=t*t+s*t+s*s
                assert direction==u*u+s*u+s*s
                readings.append((Q(direction),Q(1,t-s)+Q(1,u-s)))
            (d0,v0),(d1,v1)=readings[:2]
            affine=all((d1-d0)*(vk-v0)==(dk-d0)*(v1-v0) for dk,vk in readings[2:])
            assert affine==(s==0)
            rank,k=cubic_kernel([rows[z] for z in flat])
            if s:
                assert rank==9 and all(dot(k,v)%PRIME==0 for v in rows.values())
            else:
                # Two rational solutions: the defining cubic and a restriction of degree nine
                # with these roots and no t^8 term. Ranks modulo a prime give the lower bound.
                assert rank==8
        if not s and d>=5:
            rank,k=cubic_kernel([rows[s]]+[rows[z] for pair in pairs[:5] for z in pair],False)
            assert rank==9 and all(dot(k,v)==0 for v in rows.values())
    return {"marks":len(ids),"triple_lines":sum(map(len,through.values()))//3,
            "four_spoke_trainings":quartets,"ambiguous_flex_trainings":ambiguous,
            "passing_nonflex_trainings_with_one_unused_spoke":successful,
            "pivots_recovered_by_four":recovered,"pivots_recovered_with_five_fallback":covered}


def generic_triple_star():
    rng=Random(8172)
    p=(0,0,1)
    points=[p]
    pairs=[]
    for t in range(11):
        low=rng.randrange(10000,900000)
        high=rng.randrange(1000000,1800000)
        pairs.append((len(points),len(points)+1))
        points.extend(((1,t,low),(1,t,high)))
    rich=[v for v in secants(points).values() if len(v)>=3]
    assert len(rich)==len(pairs) and all(0 in v and len(v)==3 for v in rich)
    rows=[cubic_row(v) for v in points]
    successes=0
    for sample in combinations(pairs,4):
        ids=[0]+[k for pair in sample for k in pair]
        rank,form=cubic_kernel([rows[k] for k in ids])
        assert rank==9
        # A nonzero residue excludes exact vanishing over the rationals.
        successes+=sum(all(dot(form,rows[k])%PRIME==0 for k in pair)
                       for pair in pairs if pair not in sample)
    assert successes==0
    return {"marks":len(points),"global_cap":3,"observed_spokes":len(pairs),
            "unique_four_spoke_fits":comb(len(pairs),4),"unused_spoke_validations":successes}


def mixed_fiber_control():
    u=packets(7,10**10)[0]
    v=packets(5,2048)[0]
    matrix=guides()
    points=[primitive(tuple(dot(row,tensor(a,b)) for row in matrix)) for a in u for b in v]
    triples=all_lines(points)
    # The local interpolation below receives only coordinates and observed records.
    i,j=11,8
    pivot=i*len(v)+j
    pairs=sorted(tuple(k for k in e if k!=pivot) for e in triples if pivot in e)
    rows={k:cubic_row(points[k]) for k in [pivot]+[x for pair in pairs for x in pair]}
    signatures=Counter()
    representative={}
    for four in combinations(pairs,4):
        ids=[pivot]+[k for pair in four for k in pair]
        rank,key=cubic_kernel([rows[k] for k in ids])
        assert rank==9
        signatures[key]+=1
        representative.setdefault(key,ids)
    found=[]
    for key,votes in signatures.items():
        hits=sum(all(dot(key,rows[k])%PRIME==0 for k in pair) for pair in pairs)
        if hits<=6:
            continue
        _,form=cubic_kernel([rows[k] for k in representative[key]],False)
        covered=[k for k,p in enumerate(points) if dot(form,cubic_row(p))==0]
        exact_hits=sum(all(k in covered for k in pair) for pair in pairs)
        assert exact_hits==hits and votes==comb(exact_hits,4)
        found.append((tuple(covered),exact_hits,votes))
    expected={tuple(range(j,len(points),len(v))),tuple(range(i*len(v),(i+1)*len(v)))}
    assert {row[0] for row in found}==expected
    return {"marks":len(points),"true_triples":len(triples),"pivot_index":pivot,"observed_spokes":len(pairs),
            "four_spoke_trainings":sum(signatures.values()),"distinct_modular_signatures":len(signatures),
            "candidates_with_more_than_six_spokes":sorted(
                ({"covered_marks":len(c),"spokes":d,"training_votes":s} for c,d,s in found),
                key=lambda x:x["covered_marks"],reverse=True)}


if __name__=="__main__":
    print(json.dumps({"stations":station_control(),"capped_star":capped_star(),
                      "sparse_triple_star":generic_triple_star(),"mixed_orientations":mixed_orientations(),"small_cusp":cusp_control(10,True),"uniform_cusp":cusp_control(46,False),
                      "mixed_cubic_fibers":mixed_fiber_control()},indent=2))
