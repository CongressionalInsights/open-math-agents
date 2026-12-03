"""Exact controls for actual two-step paths, full fitted rows and diagonal pencils."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
import json

PRIME = 1000003


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def primitive(v):
    factor = gcd(*v)
    if not factor:
        raise ValueError("zero homogeneous vector")
    if next(t for t in v if t) < 0:
        factor = -factor
    return tuple(t//factor for t in v)


def rich_lines(points):
    lines = defaultdict(set)
    for a,b in combinations(sorted(points),2):
        lines[primitive(cross(a,b))].update((a,b))
    return {frozenset(row) for row in lines.values() if len(row)>=3}


def rank_mod(rows):
    basis = {}
    for row in rows:
        work = [t % PRIME for t in row]
        for i,old in sorted(basis.items()):
            c = work[i]
            work = [(x-c*y) % PRIME for x,y in zip(work,old)]
        if any(work):
            i = next(i for i,v in enumerate(work) if v)
            inv = pow(work[i], -1, PRIME)
            basis[i] = [t*inv % PRIME for t in work]
    return len(basis)


def dyad(a, b):
    x,y,z = a
    u,v,w = b
    return x*u,x*v+y*u,x*w+z*u,y*v,y*w+z*v,z*w


def polar(a,b,c):
    return sum(x*y*z for x,y,z in zip(a,b,c))


def raw_mate(a,b):
    l,q = polar(a,a,b),polar(a,b,b)
    return tuple(l*y-q*x for x,y in zip(a,b))


def mate(a,b):
    return primitive(raw_mate(a,b))


def composed(x,y,s):
    return raw_mate(y,raw_mate(x,s))


def binary_coefficients(values):
    """Interpolate the affine coefficients at 0,...,degree over the prime field."""
    coeff = [0]*len(values)
    basis = [1]
    diff = [v % PRIME for v in values]
    factorial = 1
    for i in range(len(values)):
        factor = diff[0]*pow(factorial,-1,PRIME)
        for j,b in enumerate(basis):
            coeff[j] = (coeff[j]+factor*b) % PRIME
        basis = [(b-i*c) % PRIME for b,c in zip([0]+basis,basis+[0])]
        diff = [(b-a) % PRIME for a,b in zip(diff,diff[1:])]
        factorial = factorial*(i+1) % PRIME
    return coeff


def resultant_rank(a,b):
    """Rank of the homogeneous Sylvester matrix for two equal-degree forms."""
    d = len(a)-1
    return rank_mod([[0]*j+v+[0]*(d-1-j) for v in (a,b) for j in range(d)])


def marked_rectangle():
    s,x,y,u = (1,2,4),(2,5,3),(3,-2,5),(7,3,-4)
    z = mate(x,s)
    t = mate(y,z)
    w = mate(u,s)
    v = mate(w,t)
    points = {s,x,y,u,v,z,w,t}
    lines = {frozenset(row) for row in ((s,x,z),(z,y,t),(s,u,w),(w,v,t))}
    assert len(points)==8 and rich_lines(points)==lines
    assert all(polar(p,p,p) for p in points)
    for L in lines:
        assert polar(*L)==0
        for a,b in combinations(L,2):
            assert mate(a,b) in L-{a,b}
    def common_edges(kept):
        seen = rich_lines(kept)
        return {(a,b) for a,b in product(kept,repeat=2) if any(
            frozenset((a,x,c)) in seen and frozenset((c,y,b)) in seen for c in kept)
            and any(frozenset((a,u,c)) in seen and frozenset((c,v,b)) in seen for c in kept)}
    assert common_edges(points)=={(s,t)} and not common_edges(points-{w})
    assert mate(u,s)==w and mate(v,t)==w
    def minor(direction):
        return cross(composed(x,y,direction),composed(u,v,direction))
    # A common projective agreement curve must meet this complex projective line.
    probes = [minor((2*k+1,3-k,5*k+2)) for k in range(9)]
    polys = [binary_coefficients([q[i] for q in probes]) for i in (0,1)]
    infinity = minor((2,-1,5))
    assert all(v[-1]==h % PRIME for v,h in zip(polys,infinity))
    assert resultant_rank(*polys)==16
    # Each raw composition restricts to coprime quartics, so its degree really is four.
    quartic_ranks = []
    for a,b in ((x,y),(u,v)):
        sample = [composed(a,b,(2*k+1,3-k,5*k+2)) for k in range(5)]
        f,g = (binary_coefficients([q[i] for q in sample]) for i in (0,1))
        quartic_ranks.append(resultant_rank(f,g))
    assert quartic_ranks==[8,8]
    assert primitive(composed(x,x,s))==s
    return dict(marks=8,actual_triples=4,cap=3,common_marked_neighbors=1,
                common_marked_neighbors_after_deletion=0,agreement_sylvester_rank=16,
                degree_four_sylvester_ranks=quartic_ranks,prime=PRIME)


def product_with_cubic(pts):
    """Enumerate every projected collinear triple and check its lift in the product."""
    marks = [(t,t**3,p[0],p[1]) for t in range(-3,4) for p in pts]
    image = [(t+1019*x+1031*y,h-1049*x+1061*y) for t,h,x,y in marks]
    assert len(set(image))==len(image)
    rows = [[] for _ in marks]
    plane = [(x,y,1) for x,y in image]
    total = 0
    for i,(x,y) in enumerate(image):
        slopes = {}
        for j in range(i+1,len(image)):
            a,b = image[j][0]-x,image[j][1]-y
            d = gcd(a,b) * (1 if a>0 or (a==0 and b>0) else -1)
            direction = a//d,b//d
            if direction in slopes:
                k = slopes[direction]
                assert k is not None, "four projected marks share a line"
                first = [u-v for u,v in zip(marks[k],marks[i])]
                second = [u-v for u,v in zip(marks[j],marks[i])]
                assert all(first[u]*second[v]==first[v]*second[u] for u,v in combinations(range(4),2))
                for point,left,right in ((i,j,k),(j,k,i),(k,i,j)):
                    rows[point].append(dyad(plane[left],plane[right]))
                total += 1
                slopes[direction] = None
            else:
                slopes[direction] = j
    assert {rank_mod(row) for row in rows}=={6}
    degrees = list(map(len,rows))
    return dict(marks=len(marks),cap=3,actual_triples=total,min_triple_degree=min(degrees),
                max_triple_degree=max(degrees),all_full_row_ranks=6)


def full_rows():
    axes = [(4729,8377),(11287,-3499),(7873,15413),(-8269,6569),(15643,2789)]
    levels = (0,1,3)
    digits = list(product(levels,repeat=len(axes)))
    pts = {d:(sum(i*a for i,(a,b) in zip(d,axes)),sum(i*b for i,(a,b) in zip(d,axes)),1)
           for d in digits}
    expected = set()
    for start in digits:
        for altered in range(1,1<<len(axes)):
            varying = [i for i in range(len(axes)) if (altered>>i)&1]
            if any(start[i] for i in varying):
                continue
            expected.add(frozenset(pts[tuple(k if i in varying else t for i,t in enumerate(start))]
                                   for k in levels))
    actual = rich_lines(pts.values())
    assert len(set(pts.values()))==243 and actual==expected and len(actual)==4**5-3**5
    assert max(map(len,actual))==3
    rows = defaultdict(list)
    for L in actual:
        for p in L:
            rows[p].append(dyad(*(L-{p})))
    slots = [list(permutations(c)) for c in combinations_with_replacement(range(3),3)]
    measured = [[sum(a[i]*b[j]*c[k] for i,j,k in terms) for terms in slots] for a,b,c in actual]
    assert rank_mod(measured)==10
    ranks = {rank_mod(records) for records in rows.values()}
    assert ranks=={6} and len(rows)==len(pts)
    return dict(marks=len(pts),actual_triples=len(actual),cap=3,min_triple_degree=min(map(len,rows.values())),
                max_triple_degree=max(map(len,rows.values())),all_full_row_ranks=6,whole_tensor_constraint_rank=10,prime=PRIME,finite_product=product_with_cubic(pts.values()))


def triangle_frame():
    a,b,c = (1,2,3),(2,3,7),(3,11,5)
    def witness(p,q):
        return cross([x*x*y for x,y in zip(p,q)],[x*y*y for x,y in zip(p,q)])
    rows = [witness(p,q) for p,q in ((a,b),(b,c),(c,a))]
    det = dot(rows[0],cross(rows[1],rows[2]))
    assert dot(a,cross(b,c))==-1 and det==39334680
    # Each side has four real marks, including its two shared triangle vertices.
    marked = {a,b,c}
    for (p,q),scales in zip(((a,b),(b,c),(c,a)),((2,5),(3,7),(4,11))):
        marked.update(primitive(tuple(x+k*y for x,y in zip(p,q))) for k in scales)
    actual = rich_lines(marked)
    carriers = [row for row in actual if len(row)==4]
    assert len(carriers)==3 and max(map(len,actual))==4
    clouds = []
    for line in carriers:
        cloud = []
        for p,q in combinations(sorted(line),2):
            f = primitive(witness(p,q))
            assert all(f) and all(dot(f,[j**3 for j in r]) for r in line)
            assert all(dot(f,[i*j*k for i,j,k in zip(p,q,r)])==0 for r in line)
            cloud.append(f)
        clouds.append(cloud)
    assert len(set().union(*clouds))==18
    triples = list(product(*clouds))
    assert len(triples)==216 and all(dot(r,cross(s,t)) for r,s,t in triples)
    return dict(frame_determinant=-1,three_pair_witness_determinant=det,marks=len(marked),four_lines=len(carriers),
                distinct_witnesses=18,independent_transversals=len(triples),max_carriers_per_subpencil=2)


if __name__=='__main__':
    print(json.dumps(dict(marked_rectangle=marked_rectangle(),full_rows=full_rows(),
                          triangle_frame=triangle_frame()),indent=2))
