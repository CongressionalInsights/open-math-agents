"""Reproduce the overlap counts and closed-cycle tests over the rationals."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, lcm
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / 'neighboring-pivots'))
from check_neighboring_pivots import eligible_patch
from check_corridor_interpolation import (PRIME, all_lines, cross, cubic_kernel, cubic_row,
                                         dot, integer_vector, secants)


def form_through(points):
    rank, form = cubic_kernel([cubic_row(p) for p in points], modular=False)
    assert rank == 9
    return form


def common_marks(f, g, points):
    return {p for p in points if dot(f, cubic_row(p)) == dot(g, cubic_row(p)) == 0}


def frame_overlap():
    base = [(1,0,0),(0,1,0),(1,1,0),(5,0,1),(-5,0,1),(0,5,1),(0,-5,1)]
    p_pair, q_pair = [(3,4,1),(-3,4,1)], [(4,3,1),integer_vector((4,F(-3,5),1))]
    f, g = (form_through(base+pair) for pair in (p_pair,q_pair))
    others = {(4,3,1),(-3,-4,1)}
    pool = set(base+p_pair+q_pair) | others | {(x,y,1) for x in range(-12,13) for y in range(-12,13)}
    assert f != g and common_marks(f,g,pool) == set(base) | others
    assert all(x-y == 1 for x,y,z in others)
    p_pair, q_pair = [(7,2,1),(3,2,1)], [(2,-3,1),integer_vector((2,F(7,5),1))]
    f, g = (form_through(base+pair) for pair in (p_pair,q_pair))
    others = {(7,2,1),(2,-3,1)} | {(5+y,y,1) for y in range(10,19)}
    pool = set(base+p_pair+q_pair) | others
    assert f != g and common_marks(f,g,pool) == set(base) | others
    assert all(x-y == 5 for x,y,z in others)
    cap = max(map(len, secants(sorted(pool)).values()))
    assert len(others) == cap-3 == 11
    return dict(anchor_marks=7, ordinary_common_extra=2, ordinary_direction=1,
                exceptional_common_extra=len(others), exceptional_direction=5, exceptional_global_cap=cap)


def frame_tail(points, baseline, p, q, p_pair, q_pair):
    r, = set(baseline)-{p,q}
    origin = cross(cross(points[p],points[next(iter(p_pair))]),
                   cross(points[q],points[next(iter(q_pair))]))
    change = adj(transpose((points[p],points[q],origin)))
    coord = [matvec(change,v) for v in points]
    R,S,_ = coord[r]
    def xy(i):
        X,Y,Z = coord[i]
        return F(X,Z), F(Y,Z)
    a,b = [xy(i)[0] for i in sorted(p_pair)]
    c,d = [xy(i)[1] for i in sorted(q_pair)]
    exceptional = {S*a,S*b} & {-R*c,-R*d}
    fibers = defaultdict(set)
    for i,(X,Y,Z) in enumerate(coord):
        if not X*Y*Z:
            continue
        x,y = xy(i)
        t = S*x-R*y
        if t in exceptional:
            continue
        w = (1-(x-a)*(x-b)/(a*b)-(y-c)*(y-d)/(c*d))/(x*y)
        fibers[integer_vector((t,w,1))].add(i)
    image = sorted(fibers)
    assert max(map(len,fibers.values())) <= 2
    supports = []
    for line,row in secants(image).items():
        if line[1] != 0:  # A normalized cubic lifts to a nonvertical line.
            supports.append(set.union(*(fibers[image[i]] for i in row)))
    result = {}
    for cutoff in (4,8,16):
        rich = [s for s in supports if len(s) >= cutoff]
        pairs = {pair for s in rich for pair in combinations(sorted(s),2)}
        result[str(cutoff)] = dict(forms=len(rich),covered_pairs=len(pairs))
    large = [s for s in supports if len(s) >= 4]
    assert all(len(u & v) <= 2 for u,v in combinations(large,2))
    return dict(trimmed_marks=sum(map(len,fibers.values())), max_off_anchor_support=max(map(len,supports)),
                pair_tails=result)


def trimmed_boxes():
    vals = [i+35*j for i,j in product(range(-4,5),repeat=2)]
    first = {(t,t**3,1) for t in vals}
    second = {(t,2*t**3+10**12*t,1) for t in vals}
    points = sorted(first | second)
    Random(731496).shuffle(points)
    universe = set(range(len(points)))
    reference = [{i for i in universe if points[i] in c} for c in (first,second)]
    triples = sorted(all_lines(points))
    spokes = defaultdict(list)
    for line in triples:
        for p in line:
            spokes[p].append(frozenset(set(line)-{p}))
    rows = [tuple(k % PRIME for k in cubic_row(p)) for p in points]
    scores = {}
    def check(allowed):
        bins = Counter()
        charges = Counter()
        for line in triples:
            if not set(line) <= allowed:
                continue
            for p,q in permutations(line,2):
                seed = eligible_patch(line,p,q,spokes,allowed)
                if not seed:
                    continue
                rank, label = cubic_kernel([rows[i] for i in seed]); assert rank == 9
                if label not in scores:
                    scores[label] = {i for i in universe if dot(label,rows[i]) % PRIME == 0}
                hits = scores[label] & allowed
                if len(hits) < 19:
                    bins['small'] += 1
                    continue
                # Each planted integral cubic has degree three. A different
                # cubic intersects each in at most nine points. The seed rank
                # and exact rational membership certify the complete rich fit.
                curve, = [c for c in reference if set(seed) <= c]
                assert hits == curve & allowed
                bins['rich'] += 1
                charges[tuple(sorted((p,q)))] += 1
        return dict(points=len(allowed), sampled=sum(bins.values()), rich=bins['rich'],
                    small=bins['small'], unique_charged_pairs=len(charges),
                    max_pair_charge=max(charges.values()))
    before = check(universe)
    shared, = reference[0] & reference[1]
    after = check(universe-{shared})
    assert before['small'] > 0 and after['small'] == 0 and after['rich'] > 0
    base = next(b for b in triples if shared in b and set(b) <= reference[0])
    q = next(i for i in base if i != shared)
    tails = []
    for curve in reference:
        a,b = next((a,b) for a,b in product(spokes[shared],spokes[q])
                   if a <= curve and b <= reference[0] and a.isdisjoint(base)
                   and b.isdisjoint(base) and a.isdisjoint(b))
        tails.append(frame_tail(points,base,shared,q,a,b))
    assert tails[0]['pair_tails']['16']['forms'] == 1 and tails[1]['pair_tails']['16']['forms'] == 0
    return dict(cap=3, before=before, after_removing_shared_point=after,
                one_curve_frame=tails[0], mixed_frame=tails[1])


def matvec(A,x):
    return tuple(dot(row,x) for row in A)


def mm(A,B):
    cols = list(zip(*B))
    return tuple(tuple(dot(row,col) for col in cols) for row in A)


def transpose(A):
    return tuple(zip(*A))


def adj(A):
    return transpose((cross(A[1],A[2]), cross(A[2],A[0]), cross(A[0],A[1])))


def det(A):
    return dot(A[0],cross(A[1],A[2]))


def ints(A):
    values = [F(a) for row in A for a in row]
    denom = lcm(*(a.denominator for a in values))
    nums = [int(a*denom) for a in values]
    divisor = gcd(*nums)
    return tuple(tuple(nums[3*i+j]//divisor for j in range(3)) for i in range(3))


def short(A):
    divisor = gcd(*(v for row in A for v in row))
    return tuple(tuple(v//divisor for v in row) for row in A)


def affine(p,q,t):
    return tuple((1-t)*a+t*b for a,b in zip(p,q))


def trace(A):
    return sum(A[i][i] for i in range(3))


def spectrum(A):
    return trace(A), trace(adj(A)), det(A)


def discriminant(A):
    a,b,c = spectrum(A)
    return a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c


def invariant(A):
    return F(trace(A)**3,det(A))


def key(x):
    return integer_vector(x)


def transfer_hits(A, points):
    lookup = set(map(key,points))
    return sum(key(matvec(A,p)) in lookup for p in lookup)


def lifted_image(p,q,s,t):
    r,v = F(s,1-s),F(t,1-t)
    b = v/(r-v)
    return tuple(b/r*x+b*y for x,y in zip(p,q))


def cycle(points, fractions=None):
    """Recover maps using just a cycle's two genuine carriers at each pivot."""
    fractions = fractions or [(F(2),F(3))]*4
    actual = list(points)
    maps = []
    mus = []
    crosses = []
    def positions(i,j):
        edge = i if (i+1)%4 == j else j
        s,t = fractions[edge]
        return (s,t) if i%2 == 0 else (1-s,1-t)
    for i,p in enumerate(points):
        j,k = (i-1)%4,(i+1)%4
        image = [p]+[lifted_image(p,points[b],*positions(i,b)) for b in (j,k)]
        src = transpose((p,points[j],points[k]))
        assert det(src)
        A = ints(mm(transpose(image),adj(src)))
        for b in (j,k):
            s,t = positions(i,b)
            u,v = affine(p,points[b],s),affine(p,points[b],t)
            assert key(matvec(A,p)) == key(p) and key(matvec(A,points[b])) == key(u)
            assert key(matvec(A,u)) == key(v)
        maps.append(A)
        s,t = positions(i,k)
        u,v = affine(p,points[k],s),affine(p,points[k],t)
        actual.extend([u,v])
        r,rv = F(s,1-s),F(t,1-t)
        mus.append(-rv/r**2)
        crosses.append(rv/r if i%2 == 0 else r/rv)
    for i in range(4):
        j = (i+1)%4
        p,q = points[i],points[j]
        A,B = maps[i],maps[j]
        # The affine lifts of p and q have last coordinate one.
        a,b = matvec(A,p)[2], matvec(B,q)[2]
        u = actual[4+2*i]
        assert all(v*b == mus[i]*w*a for v,w in zip(matvec(A,q),matvec(B,p)))
        assert all(v*b == -w*a for v,w in zip(matvec(A,u),matvec(B,u)))
    words = []
    I = ((1,0,0),(0,1,0),(0,0,1))
    for i,direction in product(range(4),(1,-1)):
        W = I
        for step in range(4):
            W = mm(maps[(i+direction*step)%4],W)
        words.append(W)
    return actual, words, mus[0]*mus[1]*mus[2]*mus[3], crosses


def square_fixtures():
    points = [(0,0,1),(3,2,1),(1,-4,1),(4,-3,1)]
    controls = []
    for bank,new_y in ((None,0),(0,-1),(3,-2)):
        quad = points.copy()
        if bank is not None:
            x,_,z = quad[bank]; quad[bank] = (x,new_y,z)
        marks, words, H, cross_ratios = cycle(quad)
        assert H == 1 and len(set(cross_ratios)) == len({spectrum(W) for W in words}) == 1
        assert all(discriminant(W) and not transfer_hits(W,marks) for W in words)
        controls.append(str(invariant(words[0])))
    assert len(set(controls)) == 3
    steered = [(F(9,5),F(27,11))]+[(F(2),F(3))]*3
    changed_marks, words, H, cross_ratios = cycle(points,steered)
    assert max(map(len,secants([key(p) for p in changed_marks]).values())) == 4
    assert len(set(cross_ratios)) == 1 and H == F(8,9)
    assert spectrum(words[0]) != spectrum(words[1])
    return dict(common_edge_ratio=str(cross_ratios[0]), flat_word_invariants=controls,
                flat_reverse_characteristic_polynomials_equal=True,
                changed_cycle_product=str(H), changed_reverse_characteristic_polynomials_equal=False)


def bipartite_control(m=4):
    rng = Random(310618)
    a = [(rng.randrange(0,90),rng.randrange(-30000,30000),1) for _ in range(m)]
    b = [(rng.randrange(1000,1090),rng.randrange(-30000,30000),1) for _ in range(m)]
    marks = set(a+b)
    for p,q in product(a,b):
        u,v = affine(p,q,2),affine(p,q,3)
        assert p[0] < q[0] < 1500 < u[0] < v[0]
        marks.update((u,v))
    rich = [s for s in secants(sorted(marks)).values() if len(s)>=3]
    assert len(rich) == m*m and {len(s) for s in rich} == {4}
    # Recover the two projective ray formulas from one root in a nonuniform gauge.
    A = [tuple((i+2)*v for v in p) for i,p in enumerate(a)]
    B = [tuple((3*j+5)*v for v in q) for j,q in enumerate(b)]
    mu = [[F(3*(3*j+5),8*(i+2)) for j in range(m)] for i in range(m)]
    for i,j in product(range(m),repeat=2):
        row,col = mu[i][0],mu[0][0]/mu[0][j]
        assert (col/row)*mu[i][j] == 1
        for h,fraction in ((F(3,4),2),(F(3,4)**2,3)):
            ray = tuple(row*x-h*col*y for x,y in zip(A[i],B[j]))
            assert key(ray) == key(affine(a[i],b[j],fraction))
    invariants = set()
    tested = 0
    for (p,r),(q,s) in product(combinations(a,2), combinations(b,2)):
        _,words,H,ratios = cycle([p,q,r,s])
        assert H == 1 and len(set(ratios)) == len({spectrum(W) for W in words}) == 1
        for W in words:
            assert discriminant(W) and not transfer_hits(W,marks)
            tested += len(marks)
        invariants.add(invariant(words[0]))
    squares = (m*(m-1)//2)**2
    assert len(invariants) == squares
    return dict(marks=len(marks), global_cap=4, complete_lines=len(rich), four_pivot_cycles=squares,
                distinct_word_invariants=len(invariants), flat_cycles=squares, synchronized_root_edges=m*m,
                original_point_tests=tested, marked_transfers=0)


def linked_squares():
    left = [(0,0,1),(300,200,1),(100,-400,1),(400,-300,1)]
    left_marks, first, h1, _ = cycle(left)
    u,v = left_marks[4:6]
    right = [v,u,(907,-751,1),(612,1103,1)]
    right_marks, second, h2, _ = cycle(right)
    a,b = set(left_marks),set(right_marks)
    points = a | b
    assert h1 == h2 == 1 and a & b == {left[0],left[1],u,v} and len(points) == 20
    rich = [line for line in secants([key(p) for p in sorted(points)]).values() if len(line)>=3]
    assert len(rich) == 7 and all(len(line) == 4 for line in rich)
    for line in rich:
        vals = sorted(sorted(points)[i][0] for i in line)
        assert vals[1] < 450 < vals[2]
    assert all(not transfer_hits(W,points) for W in first+second)
    compares = []
    for A,B in product(first,second):
        C = short(mm(mm(A,B),mm(adj(A),adj(B))))
        assert det(C) and discriminant(C) and not transfer_hits(C,points)
        compares.append(invariant(C))
    return dict(marks=len(points), global_cap=4, complete_lines=len(rich), shared_carriers=1,
                cycle_words=16, cross_bank_commutators=len(compares),
                distinct_commutator_invariants=len(set(compares)), marked_transfers=0)


if __name__ == '__main__':
    print(json.dumps(dict(frame_overlap=frame_overlap(), subset_test=trimmed_boxes(),
                          square_fixtures=square_fixtures(), bipartite=bipartite_control(),
                          linked_squares=linked_squares()), indent=2, sort_keys=True))
