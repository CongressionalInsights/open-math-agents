"""Exact incidence and rank certificates. Run with Python 3 in the checkout or the ZIP."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
for sibling in ("carrier-cycle-calibration", "rail-cap-and-rebase"):
    sys.path.append(str(here.parent / sibling))
from check_carrier_cycles import complete_carriers
from check_digit_relocation import digit_value, fixture as digit_fixture
from check_rail_cap_and_rebase import acnode, cross, incident, line_cap, primitive


def integer_point(point):
    coords = list(map(Fraction, point))
    common = lcm(*(v.denominator for v in coords))
    return primitive(tuple(int(common*v) for v in coords))


def dot(left, right):
    return sum(a*b for a, b in zip(left, right))


def dyad(p, q):
    a, b, c = p
    x, y, z = q
    return (a*x, a*y+b*x, a*z+c*x, b*y, b*z+c*y, c*z)


def echelon(rows, prime=None):
    """Rank and free-column nullspace basis, over Q or the specified prime field."""
    pivots = {}
    width = len(rows[0])
    for raw in rows:
        row = [v % prime for v in raw] if prime else list(map(Fraction, raw))
        for i, pivot in sorted(pivots.items()):
            if row[i]:
                factor = row[i]
                row = [a-factor*b for a, b in zip(row, pivot)]
                if prime:
                    row = [v % prime for v in row]
        if not any(row):
            continue
        i = next(j for j, v in enumerate(row) if v)
        if prime:
            inverse = pow(row[i], -1, prime)
            pivots[i] = [(a*inverse) % prime for a in row]
        else:
            pivots[i] = [a/row[i] for a in row]
    kernel = []
    for free in sorted(set(range(width))-pivots.keys()):
        vec = [0]*width
        vec[free] = 1
        for i, pivot in sorted(pivots.items(), reverse=True):
            value = -dot(pivot, vec)
            vec[i] = value % prime if prime else value
        kernel.append(vec)
    return len(pivots), kernel


def exponents(degree):
    return [tuple(term.count(i) for i in range(3))
            for term in combinations_with_replacement(range(3), degree)]


def skew_kernel(matrix):
    return (matrix[5]-matrix[7], matrix[6]-matrix[2], matrix[1]-matrix[3])


def six_edge_ranks(edges, prime):
    linear = [[x*y for x in p for y in q] for p, q in edges]
    rank, kernel = echelon(linear, prime)
    if rank != 6:
        return rank, 0
    quadratics, quartics = exponents(2), exponents(4)
    quartic_index = {v:i for i, v in enumerate(quartics)}
    skew = [skew_kernel(v) for v in kernel]
    equations = [[] for _ in range(3)]
    # Coefficients of D v(D) in the three free parameters of D.
    for a, b in combinations_with_replacement(range(3), 2):
        terms = [(a, b)] if a == b else [(a, b), (b, a)]
        for i in range(3):
            equations[i].append(sum(dot(kernel[j][3*i:3*i+3], skew[k])
                                    for j, k in terms) % prime)
    multiples = []
    for coefficients, multiplier in product(equations, quadratics):
        row = [0]*len(quartics)
        for power, coefficient in zip(quadratics, coefficients):
            exponent = tuple(i+j for i, j in zip(power, multiplier))
            row[quartic_index[exponent]] = coefficient
        multiples.append(row)
    return rank, echelon(multiples, prime)[0]


def symmetric_det(v):
    a, b, c, d, e, f = v
    return a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d)


def calibrated_fixture():
    perm = {i:13-i for i in range(1, 13)}
    perm[1], perm[2] = perm[2], perm[1]
    root, horizontal, vertical = (0,0,1), (1,0,0), (0,1,0)
    starts, ends, corners = {}, {}, {}
    for t, dest in perm.items():
        x = 37*t**3+149*t+131
        y = 71*t**5+103*t*t+59
        starts[t] = (x, t*x, 1)
        ends[dest] = (Fraction(y, dest), y, 1)
        corners[t] = (x, y, 1)
    core = [root, horizontal, vertical, *starts.values(), *ends.values(), *corners.values()]
    carriers = [{root, starts[t], ends[t]} for t in perm]
    carriers.extend({horizontal, corners[t], ends[perm[t]]} for t in perm)
    carriers.extend({vertical, corners[t], starts[t]} for t in perm)
    carriers.extend([{root, horizontal}, {root, vertical}])
    marks = complete_carriers(core, carriers)
    assert len(marks) == 79 and len(carriers) == 38
    edges = {t:(integer_point(starts[t]), integer_point(ends[dest])) for t, dest in perm.items()}
    root_form = (-13,1,0,0,0,0)
    inliers = {t for t, pair in edges.items() if dot(dyad(*pair), root_form) == 0}
    assert inliers == set(range(3,13))
    prime_use = Counter()
    sixes, fives = Counter(), Counter()
    for subset in combinations(edges, 6):
        all_in = inliers.issuperset(subset)
        expected = 14 if all_in else 15
        for prime in (1009, 10007):
            if six_edge_ranks([edges[t] for t in subset], prime) == (6,expected):
                sixes[expected] += 1
                prime_use[prime] += 1
                break
        else:
            raise AssertionError(("missing six-edge rank certificate", subset))
    for subset in combinations(edges, 5):
        all_in = inliers.issuperset(subset)
        for prime in (1009, 10007):
            rank, kernel = echelon([dyad(*edges[t]) for t in subset], prime)
            if rank == 5 and (all_in or symmetric_det(kernel[0]) % prime != 0):
                fives["root form" if all_in else "nonsingular"] += 1
                break
        else:
            raise AssertionError(("missing involution certificate", subset))
    def swapped(p, q):
        return dot(dyad(integer_point(p), integer_point(q)), root_form) == 0
    off_root = [sorted(g) for g in carriers if root not in g]
    whole = sum(any(swapped(pts[0], pts[i]) and
                    swapped(*(pts[j] for j in range(1,4) if j != i))
                    for i in range(1,4)) for pts in off_root)
    true_dyads = [dyad(integer_point(starts[t]), integer_point(ends[t])) for t in perm]
    fourth_dyads = []
    for t, carrier in zip(perm, carriers):
        fourth, = carrier - {root, starts[t], ends[t]}
        fourth_dyads.append(dyad(integer_point(starts[t]), integer_point(fourth)))
    true_ranks = [echelon(rows)[0] for rows in (true_dyads, fourth_dyads)]
    assert whole == 0 and len(off_root) == 24 and sixes == {14:210,15:714}
    assert fives == {"root form":252,"nonsingular":540}
    assert true_ranks[0] == 6
    return dict(marks=79, cap=4, complete_lines=38, transfers=12, root_inliers=10,
                off_root_complete_lines=len(off_root), full_root_map_pairings=whole,
                physical_root_row_ranks=true_ranks, six_edge_quartic_ranks=dict(sixes),
                six_edge_primes=dict(prime_use), five_edge_symmetric_certificates=dict(fives))


def polar(form, pivot):
    a, b, c, d, e, f = form
    return tuple(dot(row, pivot) for row in ((a,b,c), (b,d,e), (c,e,f)))


def quadratic_times_linear(form, linear):
    a, b, c, d, e, f = form
    result = Counter()
    for exp, coef in zip(exponents(2), (a,2*b,2*c,d,2*e,f)):
        for i, value in enumerate(linear):
            power = list(exp)
            power[i] += 1
            result[tuple(power)] += coef*value
    return result


def reconstructed_cubic(pivot, pairs):
    rank, kernel = echelon([dyad(*pair) for pair in pairs])
    assert rank == 4
    m, n = kernel
    first = quadratic_times_linear(m, polar(n, pivot))
    second = quadratic_times_linear(n, polar(m, pivot))
    values = [first[e]-second[e] for e in exponents(3)]
    return rank, integer_point(values) if any(values) else None


def acnodal_fixture():
    marks, lines, recovered = set(), set(), 0
    target = {(3,0,0):-1, (2,0,1):1, (0,2,1):1}
    desired = primitive(tuple(target.get(e,0) for e in exponents(3)))
    for i in [*range(2,9),44]:
        pivot = acnode(i)
        pairs = [(acnode(u), acnode(-i-u)) for u in range(14,24)]
        for u, x in pairs:
            line = cross(pivot, u)
            assert incident(line, x) and len({u, x, pivot}) == 3
            marks.update((u, x, pivot))
            lines.add(line)
        rank, cubic = reconstructed_cubic(pivot, pairs)
        assert rank == 4 and cubic == desired
        recovered += 1
    assert len(marks) == 44 and len(lines) == 80 and line_cap(marks) == 3
    return dict(marks=len(marks), cap=3, lines=len(lines), rank_four_rows=recovered,
                proportional_to="Y^2 Z - X^3 + X^2 Z", recovered_cubics=recovered)


def digit_record(row, col, length):
    d = len(row)
    base = 2*(121*length)**2+2
    vectors = [(-1,*(-6*i for i in row)), (0,*(5*j for j in col)),
               (5,*(30*(i+j) for i,j in zip(row,col))),
               (10,*(60*i+55*j for i,j in zip(row,col)))]
    return tuple((digit_value(v,base), digit_value(v,base**(d+1)),1) for v in vectors)


def pairing_poles(values):
    """The three double transpositions of four affine positions, all finite-pole here."""
    maps = []
    for j in (1,2,3):
        a,b = values[0],values[j]
        c,d = (values[k] for k in range(1,4) if k != j)
        pole = Fraction(a*b - c*d, a+b-c-d)
        residue = (a-pole)*(b-pole)
        assert residue != 0 and (c-pole)*(d-pole) == residue
        maps.append((pole,residue))
    return maps


def digit_dual_test(record):
    xs, ys = [p[0] for p in record], [p[1] for p in record]
    slope = Fraction(ys[1]-ys[0], xs[1]-xs[0])
    intercept = ys[0]-slope*xs[0]
    assert slope and all(y == slope*x+intercept for x,y in zip(xs,ys))
    fits = []
    for i,(a,u) in enumerate(pairing_poles(xs)):
        for j,(b,v) in enumerate(pairing_poles(ys)):
            shift = intercept+slope*a-b
            if i == j:
                assert shift == 0 and slope**2*u == v
            else:
                assert shift**2 == slope**2*u + v
            fits.append(((a,u),(b,v)))
    return fits


def tangent_fixture():
    """Two fixed reversing pencil maps on four-mark lines tangent to a circle."""
    marks = {(1,0,0),(0,1,0)}
    for t in range(2,10):
        m = Fraction(t*t-1,2*t)
        c = Fraction(t*t+1,2*t)
        assert c*c == m*m+1
        seed = Fraction(37*t**3+23*t+1)
        def b_mate(x):
            return (1/(m*x+c)-c)/m
        xs = {seed, 1/seed, b_mate(seed), 1/b_mate(seed)}
        assert len(xs) == 4
        assert all(1/x in xs and b_mate(x) in xs and 1/x != b_mate(x) for x in xs)
        assert all(x != 1/x and x != b_mate(x) for x in xs)
        marks.update(integer_point((x,m*x+c,1)) for x in xs)
    assert len(marks) == 34 and line_cap(marks) == 4
    return dict(marks=34, cap=4, designated_tangents=8, dual_equation="c^2=m^2+1")


def different_axes_fixture():
    # Normalized forms z and y+z, with centers s and t on the line y=0.
    s,t = (0,0,1),(1,0,1)
    marks = {s,t}
    counts = Counter()
    pairs_s,pairs_t = [],[]
    for i,y in enumerate((2,2,2,3,5,7,11),1):
        x = 37*i**3+23*i+1
        u,a,b = map(integer_point, ((x,y,1),(x,y,-1),(x-2*(1+y),y,-1-2*y)))
        assert incident(cross(s,u),a) and incident(cross(t,u),b)
        marks.update((u,a,b))
        counts[cross(cross(a,b),cross(s,t))] += 1
        pairs_s.append((u,a))
        pairs_t.append((u,b))
    assert reconstructed_cubic(s,pairs_s) == reconstructed_cubic(t,pairs_t) == (4,None)
    assert len(marks) == 23 and line_cap(marks) == 3 and sorted(counts.values()) == [1,1,1,1,3]
    return dict(marks=23, cap=3, columns=7, row_ranks=[4,4], join_multiplicities=sorted(counts.values()))


def digits_and_joins():
    prior = digit_fixture()
    assert (prior["gram"],prior["retained_marks"],prior["named_four_point_lines"],prior["cap"]) == (
        (5,5,2),96,48,4)
    rows = defaultdict(list)
    fits = Counter()
    digits = list(product(range(3), repeat=4))
    for r, u in product(digits, repeat=2):
        if (dot(r,r), dot(u,u), dot(r,u)) == (5,5,2):
            p, v, s, y = digit_record(r,u,3)
            assert all(x+y0 == 2*s0 for x,y0,s0 in zip(v,y,s))
            assert all(5*p0 == 6*v0-s0 for p0,v0,s0 in zip(p,v,s))
            rows[s].append((v,y))
            fits.update(digit_dual_test((p,v,s,y)))
    assert sum(map(len,rows.values())) == 48
    # Two richer station rows in the same pinned digit construction, Gram (4,4,0).
    tables = []
    marks, lines = set(), set()
    for support in (set(range(8)),set(range(1,9))):
        table = {}
        pivots = set()
        for chosen in combinations(sorted(support),4):
            col = tuple(int(i in chosen) for i in range(10))
            row = tuple(int(i in support and not c) for i,c in enumerate(col))
            p,u,s,y = digit_record(row,col,2)
            assert all(x+y0 == 2*s0 for x,y0,s0 in zip(u,y,s))
            assert all(5*p0 == 6*u0-s0 for p0,u0,s0 in zip(p,u,s))
            marks.update((p,u,s,y))
            line = cross(s,u)
            assert incident(line,p) and incident(line,y)
            lines.add(line)
            pivots.add(s)
            table[u] = (y,p)
        pivot, = pivots
        # The algebraic identities give the upper bound four for the first rank.
        for which, wanted in [(0,4),(1,6)]:
            rank, _ = echelon([dyad(u,values[which]) for u,values in table.items()],10007)
            assert rank == wanted
        tables.append((pivot,table))
    (s, first), (t, second) = tables
    baseline = cross(s,t)
    shared = set(first) & set(second)
    off = [u for u in shared if not incident(baseline,u)]
    joins = {cross(cross(first[u][0],second[u][0]),baseline) for u in off}
    # One common point at infinity, in the actual projected plane.
    assert len(joins) == 1 and next(iter(joins))[2] == 0
    assert len(off) == 35 and len(lines) == 140 and line_cap(marks) == 4
    return dict(prior_marks=96, prior_lines=48, prior_cap=4,
                prior_midpoint_triples=48, prior_dual_checks=sum(fits.values()),
                max_lines_at_one_fixed_pair=max(fits.values()), two_row_marks=len(marks), two_row_lines=len(lines),
                two_row_cap=4, row_sizes=[len(first),len(second)], shared_off_baseline=len(off),
                distinct_join_points=len(joins), midpoint_row_rank=4, other_output_row_rank=6)


if __name__ == "__main__":
    print(json.dumps({"pencil":calibrated_fixture(), "acnodal":acnodal_fixture(),
                      "digit":digits_and_joins(), "dual_conic":tangent_fixture(),
                      "different_axes":different_axes_fixture()}, indent=2, sort_keys=True))
