"""Check reversal on physical four-point carriers using exact arithmetic.

Run with Python 3 and SymPy. The line and point tests use rational coordinates,
apart from one quartic test in an explicitly constructed algebraic number field.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm

import sympy as sp


def bracket(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def score(a, u, d, p, v):
    return bracket(a, u, p) * bracket(a, d, v) / (
        bracket(a, d, p) * bracket(a, u, v)
    )



def count_reversals(coordinates):
    """Input and output are injective root directions indexed by marked rows."""
    pairs = set(coordinates.values())
    assert len({x for x, _ in pairs}) == len({y for _, y in pairs}) == len(coordinates)
    classes = {}
    for x, y in pairs:
        classes.setdefault(x*y, set()).add(x)
    classes_count = sum(len(D & {H/x for x in D}) for H, D in classes.items())
    classes_count -= sum(x == y for x, y in pairs)
    assert classes_count == sum(x != y and (y, x) in pairs for x, y in pairs)
    return classes_count


def quartic():
    t, x, z, d = sp.symbols("t x z d")

    def chord(i, j, k):
        return i*i + j*j + k*k + i*j + j*k + k*i - 100

    def two(b):
        return sp.resultant(chord(b, t, x), chord(1, x, z), x)

    def three(b, c):
        return sp.resultant(two(b), chord(c, z, d), z)

    forward, backward = three(2, 3), three(3, 2)
    f, g = [sp.Poly(h.subs(t, 4), d) for h in (forward, backward)]
    assert f.degree() == g.degree() == 8 and f.gcd(g).is_one
    assert f.resultant(g) % 101 == 11

    diff = sp.exquo(forward - backward, d - t)
    subs = sp.subresultants(forward, diff, d)
    irreducible, = [p for p, _ in sp.factor_list(subs[-1])[1] if sp.degree(p, t) == 16]
    poly = sp.Poly(irreducible, t, domain=sp.QQ)
    assert poly.count_roots(-sp.oo, sp.oo) == 16
    field = sp.QQ.alg_field_from_poly(poly, alias="u")
    u = field.unit

    def at_start(expr):
        value = field.zero
        for coefficient in sp.Poly(expr, t).all_coeffs():
            value = value*u + field.convert(coefficient)
        return value

    linear = sp.Poly(subs[-2], d)
    assert linear.degree() == 1
    end = -at_start(linear.nth(0)) / at_start(linear.nth(1))
    ring = field.poly_ring("Z")
    Z, = ring.gens

    def recover(b, c):
        quartic_poly = ring.zero
        for coeff in sp.Poly(two(b), z).all_coeffs():
            quartic_poly = quartic_poly*Z + at_start(coeff)
        factor = quartic_poly.gcd(Z**2 + Z*(c+end) + (c*c+c*end+end**2-100))
        assert factor.degree() == 1
        v = -factor[(0,)] / factor[(1,)]
        factor = (Z**2 + Z*(b+u) + (b*b+b*u+u**2-100)).gcd(
            Z**2 + Z*(1+v) + (1+v+v**2-100)
        )
        assert factor.degree() == 1
        p = -factor[(0,)] / factor[(1,)]
        assert chord(b, u, p) == chord(1, p, v) == chord(c, v, end) == field.zero
        return p, v

    p, v = recover(2, 3)
    q, w = recover(3, 2)
    a, b, c = map(field.convert, (1, 2, 3))

    def pt(s):
        return s, s**4-100*s**2

    # These field equalities and inequalities persist under every real embedding.
    assert len({a, b, c, u, v, w, p, q, end}) == 9
    row_b = score(pt(a), pt(u), pt(end), pt(p), pt(w))
    row_c = score(pt(a), pt(u), pt(end), pt(q), pt(v))
    assert row_b * row_c == field.one
    class_one = [(a, b, c), (u, v, w), (p, q, end)]
    class_two = [(a, u, end), (b, q, v), (c, p, w)]
    assert all(chord(*triple) != field.zero for triple in class_one + class_two)
    print("Quartic: start 4 has disjoint octic endpoint sets (resultant 11 mod 101).")
    print("All 16 real embeddings of the degree-16 branch have reciprocal scores"
          " and six noncollinear transversals.")


RAILS = (-1, -3)
STATIONS = (1, 2)


def pivot_weight(t, k):
    return F(k, t)


def slope(t, k):
    return 1 - pivot_weight(t, k)


def image(pivot, u, k):
    t, ordinate = pivot
    return slope(t, k)*u + pivot_weight(t, k)*ordinate


def preimage(pivot, p, k):
    t, ordinate = pivot
    return (p - pivot_weight(t, k)*ordinate) / slope(t, k)


def return_coeffs(a, b, k):
    return (slope(b, k)/slope(a, k), -pivot_weight(a, k)/slope(a, k),
            pivot_weight(b, k)/slope(a, k))


def split_certificate():
    denominator = 1
    for a, b, k in product(RAILS, RAILS, STATIONS):
        for coef in return_coeffs(a, b, k):
            denominator = lcm(denominator, coef.denominator)
    worst = F(0)
    for a, b, c in product(RAILS, repeat=3):
        if a == b == c:
            continue
        counts = Counter()
        for k, l, r in product(STATIONS, repeat=3):
            U, A, B = return_coeffs(a, b, k)
            V, AA, C = return_coeffs(a, c, l)
            sc, sb = slope(c, r), slope(b, r)
            lead = sc*U - sb*V
            rest = (sc*A - sb*AA, sc*B - pivot_weight(b, r), pivot_weight(c, r) - sb*C)
            counts[bool(lead)] += 1
            if lead:
                worst = max(worst, sum(map(abs, rest))/abs(lead))
            else:
                single, = [i for i, t in enumerate((a, b, c)) if (a, b, c).count(t) == 1]
                assert rest[single] == 0 and any(rest) and sum(rest) == 0
        assert counts == {True: 4, False: 4}
    assert denominator == 180 and worst == 6
    print("All 48 split-support branch formulas: 24 nonzero slopes (|u| ≤ 6N)"
          " and 24 nonzero differences of same-support pivot heights.")


def dense_real_control(m=5):
    N = 180*m
    pivots = list(product(RAILS, range(180, N+1, 180)))
    inputs = range(8*N, 80*N+1)
    starts = range(24*N, 32*N+1, 180)
    # Using three times the ordinate makes the entire physical output table integral.
    outputs = {k: set() for k in STATIONS}
    for pivot, k in product(pivots, STATIONS):
        t, height = pivot
        outputs[k].update((3 - (3*k)//t)*u + ((3*k)//t)*height for u in inputs)
    assert all(abs(3*left-right) < 2*min(inputs)
               for left, right in product(range(180, N+1, 180), repeat=2))
    counts = Counter()
    for a, b, c in permutations(pivots, 3):
        for u in starts:
            v = [preimage(a, image(b, u, k), k) for k in STATIONS]
            w = [preimage(a, image(c, u, l), l) for l in STATIONS]
            assert all(z.denominator == 1 and z.numerator in inputs for z in v+w)
            # Both fourth choices on both terminal carriers are actual physical marks.
            def ends(pivot, returns):
                hits = {(r, 3*image(pivot, z, r)) for r, z in product(STATIONS, returns)}
                assert all(y in outputs[r] for r, y in hits)
                return hits
            common = ends(c, v) & ends(b, w)
            same = a[0] == b[0] == c[0]
            assert bool(common) == same
            if same:
                assert image(c, v[0], 1) == image(b, w[0], 1)
            counts[same] += 1
    # Pin two original root marks. All other pivots have both endpoint carriers.
    u, z = 24*N, 30*N
    a = pivots[0]
    d = image(a, z, 1)
    products = {t: set() for t in RAILS}
    coordinates = {}
    def angle(j):
        return (j-u)/(j-z)
    for b in pivots[1:]:
        j = preimage(a, image(b, u, 1), 1)
        w = preimage(b, d, 1)
        assert all(x.denominator == 1 and x.numerator in inputs for x in (j,w))
        assert image(a, j, 1) == image(b, u, 1) and image(b, w, 1) == d
        H = angle(j)*angle(w)
        products[b[0]].add(H)
        if a[0] != b[0]:
            intercept = F(3*a[1]-b[1], 2)
            assert H == angle(intercept)
        coordinates[b] = (angle(w), angle(j))
    assert products[a[0]] == {1} and len(products[-3]) == m
    assert count_reversals(coordinates) == 0
    print(f"At one fixed root frame all {2*m-1} partners are eligible, with "
          f"{m} distinct opposite-support involutions and zero reversed pairs.")
    marks = len(pivots) + len(inputs) + sum(map(len, outputs.values()))
    selected = len(pivots)*len(inputs)
    assert marks <= (1300*180+3)*m
    print(f"Real five-support control at m={m}: {marks} points, {selected} selected four-point lines.")
    print(f"{len(starts)} core starts: {counts[True]} same-support cases closed and "
          f"{counts[False]} split-support cases missed for every physical output choice.")


def cap_four_control():
    # Generic projectivities fixing the triangle (a,u,d) separate copies.
    # This deterministic finite realization checks the argument on actual common coordinates.
    a, u, d = (F(-1), F(0)), (F(0), F(0)), (F(1), F(2))
    points = {a, u, d}
    carriers = {frozenset((a, u)), frozenset((a, d))}
    involutions = set()
    coordinates = {}
    actual_scores = set()

    def transform(point, i, j):
        x, y = point
        c = y/2
        b = 1 + x - 2*c
        aa = c - x
        aa, b = i*aa, j*b
        weight = aa+b+c
        if not weight:
            return None
        return ((-aa+c)/weight, 2*c/weight)

    def clean(old, new):
        return (set(new).isdisjoint(old)
                and all(bracket(h, j, q) for h, j in combinations(old, 2) for q in new)
                and all(bracket(h, j, q) for h, j in combinations(new, 2) for q in old-{a, u, d}))

    for i in range(1, 5):
        s = F(i, 5)
        core = [(-1, s), (-1, -2-s), (0, -s/2), (0, 1+s/2), (1, -s), (1, 2+s)]
        # An open dense set in the two-parameter diagonal group is admissible.
        for trial in range(2, 10000):
            new = [transform((F(x), F(y)), trial, trial**2) for x, y in core]
            if None not in new and clean(points, new):
                break
        else:
            raise AssertionError("No separating transform found")
        b, c, v, w, p, q = new
        scores = (score(a, u, d, p, w), score(a, u, d, q, v))
        assert scores == ((s/(s+2))**2, ((s+2)/s)**2)
        actual_scores.update(scores)
        def angle(point):
            return bracket(a, u, point)/bracket(a, d, point)
        H = angle(p)*angle(w)
        assert H == angle(q)*angle(v) and H not in involutions
        involutions.add(H)
        coordinates[b] = (angle(w), angle(p))
        coordinates[c] = (angle(v), angle(q))
        for line in [(b,u,p), (a,p,v), (c,v,d), (c,u,q), (a,q,w), (b,w,d)]:
            assert bracket(*line) == 0
            carriers.add(frozenset(line))
        carriers.update((frozenset((b, v)), frozenset((c, w))))
        points.update(new)

    # Complete only the designated lines. Every addition avoids all other pair-lines.
    selected = []
    for record in sorted(carriers, key=lambda r: sorted(r)):
        left, right = sorted(record)[:2]
        on_line = {x for x in points if not bracket(left, right, x)}
        assert on_line == record
        for j in range(2, 100000):
            if len(on_line) == 4:
                break
            trial = tuple(left[i] + j*(right[i]-left[i]) for i in (0, 1))
            if trial in points:
                continue
            if any(not bracket(h,k,trial) for h,k in combinations(points, 2)
                   if h not in on_line or k not in on_line):
                continue
            on_line.add(trial)
            points.add(trial)
        assert len(on_line) == 4
        selected.append(on_line)

    def normalized_line(p, q):
        x, y = p
        X, Y = q
        if x == X:
            return ("v", x)
        m = (Y-y)/(X-x)
        return (m, y-m*x)

    pair_counts = Counter(normalized_line(h, k) for h, k in combinations(points, 2))
    assert count_reversals(coordinates) == 8
    assert max(pair_counts.values()) == 6 and len(actual_scores) == 8
    assert len(points) == 71 and len(selected) == 34
    print("Cap-four family at four copies: 71 rational points, 34 selected four-point lines, "
          "8 distinct scores and 4 involutions at one fixed (root, start, end).")


if __name__ == "__main__":
    split_certificate()
    dense_real_control()
    cap_four_control()
    quartic()
