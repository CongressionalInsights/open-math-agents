"""Exact controls for a dense cuspidal table and transport between two middle points."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from random import Random
import json


def primitive(coords):
    coords = tuple(coords)
    divisor = gcd(*coords)
    assert divisor, "Two coincident points or lines"
    sign = next(x for x in reversed(coords) if x)
    return tuple(x // (divisor if sign > 0 else -divisor) for x in coords)


def cross(p, q):
    return primitive((p[1]*q[2] - p[2]*q[1], p[2]*q[0] - p[0]*q[2],
                      p[0]*q[1] - p[1]*q[0]))


def det(p, q, r):
    return (p[0]*(q[1]*r[2] - q[2]*r[1]) - p[1]*(q[0]*r[2] - q[2]*r[0])
            + p[2]*(q[0]*r[1] - q[1]*r[0]))


def meet(p, q, r, s):
    return cross(cross(p, q), cross(r, s))


def secants(marks):
    lines = defaultdict(set)
    for p, q in combinations(marks, 2):
        lines[cross(p, q)].update((p, q))
    return lines


def cusp(t):
    return (t, t**3, 1)


def cusp_pair(t):
    return cusp(t), cusp(t + 1)


def nonsingular_mod(rows, prime):
    matrix = [[x % prime for x in row] for row in rows]
    for i in range(len(rows)):
        pivot = next((j for j in range(i, len(rows)) if matrix[j][i]), None)
        if pivot is None:
            return False
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        inv = pow(matrix[i][i], -1, prime)
        for j in range(i + 1, len(rows)):
            factor = matrix[j][i]*inv % prime
            for k in range(i, len(rows)):
                matrix[j][k] = (matrix[j][k] - factor*matrix[i][k]) % prime
    return True


def row_obstruction(m=12):
    rows = [cusp_pair(10*r) for r in range(3*m, 4*m)]
    ys = [10*r + 3 for r in range(6*m, 7*m)]
    outputs = [cusp_pair(y) for y in ys]
    col_by_t = {-1-a[0][0]-y: cusp_pair(-1-a[0][0]-y) for a, y in product(rows, ys)}
    core = [(a, col_by_t[-1-a[0][0]-b[0][0]], b) for a, b in product(rows, outputs)]
    exceptional = cusp_pair(-1)
    bridge = cusp_pair(-ys[0])
    special = []
    for i, j in enumerate(range(2*m, 4*m, 2)):
        s = j*j
        b = (7*s**m, 7*s**(m + 1), 1)
        # Distinct points on the prescribed ray through the row's unprimed point.
        zp = primitive(tuple((1237 + 71*i)*x + (5591 + 19*i)*y for x, y in zip(exceptional[0], b)))
        special.append((exceptional, (cusp(j), zp), (b, cusp(1-j))))
    records = core + [(exceptional, bridge, outputs[0])] + special
    pairs = [{r[i] for r in records} for i in range(3)]
    marks = {p for family in pairs for pair in family for p in pair}
    assert len(marks) == 2*sum(map(len, pairs))
    assert all(len({(r[i], r[j]) for r in records}) == len(records) for i, j in combinations(range(3), 2))
    for (a, ap), (z, zp), (b, bp) in records:
        assert meet(ap, z, a, zp) == b and det(a, z, bp) == 0
    # Check the entire induced exceptional row in the three specified matchings.
    actual = set()
    a, ap = exceptional
    for z, zp in pairs[1]:
        for b, bp in pairs[2]:
            if det(ap, z, b) == det(a, zp, b) == det(a, z, bp) == 0:
                actual.add((exceptional, (z, zp), (b, bp)))
    assert actual == set(special + [(exceptional, bridge, outputs[0])])
    hist = Counter(map(len, secants(marks).values()))
    assert max(hist) == 3 and len(marks) == 12*m + 2
    checks = {}
    for degree in (1, 2, 3):
        exponents = [(k-j, j) for k in range(degree+1) for j in range(k+1)]
        matrix = [[b[0]**i * b[1]**j for i, j in exponents] for _, _, (b, _) in special]
        size = len(exponents)
        for subset in combinations(matrix, size):
            assert any(nonsingular_mod(subset, p) for p in (1000000007, 1000000009, 998244353))
        checks[degree] = comb(m, size)
    return dict(marks=len(marks), specified_records=len(records), dense_core=len(core),
                whole_exceptional_row=len(actual), actual_cap=max(hist), nonsingular_subsets=checks)


def completed_rectangle():
    rng = Random(6910102)
    marks, carriers = set(), []
    def free():
        point = (rng.randrange(200, 900000), rng.randrange(200, 900000), 1)
        assert point not in marks
        marks.add(point)
        return point

    def complete(i, p, j, q):
        stations = sorted(rng.sample(range(2, 99), 4))
        line = [None]*4
        line[i], line[j] = p, q
        scale = rng.randrange(1009, 1000007)
        for h in sorted(set(range(4)) - {i, j}):
            s = scale * Fraction(stations[h]-stations[i], stations[j]-stations[h])
            point = primitive(tuple(s.denominator*x + s.numerator*y for x, y in zip(p, q)))
            assert point not in marks
            marks.add(point)
            line[h] = point
        carriers.append(tuple(line))
        return tuple(line)

    us, oth = [free() for _ in range(2)], [free() for _ in range(2)]
    cols = [free() for _ in range(4)]
    partners = [complete(0, free(), 1, free()) for _ in range(3)]
    transferred, old_hits = defaultdict(set), defaultdict(set)
    directions_seen, equal_reverse, differing_bases = set(), 0, 0
    for f in partners:
        k, l = f[2], f[3]
        first_rows = {u: complete(0, u, 2, k)[1] for u in us}
        second_rows = {u: complete(0, u, 3, l)[1] for u in oth}
        for v in cols:
            dline = complete(1, v, 2, k)
            a, dmark = dline[0], dline[3]
            hline = complete(0, a, 3, l)
            w, emark = hline[1], hline[2]
            assert meet(k, v, l, w) == a and a not in f and w != v
            transferred[v].add(cross(v, w))
            # Coordinates in the affine basis with origin a and k,l at infinity.
            def axes(p):
                return (Fraction(det(p,l,a), det(k,l,p)), Fraction(det(k,p,a), det(k,l,p)))
            def direction(p):
                assert det(k,l,p) == 0
                return -Fraction(det(k,p,a), det(p,l,a))
            (s, zero), (d, zero2) = axes(v), axes(dmark)
            (zero3, t), (zero4, e) = axes(w), axes(emark)
            assert zero == zero2 == zero3 == zero4 == 0 and all((s,d,t,e))
            rev = meet(k, l, dmark, emark)
            rev_swapped = meet(l, k, emark, dmark)
            same = meet(k, l, v, w)
            x, y = meet(k, l, v, emark), meet(k, l, dmark, w)
            assert rev == rev_swapped and direction(same) == t/s and direction(rev) == e/d
            assert direction(rev) == direction(same) * (s/d) * (e/t)
            assert direction(same)*direction(rev) == direction(x)*direction(y)
            directions_seen.add((s/d, e/t))
            old, new = {}, {}
            for u, b in first_rows.items():
                base = complete(0, a, 1, b)
                site = meet(a, b, u, v)
                assert site not in base and meet(a, v, b, u) == k
                old_hits[u, v].add(site)
                old[u] = base
            for u, b in second_rows.items():
                base = complete(0, a, 1, b)
                assert meet(a, w, b, u) == l and meet(a, b, u, w) not in base
                new[u] = base
            for left, right in product(old.values(), new.values()):
                assert set(left) & set(right) == {a}
                differing_bases += 1
                equal_reverse += int(rev == rev_swapped)
    assert all(len(x) == len(partners) for x in [*transferred.values(), *old_hits.values()])
    lines = secants(marks)
    assert {frozenset(s) for s in lines.values() if len(s)>2} == {frozenset(c) for c in carriers}
    hist = Counter(map(len, lines.values()))
    assert len(directions_seen) == len(partners)*len(cols)
    return dict(partners=len(partners), original_columns=len(cols), rows_per_middle=len(us),
                different_bases_sharing_one_root=differing_bases, identical_reverse_sites=equal_reverse,
                different_connector_ratio_pairs=len(directions_seen), fixed_chords=len(old_hits),
                different_forward_sites_per_fixed_chord=len(partners), marks=len(marks),
                four_lines=hist[4], ordinary_lines=hist[2])


if __name__ == "__main__":
    print(json.dumps(dict(green=row_obstruction(), erdos=completed_rectangle()), indent=2))
