"""Exact projective tests for the one-mark cubic and reciprocal carrier witnesses."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import json
import sys

siblings = Path(__file__).resolve().parent.parent
for folder in ("pinned-grids-carrier-spectra", "corridor-interpolation", "pencil-agreement-faces"):
    sys.path.append(str(siblings / folder))
from check_corridor_interpolation import cross, cubic_kernel, cubic_row, dot, integer_vector, primitive
from check_pencil_agreement_faces import rich_lines
from check_pinned_grids_carrier_spectra import A, AP, B, BP, BASE, BASEP, coefficient, compatible, grid, meet


def parameters(p, mate):
    x, y, z = p
    u, v, w = mate
    return Q(w, v), Q(z-x, y), Q(w, u), Q(z-y, x)


def forms(params, p):
    a, b, c, d = params
    x, y, z = p
    return x*(z-a*y)*(x-z+b*y), y*(z-c*x)*(y-z+d*x)


def numerator(params, p):
    a, b, c, _ = params
    x, y, z = p
    return c*x*(x-z) + a*b*y*(z-y) + (-a*b*c+a*c-a+b*c)*x*y


def cubic(one, two, p):
    x, _, z = p
    return (two[2]*x-z)*numerator(one, p) - (one[2]*x-z)*numerator(two, p)


def half_test(params, p, mate):
    # Compute directly from the two split cubics and the original geometric intersection.
    v = meet(A, mate, AP, p)
    f, g = forms(params, p)
    h, k = forms(params, v)
    assert (f, g) != (0, 0)
    return h*g-k*f == 0


def pack(params):
    a, b, c, d = map(Q, params)
    p = integer_vector((1-b, 1-d, 1-b*d))
    mate = integer_vector((1/c, 1/a, 1))
    assert parameters(p, mate) == tuple(params)
    return p, mate


def third_root(form, p, q):
    # On their line the binary cubic is s*t*(u*s+v*t).
    plus = form(tuple(x+y for x, y in zip(p, q)))
    minus = form(tuple(x-y for x, y in zip(p, q)))
    u, v = plus-minus, plus+minus
    if (u, v) == (0, 0):
        return None
    result = integer_vector(tuple(v*x-u*y for x, y in zip(p, q)))
    assert form(result) == 0
    return result


def secant_points(form, count):
    known = {A, AP, B, BP, BASE}
    assert all(form(p) == 0 for p in known)
    while len(known) < count:
        new = {third_root(form, p, q) for p, q in combinations(sorted(known), 2)}
        new.discard(None)
        assert new-known
        known.update(new)
    return sorted(known, key=lambda p: (max(map(abs, p)), p))


def packet(p, mate, seq):
    item = grid(p, mate)
    # Extra second endpoints complete all three actual coarse records.
    up = integer_vector(tuple(1009*x+(2*seq+1)*y for x, y in zip(p, B)))
    vp = integer_vector(tuple(1231*x+(2*seq+3)*y for x, y in zip(p, A)))
    assert dot(cross(B, p), up) == dot(cross(A, p), vp) == 0
    return item, {p, mate, item[3], item[4], up, vp}


def check_all_observed_marks(marks, anchors):
    observed = []
    for params, base_marks in anchors:
        hits = set()
        for p in marks-base_marks:
            x, y, z = p
            if not x*(y-z)*(x+y-z):
                continue
            f, g = forms(params, p)
            assert (f, g) != (0, 0)
            ray = cross(AP, p)
            for w in marks-{AP, p}:
                if dot(ray, w):
                    continue
                h, k = forms(params, w)
                if h*g == k*f:
                    hits.add((p, w))
        observed.append(hits)
    tested = 0
    for (i, (g, _)), (j, (h, _)) in combinations(enumerate(anchors), 2):
        if g[2] == h[2]:
            continue
        for p, w in observed[i] & observed[j]:
            x, y, z = p
            if (g[3]*x+y-z)*(h[3]*x+y-z):
                assert cubic(g, h, p) == 0
                tested += 1
    return dict(marked_triples=sum(map(len, observed)), shared_regular_witnesses=tested)


def skew_witnesses():
    anchor = ((25, 28, 32, 3), (4, 7, 10, 8))
    form = lambda p: cubic(*anchor, p)
    points = secant_points(form, 80)
    all_marks = {A, AP, B, BP, BASE, BASEP}
    grids = []
    for idx, par in enumerate(anchor):
        item, extra = packet(*pack(par), idx)
        grids.append(item)
        all_marks.update(extra)
    assert not compatible(*grids)
    assert max(map(len, rich_lines(sorted(all_marks)))) == 3
    params = list(anchor)
    targets = []
    rng = Random(6910102)
    for p in points:
        x, y, z = p
        a, b, c, d = anchor[0]
        den = (c*x-z)*(x+y-z)
        if not x*y*den*(y-z)*(x-z) or any(d0*x+y-z == 0 for _, _, _, d0 in anchor):
            continue
        t = Q(numerator(anchor[0], p), den)
        if not t or t == 1 or t*y == z or p in all_marks:
            continue
        mate = integer_vector((Q(1, rng.randrange(101, 10091)), 1/t, 1))
        u, v = meet(B, mate, BP, p), meet(A, mate, AP, p)
        if len({A, AP, B, BP, BASE, p, mate, u, v}) != 9:
            continue
        item, extra = packet(p, mate, 2+len(targets))
        if extra & all_marks or len(extra) != 6:
            continue
        if max(map(len, rich_lines(sorted(all_marks | extra)))) > 3:
            continue
        assert all(half_test(par, p, mate) for par in anchor)
        assert all(not compatible(item, old) for old in grids)
        assert form(p) == 0
        targets.append(p)
        params.append(parameters(p, mate))
        all_marks.update(extra)
        grids.append(item)
        if len(targets) == 8:
            break
    assert len(targets) == 8
    assert cubic_kernel([cubic_row(p) for p in {A, AP, B, BP, BASE, *targets}], modular=False)[0] == 9
    assert len(all_marks) == 66
    assert len(set.union(*(g[0] for g in grids))) == 45
    return dict(grids=len(grids), original_marks=len(all_marks), line_cap=3,
                shared_target_hits=2*len(targets), incompatible_pairs=comb(len(grids), 2),
                original_points_tested_on_unique_comparison_cubic=5+len(targets),
                all_marked_rays=check_all_observed_marks(all_marks, [(p, g[0]) for p, g in zip(params, grids)]))


def compatible_witnesses():
    def cusp(t):
        return (t, t**3, 1)
    p0, p1, o = (cusp(t) for t in (100, 213, -314))
    def coordinates(p):
        return (dot(p, cross(p1, o)), dot(p, cross(o, p0)), dot(p, cross(p0, p1)))
    ap, bp = coordinates(cusp(101)), coordinates(cusp(214))
    scales = (Q(bp[2], bp[0]), Q(ap[2], ap[1]), 1)
    def mark(t):
        return integer_vector(tuple(u*v for u, v in zip(scales, coordinates(cusp(t)))))
    assert [mark(t) for t in (100, 101, 213, 214, -314)] == [A, AP, B, BP, BASE]
    sites = [(mark(t), mark(t+1)) for t in range(1001, 1136, 17)]
    par = [parameters(*site) for site in sites]
    grids = [grid(*site) for site in sites]
    marks = set.union(*(g[0] for g in grids))
    assert all(compatible(g, h) for g, h in combinations(grids, 2))
    assert all(half_test(p, *site) for i, p in enumerate(par) for j, site in enumerate(sites) if i != j)
    assert all(cubic(p, q, z) == 0 for p, q in combinations(par, 2) for z in marks)
    assert len({p[2] for p in par}) == len(par)
    assert cubic_kernel([cubic_row(z) for z in marks], modular=False)[0] == 9
    return dict(grids=len(grids), marks_on_common_cubic=len(marks), half_hits=len(grids)*(len(grids)-1),
                full_agreements=comb(len(grids), 2), comparison_cubics_recovering_curve=comb(len(grids), 2))


def reciprocal_array():
    rng = Random(1016924)
    marks = set()
    lines = []
    def bank():
        x, y, dx, dy = (rng.randrange(100, 50000) for _ in range(4))
        line = tuple((x+s*dx, y+s*dy, 1) for s in sorted(rng.sample(range(40), 4)))
        lines.append(line)
        marks.update(line)
        return line
    left = [bank() for _ in range(3)]
    right = [bank() for _ in range(4)]
    def connector(i, p, k, q):
        line = [None]*4
        line[i], line[k] = p, q
        for h in sorted({0, 1, 2, 3}-{i, k}):
            w = rng.randrange(1000, 1000000)
            line[h] = integer_vector(tuple(w*x+y for x, y in zip(p, q)))
        lines.append(tuple(line))
        marks.update(line)
        return line
    def measured(base, i, j, k, middle, mate_j, mate_i):
        point = meet(base[i], base[j], mate_j, mate_i)
        beta = coefficient(base[i], base[j], base[k])
        triangle = coefficient(base[i], middle, mate_j)*coefficient(middle, base[j], mate_i)/beta
        assert triangle == -coefficient(base[i], base[j], point)/beta
        assert point not in base
        return point
    hits = {line: [] for line in left+right}
    missing = []
    for e, f in product(left, right):
        root = connector(0, e[0], 2, f[2])
        second = connector(1, e[1], 2, f[2])
        third = connector(0, e[0], 3, f[3])
        hits[e].append(measured(e, 0, 1, 2, f[2], root[1], second[0]))
        hits[f].append(measured(f, 2, 3, 0, e[0], root[3], third[2]))
        missing.append((e[1], f[3]))
    assert len(marks) == 100
    pts = sorted(marks)
    rich = {frozenset(pts[i] for i in ids) for ids in rich_lines(pts)}
    assert rich == {frozenset(line) for line in lines}
    assert all(not any(p in line and q in line for line in rich) for p, q in missing)
    assert all(len(v) == len(set(v)) for v in hits.values())
    # Independently count every secant by its endpoints; a line of size r occurs r choose 2 times.
    pairs = Counter(primitive(cross(p, q)) for p, q in combinations(pts, 2))
    assert Counter(pairs.values()) == {1: comb(100, 2)-6*43, 6: 43}
    return dict(marks=len(marks), actual_four_lines=len(rich), ordinary_secants=Counter(pairs.values())[1],
                shared_partners=len(right), left_bases=len(left), reciprocal_pairs=len(left)*len(right),
                measured_distinct_per_left=4, measured_distinct_per_right=3,
                missing_sixth_cross_edges=len(missing), cap=4)


if __name__ == "__main__":
    print(json.dumps(dict(skew_link=skew_witnesses(), common_link=compatible_witnesses(),
                          reciprocal_array=reciprocal_array()), indent=2))
