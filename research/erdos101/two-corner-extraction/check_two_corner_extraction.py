"""Exact arithmetic for local rank selections, rich homologies and the quartic field control."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "dense-tensor-paths"))
from check_dense_tensor_paths import cross, dot, dyad, primitive, rank_mod


def sum_vectors(p, q, a, b):
    return tuple(a * x + b * y for x, y in zip(p, q))


def matpoint(matrix, p):
    return tuple(dot(row, p) for row in matrix)


def affine_triples(points):
    """Enumerate each actual triple once and reject four on a line."""
    triples = []
    for i, (x, y, _) in enumerate(points):
        by_direction = {}
        for j in range(i + 1, len(points)):
            a, b = points[j][0] - x, points[j][1] - y
            g = gcd(a, b) * (1 if a > 0 or (a == 0 and b > 0) else -1)
            key = a // g, b // g
            if key in by_direction:
                k = by_direction[key]
                assert k is not None
                triples.append((i, k, j))
                by_direction[key] = None
            else:
                by_direction[key] = j
    return triples


def rows_for(points, triples):
    rows = defaultdict(list)
    for a, b, c in triples:
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            rows[i].append((dyad(points[j], points[k]), j, k))
    return rows


def row_rank(row):
    return rank_mod([d for d, _, _ in row])


def rational_rank(vectors):
    basis = {}
    for v in vectors:
        work = list(map(Fraction, v))
        for i, row in sorted(basis.items()):
            coeff = work[i]
            work = [a - coeff * b for a, b in zip(work, row)]
        if any(work):
            pivot = next(i for i, a in enumerate(work) if a)
            basis[pivot] = [a / work[pivot] for a in work]
    return len(basis)


def homology_controls():
    def reflection(center, axis):
        scale = dot(center, axis)
        assert scale
        return tuple(
            tuple(Fraction(i == j) - Fraction(2 * center[i] * axis[j], scale) for j in range(3))
            for i in range(3)
        )

    def compose(left, right):
        return tuple(tuple(dot(row, col) for col in zip(*right)) for row in left)

    identity = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))
    s, t = (1, 0, 1), (0, 1, 1)
    baseline = cross(s, t)
    cases = {
        "one_axis": ((0, 0, 1), (0, 0, 1), 1, False),
        "commuting": ((0, -1, 1), (-1, 0, 1), 2, True),
        "ordinary": ((1, 2, 1), (1, -3, 2), 2, False),
    }
    result = {}
    for name, (first, second, expected_rank, commutes) in cases.items():
        a, b = reflection(s, first), reflection(t, second)
        assert compose(a, a) == compose(b, b) == identity
        g = compose(b, a)
        assert all(dot(baseline, matpoint(g, x)) == 0 for x in (s, t))
        rank = rational_rank(
            [[v - delta for v, delta in zip(row, unit)] for row, unit in zip(g, identity)]
        )
        assert rank == expected_rank
        assert (compose(a, b) == g) == (compose(g, g) == identity) == commutes
        result[name] = {"rank_of_product_minus_identity": rank, "commutes": commutes}
    return result


def horizon_candidates(a, b, c):
    """All six horizon points giving unordered affine division 1:2 on this triple."""
    out = set()
    for x, y, z in permutations((a, b, c)):
        xy = cross(x, y)
        i = next(i for i, v in enumerate(xy) if v)
        u, v = cross(z, y)[i], cross(x, z)[i]
        # z is proportional to u*x+v*y. Taking x closer to z gives this horizon.
        out.add(primitive(sum_vectors(x, y, u, -2 * v)))
    assert len(out) == 6
    return out


def cubic_triples(m):
    return [
        (i, j, -i - j) for i in range(-m, m + 1) for j in range(i + 1, m + 1) if j < -i - j <= m
    ]


def grid_star_packing(grid, triples):
    rows = rows_for(grid, triples)
    unused = set(rows)
    stars = []
    while unused:
        options = []
        for p in sorted(unused):
            selected, dyads = [], []
            available = [(w, j, k) for w, j, k in rows[p] if j in unused and k in unused]
            if len(available) < 6:
                continue
            for w, j, k in available:
                if rank_mod(dyads + [w]) > len(dyads):
                    dyads.append(w)
                    selected.extend((j, k))
                    if len(dyads) == 6:
                        break
            if len(dyads) == 6:
                used = frozenset([p] + selected)
                assert len(used) == 13
                options.append((sum(len(rows[q]) for q in used), p, used))
        if not options:
            break
        _, _, star = min(options, key=lambda t: t[:2])
        unused.difference_update(star)
        stars.append(star)
    assert len(set().union(*stars)) == 13 * len(stars)
    return len(stars)


def real_product():
    axes = [(4729, 8377), (11287, -3499), (7873, 15413), (-8269, 6569), (15643, 2789)]
    grid = [
        (sum(t * x for t, (x, y) in zip(d, axes)), sum(t * y for t, (x, y) in zip(d, axes)), 1)
        for d in product((0, 1, 3), repeat=5)
    ]
    grid_lines = affine_triples(grid)
    assert len(set(grid)) == 243 and len(grid_lines) == 781
    packing = grid_star_packing(grid, grid_lines)
    points = [
        (t + 1019 * x + 1031 * y, t**3 - 1049 * x + 1061 * y, 1)
        for t in range(-3, 4)
        for x, y, _ in grid
    ]
    triples = affine_triples(points)
    assert len(triples) == 6682 and len(set(points)) == len(points) == 1701
    # Conceal the original affine horizon. The recovery uses projective points and true triples.
    frame = ((2, 1, 5), (3, -1, 7), (1, 4, 11))
    assert dot(frame[0], cross(frame[1], frame[2])) != 0
    hidden = [primitive(matpoint(frame, p)) for p in points]
    choices = [horizon_candidates(*(hidden[i] for i in e)) for e in triples]
    votes = Counter(h for options in choices for h in options)
    ordered = sorted(votes, key=lambda h: (-votes[h], h))
    top_frequency = votes[ordered[0]]
    top = [h for h in ordered if votes[h] == top_frequency]
    assert len(top) >= 2
    axis = primitive(cross(top[0], top[1]))
    assert all(dot(axis, h) == 0 for h in top)
    original_axis = primitive(cross(matpoint(frame, (1, 0, 0)), matpoint(frame, (0, 1, 0))))
    assert axis == original_axis and all(dot(axis, p) for p in hidden)
    kept = [e for e, opts in zip(triples, choices) if all(dot(axis, h) for h in opts)]
    expected = {tuple((t + 3) * 243 + j for t in e) for j in range(243) for e in cubic_triples(3)}
    assert {tuple(sorted(t)) for t in kept} == expected
    original_ranks = Counter(row_rank(row) for row in rows_for(hidden, triples).values())
    repair_ranks = Counter(row_rank(row) for row in rows_for(hidden, kept).values())
    assert original_ranks == {6: 1701}
    assert sum(repair_ranks.values()) == 1701 and max(repair_ranks) <= 4
    assert repair_ranks == Counter(
        rational_rank([v for v, _, _ in row]) for row in rows_for(hidden, kept).values()
    )
    ratios = Counter()
    for e in triples:
        i, j, k = sorted(e, key=lambda i: points[i][0])
        a, b = points[j][0] - points[i][0], points[k][0] - points[j][0]
        if not a:
            i, j, k = sorted(e, key=lambda i: points[i][1])
            a, b = points[j][1] - points[i][1], points[k][1] - points[j][1]
        ratios[Fraction(min(a, b), max(a, b))] += 1
    ordered_ratios = ratios.most_common()
    assert ordered_ratios[0] == (Fraction(1, 2), len(triples) - len(kept))
    m = 30
    curve_lines = cubic_triples(m)
    curve = [(i, i**3, 1) for i in range(-m, m + 1)]
    clean = [
        e
        for e in curve_lines
        if sorted([e[1] - e[0], e[2] - e[1]])[1] != 2 * min(e[1] - e[0], e[2] - e[1])
    ]
    curve_rows = rows_for(curve, [tuple(x + m for x in e) for e in clean])
    assert len(curve_rows) == len(curve)
    assert all(rational_rank([v for v, _, _ in row]) == 4 for row in curve_rows.values())
    # At a clean cubic pivot, four other genuine rays span an unobserved target.
    good = [v for v, _, _ in curve_rows[m]]
    spanning = next(four for four in combinations(good[1:], 4) if rational_rank(four) == 4)
    assert rational_rank([*spanning, good[0]]) == 4
    # Two observed cubic corners, with the target held out and disjoint auxiliary marks.
    for base_triple in clean:
        target = tuple(x + m for x in base_triple)
        used = set(target)
        witnesses = []
        for j in range(2):
            center = target[j]
            wanted = dyad(curve[target[(j + 1) % 3]], curve[target[(j + 2) % 3]])
            independent = []
            rays = []
            for vector, left, right in curve_rows[center]:
                if left in used or right in used:
                    continue
                if rational_rank(independent + [vector]) == len(independent):
                    continue
                independent.append(vector)
                rays.append((left - m, right - m))
                used.update((left, right))
                if len(independent) == 4:
                    break
            if len(independent) == 4 and rational_rank(independent + [wanted]) == 4:
                witnesses.append(rays)
        if len(witnesses) == 2:
            break
    assert len(witnesses) == 2 and len(used) == 19
    # A zero determinant on a different observed star can be a false positive.
    six = []
    for v, _, _ in rows_for(grid, grid_lines)[0]:
        if rational_rank([*six, v]) > len(six):
            six.append(v)
    assert len(six) == 6
    training = [*six[:4], six[0]]
    assert rational_rank(training) == 4 < rational_rank([*training, six[5]]) == 5
    # In an independent six-cell row, a four-sample span contains the target
    # exactly when a draw equals that target. Count all tuples with replacement.
    checks = sum(
        rank_mod([*(six[i] for i in choices), six[5]]) == len(set(choices))
        for choices in product(range(6), repeat=4)
    )
    assert checks == 6**4 - 5**4
    assert len(curve_lines) - len(clean) == 2 * (m // 5)
    return dict(
        marks=len(points),
        true_triples=len(triples),
        cap=3,
        full_rank_six_marks=1701,
        most_frequent_division="1:2",
        removed=len(triples) - len(kept),
        retained=len(kept),
        second_largest_ratio_count=ordered_ratios[1][1],
        projective_top_votes=top_frequency,
        top_horizon_points=len(top),
        recovered_axis=axis,
        retained_rank_histogram=dict(repair_ranks),
        disjoint_full_rank_stars_per_grid=packing,
        min_induced_vertex_deletions=7 * packing,
        m30_product_marks=(2 * m + 1) * 243,
        m30_retained=243 * len(clean),
        m30_removed=781 * (2 * m + 1 + 2 * (m // 5)) + 243 * 2 * (m // 5),
        m30_all_retained_full_rows_rank=4,
        four_distinct_other_rays_span_target=True,
        disjoint_two_corner_target=base_triple,
        four_ray_witnesses=witnesses,
        deficient_five_samples_rank=4,
        after_adding_unspanned_target=5,
        sampled_target_hits_on_six_independent_cells=checks,
        sample_tuples=6**4,
    )


def common_quadratic_bases():
    def matrix(a, b, k):
        return ((a, k - a * b), (1, -b))

    def multiply(left, right):
        return tuple(tuple(dot(row, column) for column in zip(*right)) for row in left)

    def inverse(m):
        (a, b), (c, d) = m
        return ((d, -b), (-c, a))

    def mobius(m, x):
        return Fraction(dot(m[0], (x, 1)), dot(m[1], (x, 1)))

    def image(m, x, y):
        return mobius(m, y), mobius(inverse(m), x)

    first = matrix(3, -2, 5)
    second = matrix(-4, 7, 3)
    g = multiply(second, inverse(first))
    q = multiply(inverse(second), first)
    tested = 0
    for x, y in product(range(12, 18), range(20, 25)):
        u, v = image(first, x, y)
        assert (u, v) == (3 + Fraction(5, y + 2), -2 + Fraction(5, x - 3))
        assert image(first, u, v) == (x, y)
        assert image(second, u, v) == (mobius(g, x), mobius(q, y))
        tested += 1
    return {"centers": [[3, -2], [-4, 7]], "exact_compositions": tested}


def field_quartic(p):
    def inv(x):
        return pow(x % p, -1, p)

    curve = [(x, pow(x, 4, p), 1) for x in range(p)]
    lines = defaultdict(set)
    for i, j in combinations(range(p), 2):
        slope = (curve[j][1] - curve[i][1]) * inv(j - i) % p
        lines[slope, (curve[i][1] - slope * i) % p].update((i, j))
    full = [tuple(sorted(row)) for row in lines.values() if len(row) == 4]
    assert full and max(map(len, lines.values())) == 4
    observed = defaultdict(dict)
    for line in full:
        for s in line:
            for b, c in combinations([x for x in line if x != s], 2):
                t, u = (b + c) % p, b * c % p
                assert u == (t * t + s * t + s * s) % p and t not in observed[s]
                v = tuple(x % p for x in dyad(curve[b], curve[c]))
                expected = (u, u * (t**3 - 3 * u * t), t, u**4, t**4 - 4 * u * t * t + 2 * u * u, 1)
                assert v == tuple(x % p for x in expected)
                observed[s][t] = v
    # Independent count of true quadruple lines using the quadratic discriminant.
    square_roots = defaultdict(list)
    for x in range(p):
        square_roots[x * x % p].append(x)
    count = 0
    for s in range(p):
        allowed = set()
        for t in range(p):
            roots = square_roots[(-3 * t * t - 4 * s * t - 4 * s * s) % p]
            if len(roots) != 2:
                continue
            r = roots[0]
            b, c = (t + r) * inv(2) % p, (t - r) * inv(2) % p
            d = (-s - t) % p
            if len({s, b, c, d}) == 4:
                allowed.add(t)
        assert allowed == set(observed[s])
        count += len(allowed)
    assert count == 12 * len(full)
    return dict(
        prime=p,
        marks=p,
        four_lines=len(full),
        counted_corners=count,
        max_rows_at_one_mark=max(map(len, observed.values())),
        max_fit_bound=8,
    )


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                real_product=real_product(),
                homologies=homology_controls(),
                common_auxiliary_bases=common_quadratic_bases(),
                finite_quartics=[field_quartic(p) for p in (101, 211)],
            ),
            indent=2,
        )
    )
