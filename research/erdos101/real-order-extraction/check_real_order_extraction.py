"""Exact checks for angular selection on two cubic factors and split four-point lines."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "dense-tensor-paths"))
from check_dense_tensor_paths import cross, dot, dyad, primitive, rank_mod


def packets(halfwidth, denominator):
    indices = [g * denominator + i for g in (-1, 0, 1) for i in range(-halfwidth, halfwidth + 1)]
    points = [(denominator**3, t * denominator**2, t**3) for t in indices]
    roles = [c for c in (0, 2, 1) for _ in range(2 * halfwidth + 1)]
    all_triples = [
        e for e in combinations(range(len(indices)), 3) if sum(indices[i] for i in e) == 0
    ]
    rainbow = [e for e in all_triples if len({roles[i] for i in e}) == 3]
    assert len(rainbow) == 3 * halfwidth**2 + 3 * halfwidth + 1
    return points, roles, all_triples, rainbow


def tensor(x, y):
    return tuple(a * b for a in x for b in y)


def guides():
    minus, plus = (1, -1, 0), (1, 1, 0)
    mm, pp = tensor(minus, minus), tensor(plus, plus)
    mp, pm = tensor(minus, plus), tensor(plus, minus)
    rng = Random(20539)
    scale = 1000000
    return (
        tuple(scale * (x - y) + rng.randint(-100, 100) for x, y in zip(mm, pp)),
        tuple(scale * (x + y - z) + rng.randint(-100, 100) for x, y, z in zip(mp, pm, pp)),
        tuple(rng.randint(-scale, scale) for _ in range(9)),
    )


def window(p):
    x, y, _ = p
    hits = [8 * abs(y) < abs(x), 8 * abs(x) < abs(y), 8 * abs(x - y) < abs(x)]
    assert sum(hits) == 1
    return hits.index(True)


def all_lines(points):
    """Nonzero separation modulo this prime certifies distinct lines over the rationals."""
    prime = 2**61 - 1
    xy = [(x * pow(z, -1, prime) % prime, y * pow(z, -1, prime) % prime) for x, y, z in points]
    assert len(set(xy)) == len(points)
    records = set()
    for i, (x, y) in enumerate(xy):
        slopes = {}
        for j in range(i + 1, len(points)):
            dx = (xy[j][0] - x) % prime
            slope = (xy[j][1] - y) * pow(dx, -1, prime) % prime if dx else prime
            if slope in slopes:
                k = slopes[slope]
                assert k is not None
                assert dot(points[j], cross(points[i], points[k])) == 0
                records.add((i, k, j))
                slopes[slope] = None
            else:
                slopes[slope] = j
    return records


def corner_rows(points, triples):
    rows = defaultdict(list)
    for a, b, c in sorted(triples):
        for s, u, v in ((a, b, c), (b, c, a), (c, a, b)):
            rows[s].append(dyad(points[u], points[v]))
    return rows


def contraction_tests(matrix, template, template_triples):
    # det M(ell) in the three coordinates of the chart horizon.
    determinant = Counter()
    for perm in permutations(range(3)):
        sign = (-1) ** sum(perm[i] > perm[j] for i, j in combinations(range(3), 2))
        for terms in product(range(3), repeat=3):
            coeff = sign
            for i, k in enumerate(terms):
                coeff *= matrix[k][3 * i + perm[i]]
            determinant[tuple(terms.count(k) for k in range(3))] += coeff
    degree_two = [(i, j, 2 - i - j) for i in range(3) for j in range(3 - i)]
    degree_four = [(i, j, 4 - i - j) for i in range(5) for j in range(5 - i)]
    macaulay = []
    for direction, power in product(range(3), degree_two):
        coeffs = Counter()
        for exp, coeff in determinant.items():
            if exp[direction]:
                key = tuple(exp[k] + power[k] - int(k == direction) for k in range(3))
                coeffs[key] += exp[direction] * coeff
        macaulay.append([coeffs[e] for e in degree_four])
    assert rank_mod(macaulay) == 15
    lines = [primitive(cross(template[e[0]], template[e[1]])) for e in template_triples]
    meets = {primitive(cross(first, second)) for first, second in combinations(lines, 2)}
    for h in meets:
        at_h = [tuple(dot(row[3 * i : 3 * i + 3], h) for i in range(3)) for row in matrix]
        assert dot(at_h[0], cross(at_h[1], at_h[2])) != 0
    return {"derivative_macaulay_rank": 15, "distinct_template_meets_checked": len(meets)}


def cubic_product():
    hu, hv = 7, 5
    u, cu, all_u, colored_u = packets(hu, 10**10)
    v, cv, all_v, colored_v = packets(hv, 2048)
    m = len(v)
    projection = guides()
    points = [primitive(tuple(dot(row, tensor(a, b)) for row in projection)) for a in u for b in v]
    colors = [window(p) for p in points]
    assert colors == [(a + b) % 3 for a in cu for b in cv]

    def large_fiber_records(records):
        return {tuple(i * m + j for i in triple) for j in range(m) for triple in records}

    def template_fiber_records(records):
        return {tuple(i * m + j for j in triple) for i in range(len(u)) for triple in records}

    observed = all_lines(points)
    assert observed == large_fiber_records(all_u) | template_fiber_records(all_v)
    selected = {e for e in observed if len({colors[i] for i in e}) == 3}
    big, thin = large_fiber_records(colored_u), template_fiber_records(colored_v)
    assert selected == big | thin
    br, tr = corner_rows(points, big), corner_rows(points, thin)
    assert len(br) == len(tr) == len(points)
    for i in br:
        assert rank_mod(br[i]) == rank_mod(tr[i]) == 4
        assert all(rank_mod(br[i] + tr[i][:j] + tr[i][j + 1 :]) == 6 for j in range(len(tr[i])))
    # Recover by second-pencil order and block counts, without supplying the factor IDs.
    values = [Fraction(x + 11 * y + 3 * z, 7 * x - 2 * y + z) for x, y, z in points]
    assert len(set(values)) == len(points)
    size = 2 * hu + 1
    bins = {
        i: order // size
        for order, i in enumerate(sorted(range(len(points)), key=values.__getitem__))
    }
    by_blocks = defaultdict(set)
    for e in selected:
        key = tuple(sorted(bins[i] for i in e))
        if len(set(key)) == 3:
            by_blocks[key].add(e)
    kept = set().union(*(es for es in by_blocks.values() if len(es) > size))
    assert kept == big
    assert sum(len(es) > size for es in by_blocks.values()) == len(v)
    return {
        "marks": len(points),
        "cap": 3,
        "true_triples": len(observed),
        "rainbow_triples": len(selected),
        "min_rainbow_degree": min(len(br[i]) + len(tr[i]) for i in br),
        "full_rank_six": len(br),
        "rank_six_after_any_one_template_ray_erased": True,
        "second_pencil_block_size": size,
        "heavy_block_triples": len(v),
        "kept": len(kept),
        "deleted": len(selected) - len(kept),
        "retained_rows_of_rank_four": len(br),
        **contraction_tests(projection, v, colored_v),
    }


def split_patterns(n):
    pairs = list(combinations(range(n), 2))
    orders = [{p: i for i, p in enumerate(order)} for order in permutations(range(n))]
    seen = set()
    for a in orders:
        for b in orders:
            mask = sum(
                1 << k for k, (i, j) in enumerate(pairs) if (a[i] - a[j]) * (b[i] - b[j]) > 0
            )
            seen.add(mask)
    missing = set(range(1 << len(pairs))) - seen
    if n == 5:
        cycles = {
            mask
            for mask in range(1 << len(pairs))
            if all(
                sum(1 for k, p in enumerate(pairs) if i in p and mask & (1 << k)) == 2
                for i in range(n)
            )
        }
        assert missing == cycles and len(cycles) == 12
    else:
        assert not missing
    return {"carriers": n, "realized_side_graphs": len(seen), "forbidden": len(missing)}


def pentagon():
    slopes = [0, 1, 3, 7, 16]
    pairs = list(combinations(range(5), 2))
    marks = [(-slopes[i] - slopes[j], -slopes[i] * slopes[j], 1) for i, j in pairs]
    lines = Counter(primitive(cross(a, b)) for a, b in combinations(marks, 2))
    assert Counter(lines.values()) == {1: 15, 6: 5}
    # Exhaust every strict affine dichotomy by sweeping projection order between its critical directions.
    cuts = set()
    critical = sorted(
        {Fraction(a[0] - b[0], b[1] - a[1]) for a, b in combinations(marks, 2) if a[1] != b[1]}
    )
    probes = [critical[0] - 1, critical[-1] + 1] + [
        (a + b) / 2 for a, b in zip(critical, critical[1:])
    ]
    for w in probes:
        order = sorted(range(10), key=lambda i: marks[i][0] + w * marks[i][1])
        for k in range(11):
            cuts.add(frozenset(order[:k]))
            cuts.add(frozenset(order[k:]))
    balanced = [s for s in cuts if all(sum(i in pairs[j] for j in s) == 2 for i in range(5))]
    assert not balanced
    return {"original_marks": len(marks), "four_point_lines": 5, "strict_balanced_separators": 0}


def optimal_band_hits(heights, tolerance):
    """Best nondecreasing integer predictor, found by prefix maxima in height rank."""
    count = len(heights)
    previous = [0] * count
    for target in heights:
        current = []
        best = 0
        for predicted in range(count):
            best = max(best, previous[predicted])
            current.append(best + int(abs(target - predicted) <= tolerance))
        previous = current
    return max(previous)


def tangent_cubic():
    size = 32
    denom = 100 * size**3
    coords = {Fraction(denom + i, denom) for i in range(1, size + 1)}
    coords.update(Fraction(-2 * denom - k, denom) for k in range(3, 2 * size))
    carriers = []
    for i, j in combinations(range(1, size + 1), 2):
        a, b = Fraction(denom + i, denom), Fraction(denom + j, denom)
        c = -a - b
        slope = a * a + a * b + b * b
        height = a * b * c
        assert all(x**3 == slope * x + height for x in (a, b, c))
        assert c in coords
        carriers.append((slope, height, i + j))
    carriers.sort()
    total = len(carriers)
    levels = {b: rank for rank, b in enumerate(sorted(b for _, b, _ in carriers))}
    assert len({a for a, _, _ in carriers}) == len(levels) == total
    heights = [levels[b] for _, b, _ in carriers]
    groups = Counter(k for _, _, k in carriers)
    errors = [abs(y - (total - 1 - i)) for i, y in enumerate(heights)]
    assert max(errors) == max(groups.values()) - 1
    assert optimal_band_hits(heights, 0) == max(groups.values())
    reversed_heights = [total - 1 - y for y in heights]
    assert optimal_band_hits(reversed_heights, 0) == len(groups)
    assert optimal_band_hits(reversed_heights, max(errors)) == total
    return {
        "marks": len(coords),
        "triple_lines": total,
        "sum_blocks": len(groups),
        "longest_increasing": max(groups.values()),
        "longest_decreasing": len(groups),
        "max_reverse_rank_error": max(errors),
        "reverse_predictions_passing": total,
    }


def station_control():
    h = 9
    stations = (-2, -1, 1, 2)
    carriers = list(product(range(-h, h + 1), repeat=2))
    points = {(x, a * x + b) for a, b in carriers for x in stations}
    balanced = 0
    regressions = 0
    for (a, b), (c, d) in combinations(carriers, 2):
        if a == c or b == d:
            continue
        x = Fraction(d - b, a - c)
        assert (x < 0) == ((a - c) * (b - d) > 0)
        regressions += 1
        balanced += int(-1 < x < 1)
    # Move the separator a little so that heights are distinct. Break slope ties consistently.
    ordered = sorted(carriers)
    height_keys = [a + 100 * h * b for a, b in ordered]
    levels = {v: i for i, v in enumerate(sorted(height_keys))}
    assert len(levels) == len(ordered)
    heights = [levels[v] for v in height_keys]
    each_bank = sum(x < 0 for x, y in points)
    assert each_bank == sum(x > 0 for x, y in points)
    near = {}
    for w in (1, 4, 9):
        increasing = optimal_band_hits(heights, w)
        decreasing = optimal_band_hits([len(heights) - 1 - y for y in heights], w)
        assert 2 * max(increasing, decreasing) ** 2 <= 9 * each_bank**2 * w
        near[str(w)] = {"increasing": increasing, "decreasing": decreasing}
    return {
        "marks": len(points),
        "carriers": len(carriers),
        "station_occupancies": [sum(x == s for x, y in points) for s in stations],
        "best_rank_predictors": near,
        "strict_comparisons": regressions,
        "transverse_middle_crossing_pairs": balanced,
    }


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "cubic_product": cubic_product(),
                "order_masks": [split_patterns(k) for k in range(2, 6)],
                "pentagon": pentagon(),
                "four_stations": station_control(),
                "tangent_cubic": tangent_cubic(),
            },
            indent=2,
        )
    )
