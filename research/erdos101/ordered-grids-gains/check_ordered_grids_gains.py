"""Rational checks for cubic pencils and mixed triangle gains."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "corridor-interpolation"))
from check_corridor_interpolation import (PRIME, POWERS, cross, cubic_kernel, cubic_row,
                                         dot, integer_vector, secants)


def cusp(t):
    return (t, t**3, 1)


def pencil(grid):
    """One line for each permutation of the three offsets. Parity gives the two fibers."""
    fibers = [[], []]
    for perm in permutations(range(3)):
        p, q, r = [grid[i][j] for i, j in enumerate(perm)]
        line = integer_vector(cross(p, q))
        assert dot(line, r) == 0
        parity = sum(perm[i] > perm[j] for i, j in combinations(range(3), 2)) % 2
        fibers[parity].append(line)
    assert len(set(fibers[0]+fibers[1])) == 6
    return fibers


def evaluate(lines, p):
    a, b, c = [dot(line, p) for line in lines]
    return a*b*c


def smooth(form):
    """Degree-four multiples of the three partials span every quartic monomial."""
    powers4 = [(i, j, 4-i-j) for i in range(5) for j in range(5-i)]
    powers2 = [(i, j, 2-i-j) for i in range(3) for j in range(3-i)]
    rows = []
    for coordinate, shift in product(range(3), powers2):
        row = [0]*15
        for c, powers in zip(form, POWERS):
            if powers[coordinate]:
                degree = tuple(powers[j]+shift[j]-(j == coordinate) for j in range(3))
                row[powers4.index(degree)] += c*powers[coordinate]
        rows.append(row)
    basis = {}
    for values in rows:
        row = [a % PRIME for a in values]
        for i, old in sorted(basis.items()):
            if row[i]:
                k = row[i]
                row = [(a-k*b) % PRIME for a, b in zip(row, old)]
        i = next((i for i, a in enumerate(row) if a), None)
        if i is not None:
            inv = pow(row[i], -1, PRIME)
            basis[i] = [a*inv % PRIME for a in row]
    return len(basis) == len(powers4)


def avoids(classes):
    for i, one in enumerate(classes):
        for p, q in combinations(one, 2):
            line = cross(p, q)
            for j, two in enumerate(classes):
                if i != j:
                    # Our rational representatives can have either sign.
                    signs = {1 if dot(line, r)*r[2] > 0 else
                             -1 if dot(line, r)*r[2] < 0 else 0 for r in two}
                    if len(signs) != 1 or 0 in signs:
                        return False
    return True


def sharp_grid():
    # A subset of a cuspidal cubic supplies the nine base points. Each outer
    # mark is independently displaced along its required triangle side.
    starts = [100, 300, -405]
    grid = [[cusp(s+t) for t in (0, 1, 4)] for s in starts]
    extras = []
    for i, s in enumerate(starts):
        old = cusp(s+5)
        towards = grid[(i+1) % 3][0]
        t = F(i+1, 104729)
        extras.append(integer_vector(tuple(x+t*(y-x) for x, y in zip(old, towards))))
        assert dot(cross(grid[(i+1) % 3][0], grid[(i+2) % 3][0]), extras[-1]) == 0
    fibers = pencil(grid)
    parameters = [integer_vector(tuple(evaluate(lines, pt) for lines in fibers)) for pt in extras]
    assert len(set(parameters)) == 3
    classes = [row+[pt] for row, pt in zip(grid, extras)]
    assert avoids(classes)
    marks = [v for row in classes for v in row]
    counts = Counter(map(len, secants(marks).values()))
    assert max(counts) == 3 and counts[3] == 9
    base = [v for row in grid for v in row]
    rows = [cubic_row(v) for v in base]
    assert all(cubic_kernel([rows[i] for i in subset])[0] == 8
               for subset in combinations(range(9), 8))
    assert all(cubic_kernel([cubic_row(v) for v in group])[0] == 10 for group in combinations(marks, 11))
    for extra in extras:
        rank, form = cubic_kernel(rows+[cubic_row(extra)], modular=False)
        assert rank == 9 and smooth(form)
        assert sum(dot(form, cubic_row(v)) == 0 for v in marks) == 10
    return dict(marks=len(marks), true_triple_lines=counts[3], maximum_collinear=3,
                mutually_avoiding=True, distinct_extra_parameters=3, smooth_ten_point_members=3,
                all_eleven_subsets_have_cubic_evaluation_rank_ten=True, maximum_cubic_support=10)


def cusp_table(m):
    # The two positive classes interleave on a single strictly convex arc.
    # Negative indices run in increasing abscissa as well.
    s = 100*m
    starts = (s, s+1, -2*s-1-2*(4*m-1))
    classes = [[cusp(starts[i]+2*j) for j in range(length)]
               for i, length in enumerate((2*m, 2*m, 4*m))]
    records = [(i, j, 4*m-1-i-j) for i, j in product(range(2*m), repeat=2)]
    assert not avoids(classes)
    for arc in (classes[0]+classes[1], classes[2]):
        for t, _, _ in arc:
            sides = {1 if y-3*t*t*x+2*t**3 > 0 else -1 if y-3*t*t*x+2*t**3 < 0 else 0
                     for x, y, _ in arc if x != t}
            assert len(sides) == 1 and 0 not in sides
    marks = [p for part in classes for p in part]
    lines = secants(marks)
    assert max(map(len, lines.values())) == 3
    assert sum(len(v) == 3 for v in lines.values()) == len(records)
    return classes, records


def matched_grids(classes, records, m):
    table = set(records)
    coarse = [(i, j, k) for i, j, k in product(range(m), range(m), range(2*m))
              if all(tuple(2*s+(h == which) for h, s in enumerate((i, j, k))) in table
                     for which in range(3))]
    assert len(coarse) == m*m
    z_for = {(i, j): k for i, j, k in coarse}
    y_for = {(i, k): j for i, j, k in coarse}
    x_for = {(j, k): i for i, j, k in coarse}
    keys, all_grids = set(), []
    for i, j, k in product(range(m), range(m), range(2*m)):
        if (i, j) not in z_for or (j, k) not in x_for or (i, k) not in y_for or z_for[i, j] == k:
            continue
        primary = i, j, k
        other = x_for[j, k], y_for[i, k], z_for[i, j]
        labels = [[2*v, 2*v+1, 2*w] for v, w in zip(primary, other)]
        assert all(tuple(labels[h][j] for h, j in enumerate(perm)) in table for perm in permutations(range(3)))
        grid = [[classes[h][p] for p in row] for h, row in enumerate(labels)]
        pencil(grid)
        key = tuple(tuple(sorted(row)) for row in labels)
        assert key not in keys
        keys.add(key)
        all_grids.append({p for row in grid for p in row})
    chosen, used = [], set()
    for grid in all_grids:
        if not grid & used:
            chosen.append(grid)
            used.update(grid)
    loads = {}
    for size in (2, 3, 4):
        occupied = defaultdict(set)
        for e in records:
            for h in range(3):
                occupied[h, e[h]].add(tuple(e[j]//size for j in range(3) if j != h))
        loads[size] = sum(map(len, occupied.values()))
    return dict(original_marks=sum(map(len, classes)), observed_triples=len(records),
                convex_classes_covering_all_marks=2, tagged_classes_mutually_avoiding=False,
                total_vertex_appearances_at_block_sizes=loads,
                oriented_pair_matchings=[m, m, 2*m], corners=len(coarse),
                distinct_nine_mark_grids=len(keys), greedy_disjoint_grids=len(chosen))


def gain_trials(classes, records):
    # Coefficients of a*X+b*Y-Z=0. All original representatives have z=1.
    xy, yz, xz = {}, {}, {}
    for i, j, k in records:
        p, q, r = classes[0][i], classes[1][j], classes[2][k]
        a = F(r[0]-q[0], p[0]-q[0])
        b = 1-a
        assert a and b and all(a*v+b*w == u for v, w, u in zip(p, q, r))
        xy[i, j], yz[j, k], xz[i, k] = b/a, -1/b, -1/a
    gains = {(i, j, k): d*yz[j, k]/xz[i, k] for (i, j), d in xy.items()
             for k in range(len(classes[2])) if (i, k) in xz and (j, k) in yz}
    histogram = Counter(gains.values())
    assert all(gains[e] == 1 for e in records)
    # Recalculate all gains independently after a nonconstant vertex rescaling.
    weights = [[F((2+h)*(i+1)+1) for i in range(len(row))] for h, row in enumerate(classes)]
    for (i, j, k), value in gains.items():
        x, y, z = weights[0][i], weights[1][j], weights[2][k]
        assert (xy[i, j]*x/y)*(yz[j, k]*y/z)/(xz[i, k]*x/z) == value
    menu = {value for value, _ in histogram.most_common(3)}
    escaped = sum(count for value, count in histogram.items() if value not in menu)
    left = {i: (F(i+3, i+1), -F(i+3, i+1)) for i in range(len(classes[0]))}
    right_bins = defaultdict(Counter)
    for (i, j, k), gain in gains.items():
        right_bins[k][gain/left[i][0]] += 1
    right = {k: {v for v, _ in counts.most_common(3)} for k, counts in right_bins.items()}
    # Plant the three decompositions from the first anchored trial in these
    # finite menus as well, so the absorption check exercises both outcomes.
    def split(i, k, value):
        return next(((u, value/u) for u in left[i] if value/u in right[k]), None)
    trials = bad = endpoint_bad = 0
    signatures = defaultdict(Counter)
    for c in range(len(classes[2])):
        sub = [e for e in records if (e[0], e[1], c) in gains]
        qr = {(j, k) for _, j, k in sub}
        aq = {(i, j) for i, j, _ in sub}
        ar = {(i, k) for i, _, k in sub}
        for p, q, r in sub:
            if r == c:
                continue
            for a in range(len(classes[0])):
                if a == p or (a, q) not in aq or (a, r) not in ar or (q, r) not in qr:
                    continue
                t1, t2, t3 = gains[p, q, c], gains[a, q, r], gains[a, q, c]
                s1, s2 = t1, t1*t2/t3
                h_p, h_q, h_r = 1/xz[p, c], 1/yz[q, c], xz[a, r]/xz[a, c]
                assert all(h_p*x+s1*h_q*y+s2*h_r*z == 0
                           for x, y, z in zip(classes[0][p], classes[1][q], classes[2][r]))
                if not trials:
                    right[c].update((t1/left[p][0], t3/left[a][0]))
                    right[r].add(t2/left[a][0])
                one, two, three = split(p, c, t1), split(a, r, t2), split(a, c, t3)
                if one and two and three:
                    up, wc = one
                    ua, wr = two
                    va, vc = three
                    assert all(h_p*x/up+wc*h_q*y+(wc*ua/(va*vc))*wr*h_r*z == 0
                               for x, y, z in zip(classes[0][p], classes[1][q], classes[2][r]))
                else:
                    endpoint_bad += 1
                trials += 1
                bad += any(t not in menu for t in (t1, t2, t3))
                signatures[a, c][s1, s2] += 1
    assert 0 < bad <= 3*max(map(len, classes))*escaped and sum(v.total() for v in signatures.values()) == trials
    endpoint_escaped = sum(split(i, k, t) is None for (i, j, k), t in gains.items())
    assert 0 < endpoint_bad < trials and endpoint_bad <= 3*max(map(len, classes))*endpoint_escaped
    return dict(actual_records=len(records), shadow_triangles=len(gains),
                endpoint_list_sizes=[max(map(len, left.values())), max(map(len, right.values()))],
                shadows_outside_endpoint_products=endpoint_escaped,
                anchored_trials_inside_endpoint_products=trials-endpoint_bad,
                distinct_mixed_gains=len(histogram), largest_bin=max(histogram.values()),
                outside_three_largest_bins=escaped, anchored_trials=trials,
                anchored_trials_using_an_outside_gain=bad, anchors_tested=len(signatures),
                all_scaled_vector_equations_verified=True, invariant_under_vertex_rescaling=True)


def four_station_gains():
    # In each factor the three lines form a loose triangle at the non-omitted
    # stations. Take one line from each factor and one common station height.
    factors = []
    for omitted in range(4):
        i, j, k = [v for v in range(4) if v != omitted]
        scale = F(k-i, k-j)
        factors.append([[F(0), F(h-i), scale*(h-j)] for h in range(4)])
    wx = (19483, -71317, 51257, 239389)
    wy = (-192749, 37397, 87181, 151217)
    roles = [set() for _ in range(4)]
    edges = set()
    for choices in product(range(3), repeat=4):
        edge = []
        for h in range(4):
            coords = [factors[j][h][v] for j, v in enumerate(choices)]
            point = (10**8*h+dot(wx, coords), dot(wy, coords), F(1))
            roles[h].add(point)
            edge.append(point)
        edges.add(tuple(edge))
    assert len(edges) == 81 and all(len(role) == 24 for role in roles)
    marks = sorted(set.union(*roles))
    verified_lines = [v for v in secants([integer_vector(p) for p in marks]).values() if len(v) >= 4]
    assert max(map(len, verified_lines)) == 4
    complete = {tuple(sorted(marks[i] for i in v)) for v in verified_lines}
    assert edges <= complete
    crossings = {}
    for omitted in range(4):
        x, y, z = [i for i in range(4) if i != omitted]
        triples = [(e[x], e[y], e[z]) for e in complete]
        d, a, b = {}, {}, {}
        for p, q, r in triples:
            s = (r[0]-q[0])/(p[0]-q[0])
            a[p, r], b[q, r], d[p, q] = s, 1-s, (1-s)/s
        gain = [a[p, r]*d[p, q]/b[q, r] for p, q in d for r in roles[z]
                if (p, r) in a and (q, r) in b]
        assert len(gain) > len(triples) and set(gain) == {1}
        crossings[omitted] = len(gain)-len(triples)
    return dict(marks=len(marks), complete_lines=len(complete), designated_carriers=len(edges),
                maximum_collinear=4, nonrecord_shadows_by_omitted_role=crossings,
                single_gain_on_every_projection=1)


if __name__ == '__main__':
    m = 6
    classes, records = cusp_table(m)
    print(json.dumps(dict(pencil=sharp_grid(), matched_corners=matched_grids(classes, records, m),
                          gain_comparisons=gain_trials(classes, records), four_stations=four_station_gains()), indent=2, sort_keys=True))
