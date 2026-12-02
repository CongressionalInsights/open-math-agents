"""Exact rational tests of row transitions and integer relations on real cubic curves."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, lcm


def area(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def integral_row_basis(rows, width):
    # Swaps and integer multiples of another row preserve the entire
    # integer lattice. Distinct leading columns make the final basis free.
    work = [list(row) for row in rows]
    rank = 0
    pivots = []
    for column in range(width):
        nonzero = next((i for i in range(rank, len(work)) if work[i][column]), None)
        if nonzero is None:
            continue
        work[rank], work[nonzero] = work[nonzero], work[rank]
        for i in range(rank+1, len(work)):
            while work[i][column]:
                quotient = work[rank][column] // work[i][column]
                remainder = [x - quotient*y for x, y in zip(work[rank], work[i])]
                work[rank], work[i] = work[i], remainder
        if work[rank][column] < 0:
            work[rank] = [-x for x in work[rank]]
        pivots.append((column, tuple(work[rank])))
        rank += 1
    assert not any(any(row) for row in work[rank:])
    return pivots


def output_order_counts(triples):
    """Count orders of ordered output differences; None denotes infinite order."""
    triples = list(triples)
    if not triples:
        return Counter()
    columns = [{mark: None for mark in role} for role in zip(*triples)]
    width = 0
    for role in columns:
        for mark in role:
            role[mark] = width
            width += 1
    relations = []
    for first, second, third in triples:
        row = [0]*width
        row[columns[0][first]] = row[columns[1][second]] = 1
        row[columns[2][third]] = -1
        relations.append(row)
    basis = integral_row_basis(relations, width)
    counts = Counter()
    for x, y in product(columns[2].values(), repeat=2):
        remainder = [0]*width
        remainder[x] += 1
        remainder[y] -= 1
        order = 1
        for column, row in basis:
            if remainder[column]:
                coefficient = Fraction(remainder[column], row[column])
                order = lcm(order, coefficient.denominator)
                remainder = [a-coefficient*b for a, b in zip(remainder, row)]
        counts[None if any(remainder) else order] += 1
    return counts


def normalized(entries):
    entries = [Fraction(x) for x in entries]
    scale = lcm(*(x.denominator for x in entries))
    integers = [int(x * scale) for x in entries]
    divisor = gcd(*integers)
    assert divisor
    if next(x for x in integers if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in integers)


def product_matrix(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return normalized((a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h))


def triple_chart(points):
    x, y, z = points
    assert len({x, y, z}) == 3
    # Send x, y, z to 0, 1, infinity in that order.
    return normalized((y-z, -x*(y-z), y-x, -z*(y-x)))


def fit(starts, ends):
    a, b, c, d = triple_chart(ends)
    return product_matrix((d, -b, -c, a), triple_chart(starts))


def homogeneous_value(matrix, x):
    a, b, c, d = matrix
    return (a*x + b, c*x + d)


def matches(matrix, x, y):
    top, bottom = homogeneous_value(matrix, x)
    return top == y*bottom


def increasing(matrix):
    a, b, c, d = matrix
    return a*d - b*c > 0


def hyperbolic(matrix):
    a, b, c, d = matrix
    return increasing(matrix) and (a+d)**2 > 4*(a*d - b*c)


def cusp(m=21):
    for shift in range(1, m):
        starts = [-(17*m + j) for j in range(m)]
        ends = [x - shift for x in starts]
        for i, (x, y) in enumerate(zip(starts, ends)):
            p, q = 5*m, 12*m + i
            assert area((p, p**3), (q, q**3), (x, x**3)) == 0
            assert area((p+shift, (p+shift)**3), (q, q**3), (y, y**3)) == 0
        matrix = fit(starts[:3], ends[:3])
        assert matrix == (1, -shift, 0, 1)
        assert all(matches(matrix, x, y) for x, y in zip(starts, ends))
        assert not hyperbolic(matrix)
    print(f"Real cusp: {m-1} row changes, all genuine translations on {m} columns each.")


# A smooth Weierstrass cubic y^2 = x^3 + A*x^2 + B*x + C.
A, B, C = 1233, 197120, 3211264


def add(p, q, quadratic=A, linear=B):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    if x == u and v == -y:
        return None
    slope = (3*x*x + 2*quadratic*x + linear)/(2*y) if p == q else (v-y)/(u-x)
    s = slope**2 - quadratic - x - u
    return s, slope*(x-s) - y


def negative(p):
    return (p[0], -p[1]) if p is not None else None


def real_elliptic():
    assert A*A*B*B - 4*B**3 - 4*A**3*C - 27*C*C + 18*A*B*C != 0
    h = (Fraction(0), Fraction(-1792))
    a = (Fraction(-560), Fraction(10192))
    subgroup = [None]
    for _ in range(6):
        subgroup.append(add(subgroup[-1], h))
    assert len(set(subgroup)) == 7 and add(subgroup[-1], h) is None
    b = add(a, a)
    rows = [add(a, t) for t in subgroup]
    cols = [add(b, t) for t in subgroup]
    outputs = [negative(add(add(a, b), t)) for t in subgroup]
    points = rows + cols + outputs
    assert len(set(points)) == 21 and None not in points
    assert all(y*y == x**3 + A*x*x + B*x + C for x, y in points)
    seen = {frozenset(s for s in points if area(p, q, s) == 0)
            for p, q in combinations(points, 2)}
    triples_found = {line for line in seen if len(line) >= 3}
    selected = {frozenset((rows[i], cols[j], outputs[(i+j) % 7]))
                for i, j in product(range(7), repeat=2)}
    assert len(selected) == 49 and selected == triples_found
    assert max(map(len, seen)) == 3
    print("Smooth real cubic: 21 rational marks, 49 selected triple lines, global line cap 3.")
    observed = [(p, z, x) for p, z, x in product(rows, cols, outputs) if area(p, z, x) == 0]
    assert output_order_counts(observed) == {1: 7, 7: 42}
    print("Integer relations from those 49 physical lines: 7 diagonal pairs of order 1, "
          "42 different-output pairs of order 7.")

    xs = [p[0] for p in outputs]
    assert len(set(xs)) == 7
    indices = range(7)
    triples = list(combinations(indices, 3))
    candidates = {}
    for shift in range(1, 7):
        maps = {}
        for triangle in triples:
            starts = [xs[i] for i in triangle]
            ends = [xs[(i+shift) % 7] for i in triangle]
            matrix = fit(starts, ends)
            where = frozenset(i for i in indices if matches(matrix, xs[i], xs[(i+shift) % 7]))
            assert where == frozenset(triangle)
            maps[matrix] = where
        assert len(maps) == comb(7, 3)
        candidates[shift] = maps
    # A different root changes column indices by a cyclic shift and preserves the tests.
    print(f"Physical x coordinate: every one of {7*6*comb(7, 4)} four-column tests fails "
          "over the 42 ordered row pairs; every three-column interpolant fits exactly three starts.")

    peak = 0
    for shift, other in product(range(1, 7), repeat=2):
        if shift == other:
            continue
        for where in candidates[shift].values():
            for there in candidates[other].values():
                count = sum((i+other) % 7 in where and (i+shift) % 7 in there
                            for i in where & there)
                peak = max(peak, count)
    assert peak <= 2
    print(f"All genuine physical shifts commute at all seven starts. "
          f"Maximum fully witnessed starts of a diamond for two distinct fitted shifts: {peak}.")

    example = None
    for t, where in candidates[1].items():
        if not hyperbolic(t):
            continue
        for g, there in candidates[2].items():
            if where != there or not increasing(g):
                continue
            tg, gt = product_matrix(t, g), product_matrix(g, t)
            if tg != gt:
                common = [i for i, x in enumerate(xs)
                          if normalized(homogeneous_value(tg, x)) == normalized(homogeneous_value(gt, x))]
                example = sorted(where), common
                break
        if example:
            break
    assert example is not None and len(example[1]) <= 2
    print(f"The +1 and +2 interpolants on starts {example[0]} preserve projective orientation. "
          f"The first is hyperbolic. The two composites agree on {example[1]}.")

    def centered(i):
        return (i + 3) % 7 - 3

    retained = sum(centered(i) + centered(j) == centered(i+j) for i, j in product(indices, repeat=2))
    assert retained == 37
    for i, j in product(indices, repeat=2):
        assert negative(add(rows[i], cols[j])) == outputs[(i+j) % 7]
    collision_counts = [sum(a*i % 7 == a*j % 7 for i, j in product(indices, repeat=2)) for a in indices]
    assert collision_counts == [49] + [7]*6
    print(f"Cyclic labels: {retained} of 49 lines satisfy exact centered integer addition; "
          f"mean of {Fraction(sum(collision_counts), 7)} ordered output collisions per circle character.")


def monotone_smooth_table():
    m, scale = 6, 128
    constant = 2*scale**3 + 1
    generator = (Fraction(scale**2), Fraction(scale**3 + 1))
    multiples = [None, generator]
    for _ in range(3*m - 1):
        multiples.append(add(multiples[-1], generator, quadratic=0, linear=0))
    assert all(y > 0 and y*y == x**3 + constant for x, y in multiples[1:])
    assert all(multiples[k][0] > multiples[k+1][0] for k in range(1, 3*m))
    rows = range(1, m+1)
    cols = range(m+1, 2*m+1)
    outputs = {k: negative(multiples[k]) for k in range(m+2, 3*m+1)}
    marks = {multiples[k] for k in (*rows, *cols)} | set(outputs.values())
    assert len(marks) == 4*m - 1
    triples = []
    for i, j in product(rows, cols):
        assert area(multiples[i], multiples[j], outputs[i+j]) == 0
        triples.append((multiples[i], multiples[j], outputs[i+j]))
    assert output_order_counts(triples) == {1: 11, None: 110}
    for quartet in combinations(cols, 4):
        values = set()
        for i in rows:
            a, b, c, d = (outputs[i+j][0] for j in quartet)
            values.add((a-c)*(b-d)/((a-d)*(b-c)))
        assert len(values) == m
    count = m*(m-1)*comb(m, 4)
    print(f"Monotone smooth table: {len(marks)} rational marks, {m*m} actual triples, "
          f"one strictly ordered x chart. All {count} four-column comparisons fail.")
    print("Integer relations on the monotone table: all 110 different-output pairs have infinite order.")

    # Read the two partial row maps from collinear physical triples sharing a column.
    observed = {(p, z): x for p, z, x in triples}
    root = multiples[3]
    one_step = {observed[root, multiples[j]]: observed[multiples[4], multiples[j]] for j in cols}
    two_steps = {observed[root, multiples[j]]: observed[multiples[5], multiples[j]] for j in cols}
    for j in (7, 8, 9):
        start = observed[root, multiples[j]]
        left, right = one_step[start], two_steps[start]
        assert left == observed[root, multiples[j+1]]
        assert right == observed[root, multiples[j+2]]
        assert one_step[right] == two_steps[left]
        assert len({start, left, right, one_step[right]}) == 4
    print("Rows 3 to 4 and 3 to 5 commute on the actual marked starts in columns 7, 8 and 9; "
          "all four moves per start are witnessed by common columns.")


if __name__ == "__main__":
    cusp()
    real_elliptic()
    monotone_smooth_table()
