"""Exact elimination, directed real-root enclosures, and actual four-mark controls.

Requires SymPy for the independent elimination. All geometric enclosures and
all plane incidence tests use only integers and fractions.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod
from dataclasses import dataclass

import sympy as sp


def chord(anchor, start, end, level=100):
    return start**2 + start*end + end**2 + anchor*(start+end) + anchor**2 - level


def path_equation(first, middle, last, start, end):
    x, y = sp.symbols("x y")
    after_two = sp.resultant(chord(first, start, x), chord(middle, x, y), x)
    return sp.resultant(after_two, chord(last, y, end), y)


def elimination():
    t, d = sp.symbols("t d")
    forward = path_equation(2, 1, 3, t, d)
    reverse = path_equation(3, 1, 2, t, d)
    assert forward.xreplace({t: d, d: t}) == reverse
    assert sp.Poly(forward, t, d).total_degree() == 8
    assert sp.Poly(reverse, d).LC() == sp.Poly(forward, d).LC() == 1
    forward_at_four = sp.Poly(forward.subs(t, 4), d)
    reverse_at_four = sp.Poly(reverse.subs(t, 4), d)
    assert forward_at_four.gcd(reverse_at_four).is_one
    determinant = sp.resultant(forward_at_four.as_expr(), reverse_at_four.as_expr(), d)
    assert determinant % 101 == 11
    print("The two octics at start 4 are coprime over the rationals; their resultant is 11 modulo 101.")

    off_diagonal = sp.div(forward-reverse, d-t, d)
    assert off_diagonal[1] == 0
    assert sp.Poly(off_diagonal[0], t, d).total_degree() == 6
    subresultants = sp.subresultants(forward, off_diagonal[0], d)
    assert sp.degree(subresultants[-2], d) == 1
    resultant = sp.Poly(subresultants[-1], t)
    excluded = sp.Poly((t-1)**8 * chord(2, 3, t)**4, t)
    residual = resultant.exquo(excluded).primitive()[1]
    assert residual.degree() == 16 and residual.is_irreducible
    assert residual.gcd(residual.diff()).degree() == 0
    assert residual.gcd(excluded).degree() == 0
    assert residual.count_roots(-sp.oo, sp.oo) == 16
    print("Off the diagonal the resultant factors into the root-anchor factor to power 8, "
          "the shared-carrier quadratic to power 4 and a squarefree degree-16 factor.")
    # No intermediate mark equals the next anchor at either order in the separating fiber.
    x = sp.symbols("x")
    assert [chord(i, 4, 1) for i in (2, 3)] == [-65, -55]
    assert [sp.resultant(chord(i, 4, x), chord(1, x, k), x)
            for i, k in ((2, 3), (3, 2))] == [-243, -948]
    realize_clean_grids(t, d, residual, subresultants[-2])


def realize_clean_grids(t, d, residual, linear_subresultant):
    """Reconstruct both paths in the totally real field of each candidate column."""
    field = sp.QQ.alg_field_from_poly(residual.set_domain(sp.QQ), alias="u")
    start = field.unit

    def at_start(expr):
        value = field.zero
        for coefficient in sp.Poly(expr, t, domain=sp.QQ).all_coeffs():
            value = value*start + field.convert(coefficient)
        return value

    common = sp.Poly(linear_subresultant, d)
    end = -at_start(common.nth(0))/at_start(common.nth(1))

    def recover(first, last):
        x, v = sp.symbols("x v")
        quartic = sp.Poly(sp.resultant(chord(first, t, x), chord(1, x, v), x), v)
        cube, square, linear, constant = [at_start(quartic.nth(n)) for n in (3, 2, 1, 0)]
        # The last chord and this monic quartic have a unique common root.
        s = last+end
        p = last**2+last*end+end**2-100
        h = -s**3+2*s*p+cube*(s**2-p)-square*s+linear
        k = p**2-s**2*p+cube*s*p-square*p+constant
        column = -k/h
        # Subtract the first two chord quadratics to recover the other intermediate.
        middle = -(column**2+column+1-first**2-first*start-start**2)/(column+1-first-start)
        assert chord(first, start, middle) == chord(1, middle, column) == chord(last, column, end) == field.zero
        return middle, column

    p, v = recover(2, 3)
    q, w = recover(3, 2)
    a, b, c = map(field.convert, (1, 2, 3))
    carriers = [(b, start, p), (a, p, v), (c, v, end),
                (c, start, q), (a, q, w), (b, w, end)]
    core = [a, b, c, start, v, w, p, q, end]
    extras = [-sum(triple) for triple in carriers]
    marks = core+extras
    row = [extras[i] for i in (0, 4, 2)]
    col = [extras[i] for i in (1, 3, 5)]
    completion = sum(core)
    assert len(set(marks+[completion])) == 16
    assert chord(*row) == chord(*col) == field.zero
    assert -sum(row) == -sum(col) == completion
    assert chord(*row[:2], completion) == chord(*col[:2], completion) == field.zero

    # A root-row input needs (a,start). Requiring three full common columns
    # adds (b,v) and (c,w). Check the four points on each line are distinct.
    remaining = [(a, start), (b, v), (c, w)]
    quadratics = []
    for i, j in remaining:
        assert chord(i, j, i) != field.zero and chord(i, j, j) != field.zero
        assert all(chord(i, j, m) != field.zero for m in marks if m not in (i, j))
        quadratics.append((i+j, i**2+i*j+j**2-100))
    for (s, r), (s2, r2) in combinations(quadratics, 2):
        h, k = s2-s, r2-r
        assert k**2-s*h*k+r*h**2 != field.zero

    def sign_in_window(value, window):
        lo, hi = window
        low = high = sp.S.Zero
        for k in value.to_list():
            coefficient = sp.Rational(k.numerator, k.denominator)
            products = (low*lo, low*hi, high*lo, high*hi)
            low, high = min(products)+coefficient, max(products)+coefficient
        assert low*high > 0
        return sp.sign(low)

    windows = residual.intervals(eps=sp.Rational(1, 10**80))
    assert len(windows) == 16 and all(multiplicity == 1 for _, multiplicity in windows)
    signs = [[sign_in_window(s*s-4*r, window) for s, r in quadratics] for window, _ in windows]
    assert signs == [[-1, 1, 1]]*3 + [[1, 1, 1]]*12 + [[1, 1, -1]]
    print("All 16 candidate columns realize clean six-line equalities over the reals. "
          "Each grid completes at a distinct sixteenth mark. Exactly 13 admit the true "
          "root input and exactly 12 admit all nine four-mark anchor-column joins.")


def sqrt_down(value, scale):
    """Floor sqrt(value) on the indicated rational mesh."""
    assert value > 0
    return Q(isqrt(value.numerator * scale**2 // value.denominator), scale)


def companions(anchor, interval):
    """Enclose both real roots of the chord quadratic for positive input."""
    lo, hi = interval
    assert 0 < lo <= hi and anchor > 0
    scale = 10**18
    # The discriminant decreases on the whole positive interval.
    def discriminant(t):
        return 400 - 3*anchor**2 - 2*anchor*t - 3*t**2
    low_root = sqrt_down(discriminant(hi), scale)
    high_root = sqrt_down(discriminant(lo), scale) + Q(1, scale)
    return ((-anchor-hi+low_root)/2, (-anchor-lo+high_root)/2), (
        (-anchor-hi-high_root)/2, (-anchor-lo-low_root)/2)


def separated(left, right):
    return left[1] < right[0] or right[1] < left[0]


def rational_window(interval, lo, hi):
    return Q(lo) < interval[0] <= interval[1] < Q(hi)


def quartic_fixture():
    base = (Q(4), Q(4))
    positive_b = companions(2, base)[0]
    positive_c = companions(3, base)[0]
    after_b = companions(1, positive_b)[0]
    after_c = companions(1, positive_c)[0]
    cols = [base, after_b, after_c]
    records = {(i, j): companions(i, t) for i in (1, 2, 3) for j, t in enumerate(cols)}
    marks = {("anchor", i): (Q(i), Q(i)) for i in (1, 2, 3)}
    marks.update({("column", j): t for j, t in enumerate(cols)})
    # The root's positive companions at the two new columns are the previous
    # middle marks. This follows exactly by symmetry of chord and uniqueness
    # of the positive root. The negative root is enclosed below zero.
    aliases = {(1, 1, 0): (2, 0, 0), (1, 2, 0): (3, 0, 0)}
    for (i, j), roots in records.items():
        assert roots[0][0] > 0 and roots[1][1] < 0
        for branch, bounds in enumerate(roots):
            key = (i, j, branch)
            if key not in aliases:
                marks[key] = bounds
    for key, original in aliases.items():
        assert not separated(records[key[:2]][key[2]], marks[original])
    assert len(marks) == 22
    assert all(separated(a, b) for a, b in combinations(marks.values(), 2))
    for i, j in records:
        names = [("anchor", i), ("column", j)] + [
            aliases.get((i, j, k), (i, j, k)) for k in (0, 1)]
        assert len(set(names)) == 4
    left, right = marks[3, 1, 0], marks[2, 2, 0]
    assert rational_window(left, "4.370548620070", "4.370548620072")
    assert rational_window(right, "4.370536337765", "4.370536337768")
    print("One actual quartic grid has 22 distinct real marks and nine four-point lines. "
          "The two positive-branch paths land in (4.370548620070, 4.370548620072) "
          "and (4.370536337765, 4.370536337768).")


@dataclass(frozen=True)
class Bounds:
    low: Q
    high: Q

    def __add__(self, other):
        other = bounds(other)
        return Bounds(self.low+other.low, self.high+other.high)

    __radd__ = __add__

    def __neg__(self):
        return Bounds(-self.high, -self.low)

    def __sub__(self, other):
        return self + (-bounds(other))

    def __mul__(self, other):
        other = bounds(other)
        products = [x*y for x, y in product((self.low, self.high), (other.low, other.high))]
        return Bounds(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = bounds(other)
        assert other.low*other.high > 0
        return self * Bounds(1/other.high, 1/other.low)

    def sqrt(self):
        scale = 10**30
        return Bounds(sqrt_down(self.low, scale), sqrt_down(self.high, scale)+Q(1, scale))


def bounds(value):
    return value if isinstance(value, Bounds) else Bounds(Q(value), Q(value))


def smooth_fixture():
    # The four fixed abscissas and ordinates remain on the perturbed curve.
    epsilon = Q(101, 10**50)
    heights = [s**4-100*s*s for s in (1, 2, 3, 4)]
    base = {s: (bounds(s), bounds(h)) for s, h in zip((1, 2, 3, 4), heights)}
    y = sp.symbols("y")
    vertical = epsilon*prod(y-h for h in heights)-y
    for offset in (0, -2500):
        poly = sp.Poly(vertical+offset, y)
        assert poly.gcd(poly.diff()).degree() == 0

    def intersections(anchor, column):
        ax, ay = base[anchor]
        tx, ty = column
        slope = (ty-ay)/(tx-ax)
        intercept = ay-slope*ax
        shifts = [intercept-h for h in heights]
        leading = 1+epsilon*prod([slope]*4)
        cubic = epsilon*prod([slope]*3)*sum(shifts)
        quadratic = -100+epsilon*slope*slope*sum(p*q for p, q in combinations(shifts, 2))
        total = -cubic/leading-ax-tx
        pair = quadratic/leading-ax*tx-(ax+tx)*total
        disc = (total*total-4*pair).sqrt()
        pos, neg = (total+disc)/2, (total-disc)/2
        assert pos.low > 0 > neg.high
        return (pos, slope*pos+intercept), (neg, slope*neg+intercept)

    p = intersections(2, base[4])[0]
    q = intersections(3, base[4])[0]
    v = intersections(1, p)[0]
    w = intersections(1, q)[0]
    cols = (base[4], v, w)
    records = {(a, j): intersections(a, col) for a in (1, 2, 3) for j, col in enumerate(cols)}
    aliases = {(1, 1, 0): (2, 0, 0), (1, 2, 0): (3, 0, 0)}
    marks = {("anchor", s): base[s] for s in (1, 2, 3)}
    marks.update({("column", j): col for j, col in enumerate(cols)})
    for (a, j), roots in records.items():
        for k, mark in enumerate(roots):
            if (a, j, k) not in aliases:
                marks[a, j, k] = mark
    def interval(point):
        return point[0].low, point[0].high
    assert len(marks) == 22
    assert all(separated(interval(p), interval(q)) for p, q in combinations(marks.values(), 2))
    assert all(not separated(interval(records[i, j][k]), interval(marks[other]))
               for (i, j, k), other in aliases.items())
    assert rational_window(interval(marks[3, 1, 0]), "4.370548620070", "4.370548620072")
    assert rational_window(interval(marks[2, 2, 0]), "4.370536337765", "4.370536337768")
    print("The smooth projective quartic at epsilon=101/10^50 has the same separated real "
          "endpoint intervals, 22 distinct marks, and nine certified four-point lines.")


def area(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def all_full_lines(points):
    lines = {frozenset(r for r in points if area(p, q, r) == 0)
             for p, q in combinations(points, 2)}
    assert max(map(len, lines)) <= 4
    return {line for line in lines if len(line) == 4}


def split_nodal_fixture():
    anchors = tuple(map(Q, (2, 3, 5)))
    cols = tuple(map(Q, (7, "21/2", "35/2")))
    def point(t):
        return t, 1/t-t*t
    x = {(a, j): 1/(a*j) for a, j in product(anchors, cols)}
    marks = {point(t) for t in (*anchors, *cols, *x.values())}
    lines = set()
    for (a, j), output in x.items():
        p, q, r = map(point, (a, j, output))
        assert area(p, q, r) == 0
        old = list(combinations(marks, 2))
        assert {s for s in marks if area(p, q, s) == 0} == {p, q, r}
        step = 2
        while True:
            extra = tuple(u+step*(v-u) for u, v in zip(p, q))
            if extra not in marks and all(
                    area(p, q, u) == area(p, q, v) == 0 or area(u, v, extra) != 0
                    for u, v in old):
                break
            step += 1
        marks.add(extra)
        lines.add(frozenset((p, q, r, extra)))
    assert all_full_lines(marks) == lines and len(lines) == 9
    a, b, c = anchors
    u, v, w = cols
    assert x[a, v] == x[b, u] and x[a, w] == x[c, u]
    assert x[c, v] == x[b, w] == Q(2, 105)
    print(f"Split-nodal control: {len(marks)} rational marks, exactly nine four-point lines, "
          "and the same actual endpoint of parameter 2/105 in both orders.")


def grid_residuals():
    xs, ys = [0, 1, 3, 7], [0, 2, 5, 11]
    pts = set(product(xs, ys)) - {(7, 11)}
    all_full_lines(pts)
    assert len(pts) == 15
    row_extras = [(x, 11) for x in xs[:3]]
    col_extras = [(7, y) for y in ys[:3]]
    assert area(*row_extras) == area(*col_extras) == 0 and (7, 11) not in pts
    # Move all six actual fourth marks along their own carriers; preserve the
    # 3-by-3 grid, five-free cap and six complete carriers. The two extra
    # triples become noncollinear, so no projective quartic passes through all 15.
    grid = set(product(xs[:3], ys[:3]))
    row_extras = [(0, 11), (1, 13), (3, 19)]
    col_extras = [(7, 0), (11, 2), (19, 5)]
    modified = grid | set(row_extras) | set(col_extras)
    assert area(*row_extras) and area(*col_extras)
    assert len(modified) == 15
    full = all_full_lines(modified)
    assert all(frozenset(q for q in modified if q[0] == x) in full for x in xs[:3])
    assert all(frozenset(q for q in modified if q[1] == y) in full for y in ys[:3])
    degrees = [(i, j) for i in range(5) for j in range(5-i)]
    def dimension(points):
        return 15-sp.Matrix([[x**i*y**j for i, j in degrees] for x, y in points]).rank()
    assert dimension(pts) == 2 and dimension(modified) == 0
    print("Two rational 15-mark grids have the same nine central marks and six prescribed full lines. "
          "Their spaces of quartic equations have dimensions 2 and 0.")


if __name__ == "__main__":
    elimination()
    quartic_fixture()
    smooth_fixture()
    split_nodal_fixture()
    grid_residuals()
