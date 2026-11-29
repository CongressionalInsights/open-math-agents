"""Exact, finite regression cases for the two incidence arguments."""
from fractions import Fraction as Q
from itertools import combinations, permutations, combinations_with_replacement

from sympy import I, Matrix, Rational, factor, simplify, sqrt, symbols


EDGES = ((0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2))


def ratio(p):
    a, b, c, d = p
    return Q((d-c)*(b-a), (d-a)*(b-c))


def check_unit_patterns():
    # Sort the positive multipliers and permute the marks in every order.
    # Keep all signed integer marks, including opposite pairs.
    total = exceptional = 0
    for p in permutations((-4, -3, -2, -1, 1, 2, 3, 4), 4):
        r = ratio(p)
        # Clear the common denominator before the finite search.
        a, b, c = r.numerator, r.denominator-r.numerator, -r.denominator
        terms = [v*p[i]*p[j] for v, (i, j) in zip((a,a,b,b,c,c), EDGES)]
        assert sum(terms) == 0
        for w in combinations_with_replacement((1, 2, 3, 4), 4):
            sums = {}
            for term, (i, j) in zip(terms, EDGES):
                key = w[i]*w[j]
                sums[key] = sums.get(key, 0) + term
            total += 1
            if w[0] != w[3] and not any(sums.values()):
                exceptional += 1
                assert w[0] < w[1] == w[2] < w[3]
                assert p[1] == -p[2] and a == b and p[0]*p[3] == p[1]**2
    assert exceptional > 0
    # Infinite signed family survives even with b fixed.
    for a in map(Q, (2, 4, 5, 6)):
        assert ratio((a, Q(3), Q(-3), 9/a)) == Q(1, 2)
    print(f"{total} sorted weight/mark cases, {exceptional} nonconstant balanced cases")


def bracket(p, q):
    return p[0]*q[1] - p[1]*q[0]


def cross(p):
    u, v, a, b = p
    numerator = bracket(u, a)*bracket(v, b)
    denominator = bracket(u, b)*bracket(v, a)
    return simplify(numerator / denominator)


def finite(t):
    return (Rational(t), Rational(1))


def check_curve_cases():
    inf = (Rational(1), Rational(0))
    harmonic = (inf, finite(0), finite(1), finite(-1))
    equianharmonic = (inf, finite(0), finite(1), ((1+sqrt(3)*I)/2, 1))
    for marks, fixed_swaps in ((harmonic, 2), (equianharmonic, 0)):
        fixed = []
        for i, j in combinations(range(4), 2):
            sw = list(marks)
            sw[i], sw[j] = sw[j], sw[i]
            if simplify(cross(sw)-cross(marks)) == 0:
                fixed.append((i, j))
        assert len(fixed) == fixed_swaps
        if fixed:
            assert set(fixed[0]).isdisjoint(fixed[1])
    x, y = symbols("x y")
    # y=0 is a tangent to the smooth graph at 0. The second curve
    # has a singular center at (0,0). Both sections have roots -1,0,1.
    for poly in (y-x*x*(x*x-1), y*y-x*x*(x*x-1)):
        assert factor(poly.subs(y, 0)) == -x**2*(x-1)*(x+1)
    assert cross(tuple(map(finite, (-1, 1, 2, Q(1,2))))) == -1
    assert cross((finite(-1), finite(1), finite(0), inf)) == -1
    assert cross(tuple(map(finite, (-1, 1, 0, 2)))) == Rational(-1,3)
    # For both an irreducible conic and a split pair, a quadratic form
    # cannot vanish on every pair of points of a spanning conic.
    basis = Matrix([[1, t, t*t] for t in (0, 1, 2)])
    assert basis.det() != 0
    for form in (Matrix([[0,0,1],[0,-2,0],[1,0,0]]),
                 Matrix([[0,0,1],[0,0,0],[1,0,0]])):
        assert basis*form*basis.T != Matrix.zeros(3)
    print("harmonic and equianharmonic swaps, special fibers, and conic polar cases passed")


if __name__ == "__main__":
    check_unit_patterns()
    check_curve_cases()
