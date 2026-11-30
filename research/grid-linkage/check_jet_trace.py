"""Exact discriminators for raw Taylor forms, normalized traces and degree loss."""
from fractions import Fraction
from math import prod

from check_full_line_rank import census, rank, tagged_product


def dual_node(points, edge):
    (x,y), (a,b) = [points[i] for i in edge[:2]]
    assert x != a
    m = Fraction(b-y, a-x)
    return m, y-m*x


def trace(xs, pole):
    return sum(Fraction(1, pole-x) for x in xs)


def linear_fit_row(m, b, value):
    return dict(enumerate([1, m, b, -value, -m*value, -b*value]))


def jet_coefficient(points, m, b, u, order):
    coefficients = [1] + [0]*order
    for x,y in points:
        value, slope = b+m*x-y, x-u
        coefficients = [value*c + (slope*coefficients[i-1] if i else 0)
                        for i,c in enumerate(coefficients)]
    return coefficients[order]


def cubic_control():
    points = [(x,x**3) for x in range(-12,13)]
    edges = census(points,3,3)
    pole = 37
    polynomial_rows, rational_rows = [], []
    for e in edges:
        m,b = dual_node(points,e)
        roots = [points[i][0] for i in e]
        value = trace(roots, pole)
        assert value == (3*pole**2-m)/(pole**3-m*pole-b)
        polynomial_rows.append(dict(enumerate([1,m,b,value])))
        rational_rows.append(linear_fit_row(m,b,value))
        # Projective chart x'=-1/(13+x). Zero is exterior to all new x'.
        assert sum(1/(-Fraction(-1,13+x)) for x in roots) == 39
    assert rank(polynomial_rows) == 4
    assert rank(rational_rows) == 5
    a,b = points[-2:]
    extra = tuple(x+31*(y-x) for x,y in zip(a,b))
    bigger = points+[extra]
    added = set(census(bigger,3,3))-set(edges)
    assert added == {(len(points)-2,len(points)-1,len(points))}
    new_edge, = added
    slope, intercept = dual_node(bigger,new_edge)
    assigned = [bigger[i][0] for i in new_edge]
    assert rank(rational_rows+[linear_fit_row(slope,intercept,trace(assigned,pole))]) == 6
    print(len(edges), 'cusp triples: affine polynomial fails at pole 37,',
          'affine numerator and denominator succeed; one added triple kills the fit; special trace 39')


def cap_four_control():
    points, _ = tagged_product()
    # A shear makes the abscissas distinct without changing the lines.
    points = [(x+100003*y,y) for x,y in points]
    assert len({x for x,_ in points}) == len(points)
    edges = census(points,4,4)
    pole = max(x for x,_ in points)+137
    pair_rows, all_rows = [], []
    for edge in edges:
        m,b = dual_node(points,edge)
        roots = sorted(points[i][0] for i in edge)
        pair_rows.append(linear_fit_row(m,b,trace([roots[0],roots[-1]],pole)))
        all_rows.append(linear_fit_row(m,b,trace(roots,pole)))
    assert rank(pair_rows) == rank(all_rows) == 6
    e = edges[0]
    m,b = dual_node(points,e)
    outside = prod(b+m*x-y for i,(x,y) in enumerate(points) if i not in e)
    for u in [points[i][0] for i in e]+[pole]:
        assert jet_coefficient(points,m,b,u,4) == outside*prod(points[i][0]-u for i in e)
    print(len(edges), 'four-lines: order-four jet has all four marked roots;',
          'no affine-over-affine trace for the specified outer pair or all four')


def resultant_control():
    # Q=K H is monic with five distinct known roots.
    # P=K' H + m. Thus Res(Q,P) is the product of P over those roots.
    roots, removed = (1,4), (7,8,9)
    def numerator(t,m):
        return (2*t-5)*prod(t-x for x in removed)+m
    residual = [numerator(t,0) for t in roots]
    assert all(residual)
    assert all(numerator(t,0) == 0 for t in removed)
    for m in range(8):
        assert prod(numerator(t,m) for t in roots+removed) == m**3*prod(v+m for v in residual)
    print('Degree five drops to two at m=0; resultant vanishing order exactly three')


if __name__ == '__main__':
    cubic_control()
    cap_four_control()
    resultant_control()
