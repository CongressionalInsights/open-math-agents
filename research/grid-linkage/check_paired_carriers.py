"""A fixed-denominator subfamily test and the three-direction sharpness check."""
from fractions import Fraction
from itertools import combinations
from math import prod

from check_full_line_rank import census, rank
from check_jet_trace import dual_node, trace


def interpolate_at(points, t):
    return sum(y*prod(Fraction(t-z,x-z) for z,_ in points if z != x) for x,y in points)


def graph_denominator():
    points = [(i**3,i) for i in range(-12,13)]
    # Choose a proper family by a label-range condition before testing fits.
    edges = [e for e in census(points,3,3) if points[e[0]][1] <= -5]
    xs = sorted({i for e in edges for i in e})
    t = 2003
    f = interpolate_at([points[i] for i in xs], t)
    degrees = [(i,j) for i in range(4) for j in range(4-i)]
    rows = []
    for e in edges:
        m,b = dual_node(points,e)
        value = trace([points[i][0] for i in e],t)
        denominator = f-m*t-b
        assert denominator != 0
        row = {k:m**i*b**j for k,(i,j) in enumerate(degrees)}
        row[len(degrees)] = value*denominator
        rows.append(row)
        # Known implicit cubic provides a different valid solution in K(T).
        assert value*((m*t+b)**3-t) == 3*m*(m*t+b)**2-1
    assert rank(rows) == len(degrees)+1
    print(len(edges), 'true swapped-cusp triples on', len(xs),
          'marks; graph denominator fails all cubic numerator fits on this subfamily')


def nodal_doubling():
    # Clear a common denominator to use the integer census on the first plane.
    ts = [Fraction(2)**i for i in range(-9,10)]
    def points_at(labels):
        return [(t,t*t-1/t) for t in labels]
    first, second = points_at(ts), points_at([t*t for t in ts])
    def full(points):
        scale = max(c.denominator for p in points for c in p)  # powers of two
        return set(census([tuple(int(c*scale) for c in p) for p in points],3,3))
    E = full(first)
    assert E == full(second)
    assert E == {e for e in combinations(range(len(ts)),3) if prod(ts[i] for i in e) == 1}
    for e in E:
        m,b = dual_node(first,e)
        assert dual_node(second,e) == (m*m+2*b, 2*m-b*b)
        for i in e:
            t = ts[i]
            assert (2*m-2*t)*(-2*t*t) - (2+2*b*t)*2 == 0
    print(len(E), 'true triples in each nodal realization; quadratic map matches every carrier')


if __name__ == '__main__':
    graph_denominator()
    nodal_doubling()
