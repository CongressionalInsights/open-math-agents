"""Test simultaneous true witnesses with and without the projectivity equation."""
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random

from check_full_line_rank import census


def det(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def signature(base, p):
    u, v, x, y = base
    return (det(u,x,p)*det(v,y,p), det(u,y,p)*det(v,x,p))


def compatible(base, a, d):
    f, g = signature(base, a)
    h, j = signature(base, d)
    assert (f,g) != (0,0) and (h,j) != (0,0)
    return f*j == g*h


def four_line_case(last, second_root, split=False):
    a = (0,0)
    d = (last,0)
    b = (int(split), 0)
    target = {a,(1,0),(2,0),d}
    bases = [
        [(x, x*(x-3)) for x in [7,11,19,23]],
        [(x, 2*(x-b[0])*(x-second_root)) for x in [29,31,37,43]],
    ]
    marks = set(target).union(*bases)
    assert all(det(*triple) for triple in combinations([p for base in bases for p in base],3))
    edges = [frozenset(target)]
    rng = Random(690101)
    for u,v,x,y in bases:
        for pivot in [u,v]:
            for z in [x,y,a,d]:
                peers = []
                for scale in rng.sample(range(10**5,10**8),2):
                    peers.append(tuple(p+scale*(q-p) for p,q in zip(pivot,z)))
                assert not marks.intersection(peers)
                marks.update(peers)
                edges.append(frozenset([pivot,z,*peers]))
    pts = sorted(marks)
    found = {frozenset(pts[i] for i in e) for e in census(pts,4,4)}
    assert found == set(edges)
    result = [compatible(base,mate,d) for base,mate in zip(bases,[a,b])]
    assert result == [last == 3, last == second_root]
    print(len(pts), 'marks,', len(found), 'original four-lines; fourth', last,
          'split mates', split, 'predictions', (3,second_root), 'matches', result)


def cusp_case(split):
    def cusp(t):
        return t, t**3
    base_labels = [(1,2,16,32),(4,8,64,128)]
    bases = [[cusp(t) for t in labels] for labels in base_labels]
    count = 0
    for a in range(200,225):
        for d in range(600,650):
            used = {a,d,-a-d}.union(*base_labels)
            mates = [a,-a-d if split else a]
            for (u,v,x,y), mate in zip(base_labels, mates):
                for pivot in [u,v]:
                    for z in [x,y,mate,d]:
                        peer = -pivot-z
                        assert peer not in used and abs(peer) <= 1000
                        assert det(cusp(pivot),cusp(z),cusp(peer)) == 0
                        used.add(peer)
            matches = [compatible(base,cusp(mate),cusp(d)) for base,mate in zip(bases,mates)]
            assert not all(matches)
            if not split:
                assert not any(matches)
            count += 1
    print(count, 'original cusp carriers; split mates', split, 'zero simultaneous matches')


def polar_case():
    # Use the actual triple (-5,1,4) on the cusp. Exactly one has a selected label.
    labels = [-5,2,3,6,7]
    slope, intercept = 21, -20
    factors = [intercept+slope*t-t**3 for t in labels]
    weights = [prod(factors[:i]+factors[i+1:]) for i in range(len(labels))]
    assert Fraction(sum(t*c for t,c in zip(labels,weights)),sum(weights)) == -5


if __name__ == '__main__':
    four_line_case(3,4)
    four_line_case(4,4)
    four_line_case(3,3)
    four_line_case(3,3,split=True)
    four_line_case(4,3,split=True)
    cusp_case(False)
    cusp_case(True)
    polar_case()
