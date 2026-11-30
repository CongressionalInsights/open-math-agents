"""Exact whole-carrier census on a small instance of the varying-spacing construction."""
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from check_full_line_rank import census


def base_conductance():
    edges = [(p, 3+q) for p, q in permutations(range(3), 2)]
    ratios = []
    for size in range(1, 6):
        for choice in combinations(range(6), size):
            side = set(choice)
            cut = sum((p in side) != (q in side) for p, q in edges)
            ratios.append(Fraction(cut, 2*min(size, 6-size)))
    return min(ratios)


def check(k):
    basis = [(1,0,0), (0,1,0), (0,0,1)]
    carriers = set()
    for j in range(3):
        t = j+2
        times = [0, 1, t, t**3][:k]
        for p, q in permutations(basis, 2):
            marks = []
            for u in times:
                tag = tuple(u*int(i == j) for i in range(3))
                data = tuple((1-u)*a+u*b for a,b in zip(p,q))
                assert sum(a*a for a in data) == 1+2*u*(u-1)
                marks.append(tag+data)
            carriers.add(frozenset(marks))

    original = sorted(set.union(set(), *carriers))
    rng = Random(10169)
    rows = [[rng.randrange(1, 10**8) for _ in range(6)] for _ in range(2)]
    projected = [tuple(sum(x*y for x,y in zip(p,row)) for row in rows) for p in original]
    assert len(set(projected)) == len(original)
    found = census(projected, k, k)
    assert {frozenset(original[i] for i in line) for line in found} == carriers
    print(k, 'marks per carrier;', len(original), 'points;', len(found),
          'full carriers on three rays')


def check_chart():
    # Two placements of a four-term progression share three observed scalars.
    def observe(a, b, c, w):
        return [a+b*t+(c+w*t)**3 for t in range(4)]
    assert observe(0, 0, 0, 1) == [0, 1, 8, 27]
    assert observe(Fraction(343,64), Fraction(-35,8), Fraction(-7,4), 2) == [0, 1, 8, 69]
    # Degree-two spacing monomials remain distinguishable at six positive samples.
    from check_full_line_rank import rank
    powers = [(i,j) for i,j in product(range(3),repeat=2) if i+j <= 2]
    rows = [{k:t**(i+3*j) for k,(i,j) in enumerate(powers)} for t in range(2,8)]
    assert rank(rows) == len(powers)


if __name__ == '__main__':
    assert base_conductance() == Fraction(1, 3)
    check(3)
    check(4)
    check_chart()
