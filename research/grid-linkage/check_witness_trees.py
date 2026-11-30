"""Check the overlap charge by leaf-mask dynamic programming and replay two real closures."""
from fractions import Fraction
from itertools import combinations, product

from check_carrier_witness import original_lines


def combine(table, pair):
    result = {}
    for (left, x), a in table.items():
        for (right, y), b in table.items():
            state = (left+right, (x and y) if pair else (x or y))
            cost = a+b+int(pair and (x or y))
            if state not in result or cost < result[state]:
                result[state] = cost
    return result


def overlaps():
    table = {(0, False): 0, (1, True): 0}
    for r in range(1, 6):
        table = combine(combine(table, pair=True), pair=False)
        alpha = Fraction(2, 3) * (1-Fraction(1, 4)**r)
        assert all(cost >= alpha*t for (t, _), cost in table.items())
        assert table[4**r, True] == alpha*4**r
        print(f'Depth {r}: {4**r} leaves, sample-size exponent {1-alpha}, full-overlap equality.')


def close(known, edges):
    active = [e for e in edges if len(e & known) >= 2]
    hits = {}
    for e in active:
        for x in e:
            hits[x] = hits.get(x, 0) + 1
    return known | {x for x, n in hits.items() if n >= 2}


def examples():
    grid = set(product(range(4), repeat=2))
    E = original_lines(grid)
    initial = {(0,0), (0,1), (1,1), (1,2), (3,0), (3,2)}
    mid = close(initial, E)
    assert len(mid) == 13 and close(mid, E) == grid
    # t indexes the original real point (t,t^3); three distinct labels on a
    # common line have sum zero, by the coefficient of t^2 in the cubic.
    m = 67
    labels = set(range(-m, m+1))
    E = {frozenset((a, b, -a-b)) for a, b in combinations(labels, 2)
         if -a-b in labels and -a-b not in (a,b)}
    known = set(range(-4, 5))
    for r in range(1, 7):
        known = close(known, E)
        radius = 3+2**r
        assert set(range(-radius, radius+1)) <= known
    assert known == labels
    print(f'Real grid: 6 → 13 → 16 marks. Cubic: 9 seeds reach 135 marks on {len(E)} triple lines.')


if __name__ == '__main__':
    overlaps()
    examples()
