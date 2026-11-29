"""Finite incidence table for the abstract three-class counting obstruction."""
from collections import Counter
from itertools import product


def check(q):
    # Each role is a separate copy of (Z/qZ)^4. A and B use coordinate zero as
    # their class; C uses coordinate one. The designated third is minus the sum.
    vectors = list(product(range(q), repeat=4))
    tables = Counter()
    for a in vectors:
        for b in vectors:
            c = tuple((-x-y) % q for x,y in zip(a,b))
            assert tuple((-x-z) % q for x,z in zip(a,c)) == b
            assert tuple((-y-z) % q for y,z in zip(b,c)) == a
            tables[a[0], b[0], c[1]] += 1
    assert len(tables) == q**3
    assert set(tables.values()) == {q**5}
    assert sum(tables.values()) == q**8
    print(f'q={q}: marks={3*q**4}, classes/role={q}, marks/class={q**3}, '
          f'class triples={len(tables)}, carriers/class triple={q**5}, total={q**8}')


if __name__ == '__main__':
    for q in (3, 5):
        check(q)
