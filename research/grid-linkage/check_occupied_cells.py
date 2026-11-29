"""Enumerate all lines in a planar return construction using integer arithmetic."""
from collections import defaultdict
from itertools import combinations
from math import gcd
from random import Random

from check_carrier_witness import template


def primitive(coords):
    divisor = gcd(*coords)
    assert divisor
    first = next(c for c in coords if c)
    return tuple(c // (divisor if first > 0 else -divisor) for c in coords)


def join(p, q):
    a, b, c = p
    x, y, z = q
    return primitive((b*z-c*y, c*x-a*z, a*y-b*x))


def check(k):
    rng = Random(7919 + k)
    points, roles, intended = [], [], set()

    def mark(coords, role):
        i = len(points)
        points.append(primitive(coords))
        roles.append(role)
        return i

    def on_line(x, y, role):
        s, t = rng.randrange(1, 10**8), rng.randrange(1, 10**8)
        return mark(tuple(s*a+t*b for a, b in zip(points[x], points[y])), role)

    def fill(x, y, role1, role2):
        h, j = on_line(x, y, role1), on_line(x, y, role2)
        intended.add(frozenset((x, y, h, j)))
        return h, j

    base = {}
    projection = [[rng.randrange(1, 10**8) for _ in range(7)] for _ in range(2)]
    for section in template().values():
        ids = []
        for layer, value in enumerate(section):
            tag = (layer,) + value
            if tag not in base:
                xy = [sum(a*b for a, b in zip(row, tag)) for row in projection]
                base[tag] = mark((*xy, 1), 'ABCD'[layer])
            ids.append(base[tag])
        intended.add(frozenset(ids))

    def pivot(role):
        return mark((rng.randrange(1, 10**8), rng.randrange(1, 10**8), 1), role)

    p, q, u, v0 = [pivot(role) for role in 'CDAB']
    options = {r: [pivot('B') for _ in range(k)] for r in 'CD'}
    seeds = {i for i in base.values() if roles[i] in 'AB'}
    seeds.update([u, v0, *options['C'], *options['D']])
    targets = [z for z in base.values() if roles[z] in 'CD']
    for z in targets:
        opposite = 'D' if roles[z] == 'C' else 'C'
        b, _ = fill(u, z, 'B', opposite)
        seeds.add(b)
        for v in [v0] + options[roles[z]]:
            a, _ = fill(v, z, 'A', opposite)
            seeds.add(a)
            if v != v0:
                fill(a, b, 'C', 'D')

    expected_cells = seeds.copy()
    for h in sorted(seeds):
        opposite = 'B' if roles[h] == 'A' else 'A'
        mate, _ = fill(p, h, opposite, 'D')
        expected_cells.add(mate)
        fill(q, h, opposite, 'C')
        fill(q, mate, roles[h], 'C')
    fill(p, q, 'A', 'B')
    fill(u, v0, 'C', 'D')

    incidence = defaultdict(set)
    for i, j in combinations(range(len(points)), 2):
        incidence[join(points[i], points[j])].update((i, j))
    assert max(map(len, incidence.values())) == 4
    actual = {frozenset(edge) for edge in incidence.values() if len(edge) == 4}
    assert actual == intended
    assert all({roles[i] for i in edge} == set('ABCD') for edge in actual)
    via = {(i, j): e for e in actual for i in e for j in e if i != j}
    side = via[p, q]
    cells = {h for h in range(len(points)) if roles[h] in 'AB' and h not in side
             and (p, h) in via and (q, h) in via}
    assert cells == expected_cells
    assert all(len(cells & via[p, h]) == 2 and len(cells & via[q, h]) == 1 for h in cells)
    for z in targets:
        b, = (i for i in via[u, z] if roles[i] == 'B')
        returned = set()
        for v in range(len(points)):
            if roles[v] != 'B' or (v, z) not in via or v == b:
                continue
            a, = (i for i in via[v, z] if roles[i] == 'A')
            if (a, b) in via:
                returned.add(v)
        assert returned == set(options[roles[z]])
        assert (v0, z) in via
    print(f'k={k}: {len(points)} marks, {len(actual)} four-lines, {len(cells)} occupied cells, '
          f'{len(targets)} checked remaining marks; return lists disjoint across roles.')


if __name__ == '__main__':
    for size in (1, 2):
        check(size)
