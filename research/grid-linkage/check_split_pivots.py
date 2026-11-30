"""Exact split-pivot padding, followed by a finite transversal-design blow-up."""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from check_carrier_witness import template
from check_occupied_cells import join, primitive


def diagram():
    zero = (0,) * 4
    # Multiply every affine coordinate by 7 to keep the return marks integral.
    labels = {zero: 'ABCD'}
    axes = []
    returns = []
    for i in range(4):  # u, v0, vC, vD
        a = tuple(7 * int(t == i) for t in range(4))
        b = tuple(2*x for x in a)
        axes.append((a, b))
        labels[a], labels[b] = ('ADBC', 'ACDB') if i == 0 else ('BDAC', 'BCDA')
    for level, axis in [(0, 2), (1, 3)]:
        a, b = axes[0][level], axes[axis][level]
        middle = [tuple(((7-t)*x+t*y)//7 for x, y in zip(a, b)) for t in [2, 5]]
        labels[middle[0]], labels[middle[1]] = 'ABCD', 'ABDC'
        returns.append([a, b, *middle])
    return zero, labels, axes, returns


def check_real():
    rng = Random(10243)
    def coeff():
        return rng.randrange(11, 10**7)
    def matrix(n, m):
        return [[coeff() for _ in range(m)] for _ in range(n)]
    def apply(mat, vec):
        return tuple(sum(x*y for x, y in zip(row, vec)) for row in mat)

    zero, labels, axes, returns = diagram()
    points, roles, intended = [], [], set()
    def mark(x, r):
        i = len(points)
        points.append(primitive(x))
        roles.append(r)
        return i
    def edge(ids):
        intended.add(frozenset(ids))
    proj, forms, kernel = matrix(2, 7), matrix(4, 3), matrix(3, 4)
    source = [[(t,) + data for t, data in enumerate(section)] for section in template().values()]
    base = sorted(set(x for e in source for x in e))
    ids = {}
    for x in base:
        pos = (*apply(proj, x), 1)
        scale = apply(forms, pos)
        for label, colors in labels.items():
            offset = apply(kernel, tuple(t*s for t, s in zip(label, scale)))
            ids[x, label] = mark(tuple(a+b for a, b in zip(pos, offset)), colors[x[0]])
    for e in source:
        for label in labels:
            edge(ids[x, label] for x in e)
    centers = [mark([row[i] for row in kernel], r) for i, r in enumerate('ABBB')]
    u, v0, vc, vd = centers
    for x in base:
        for center, (t, s) in zip(centers, axes):
            edge([center, ids[x, zero], ids[x, t], ids[x, s]])
        for row in returns:
            edge(ids[x, t] for t in row)

    seeds = {i for i, r in enumerate(roles) if r in 'AB'}
    p, q = [mark([coeff(), coeff(), 1], r) for r in 'CD']
    def fill(i, j, r, s):
        added = []
        for color in [r, s]:
            a, b = coeff(), coeff()
            added.append(mark([a*x+b*y for x, y in zip(points[i], points[j])], color))
        edge([i, j, *added])
        return added[0]
    cells = set(seeds)
    for h in sorted(seeds):
        opp = 'B' if roles[h] == 'A' else 'A'
        h1 = fill(p, h, opp, 'D')
        cells.add(h1)
        fill(q, h, opp, 'C')
        fill(q, h1, roles[h], 'C')
    fill(p, q, 'A', 'B')
    fill(u, v0, 'C', 'D')

    actual = set()
    for i, x in enumerate(points):
        through = defaultdict(list)
        for j in range(i+1, len(points)):
            through[join(x, points[j])].append(j)
        assert all(len(row) <= 3 for row in through.values())
        actual.update(frozenset((i, *row)) for row in through.values() if len(row) == 3)
    assert actual == intended
    rainbow = [e for e in actual if len({roles[i] for i in e}) == 4]
    via = {(i, j): e for e in rainbow for i in e for j in e if i != j}
    assert cells == {i for i, r in enumerate(roles) if r in 'AB' and i not in via[p, q]
                     and (p, i) in via and (q, i) in via}
    H = [e for e in rainbow if all(i in cells for i in e if roles[i] in 'AB')]
    rich = {(i, j): e for e in H for i in e for j in e if i != j}
    source_degree = Counter(x for e in source for x in e)
    targets = []
    def mate(e, role):
        i, = [i for i in e if roles[i] == role]
        return i
    for x in base:
        if x[0] < 2:
            continue
        z = ids[x, zero]
        v = vc if x[0] == 2 else vd
        b = mate(rich[u, z], 'B')
        a = mate(rich[v, z], 'A')
        returned = {w for w, r in enumerate(roles) if r == 'B' and w != b and (z, w) in rich
                    and (mate(rich[z, w], 'A'), b) in rich}
        assert returned == {v} and (v0, z) in rich
        for h in rich[a, b]:
            assert sum(h in e for e in H) >= source_degree[x]
    for e in source:
        targets.append(tuple(ids[x, zero] for x in e))
    print(f'Real: {len(points)} points, {len(actual)} four-lines, {len(H)} rich lines with A,B in W, '
          f'{len(cells)} cells, all 6 original targets preserved.')
    return roles, H, targets, u, vc, vd


def check_abstract(roles, family, targets, u, vc, vd, m=5):
    # Each lifted point is (base vertex, index); four-line labels are in role order.
    rich = {}
    for e in family:
        base = sorted(e, key=lambda i: roles[i])
        for x in range(m):
            for y in range(m):
                row = tuple((i, (x+t*y) % m) for t, i in enumerate(base))
                for i, j in combinations(row, 2):
                    assert (i, j) not in rich
                    rich[i, j] = rich[j, i] = row
    def options(first, z):
        b = rich[first, z][1]
        return {w for w in neighbors[z] if roles[w[0]] == 'B' and w != b
                and (rich[w, z][0], b) in rich}
    neighbors = defaultdict(set)
    for i, j in rich:
        neighbors[i].add(j)
    count = 0
    for target in targets:
        for x in range(m):
            for y in range(m):
                c, d = [(target[t], (x+t*y) % m) for t in (2, 3)]
                for j in range(m):
                    first = (u, j)
                    C, D = options(first, c), options(first, d)
                    assert len(C) == len(D) == 2*m-1 and not (C & D)
                    assert {v[1] for v in C if v[0] == vc} == set(range(m))
                    assert {v[1] for v in D if v[0] == vd} == set(range(m))
                    count += 1
    print(f'Abstract: {m*len(roles)} points, {len(family)*m*m} selected four-lines, '
          f'{count} target/pivot pairs with two disjoint lists of {2*m-1}.')


if __name__ == '__main__':
    check_abstract(*check_real())
