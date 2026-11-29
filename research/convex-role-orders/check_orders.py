"""Exact tests for the secant criterion, original carriers and a finite-field obstruction."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "two-hit"))
from incidence_labels import collision_certificate, role_labels


def orient(a, b, q):
    return (b[0]-a[0])*(q[1]-a[1]) - (b[1]-a[1])*(q[0]-a[0])


def line(a, b):
    u, v = b[1]-a[1], a[0]-b[0]
    w = -u*a[0]-v*a[1]
    divisor = gcd(u, v) * (1 if (u, v) > (0, 0) else -1)
    return u//divisor, v//divisor, w//divisor


@lru_cache(maxsize=8192)
def sign_at(block, q):
    """Use just adjacent secants to certify every oriented pair in the block."""
    if block[0][0] <= q[0] <= block[-1][0]:
        return 0
    values = [orient(a, b, q) for a, b in zip(block, block[1:])]
    if all(value > 0 for value in values):
        return 1
    return -1 if all(value < 0 for value in values) else 0


def test_observers():
    trials = 0
    for slopes in list(combinations_with_replacement((-2, 0, 1), 7)) + [(0,)*23]:
        chain = [(0, 0)]
        for slope in slopes:
            x, y = chain[-1]
            chain.append((x+2, y+2*slope))
        if len(slopes) == 23:
            # Many wholly collinear bad blocks still cost a single carrier.
            assert len({line((-1, 0), p) for p in chain}) == 1
        for size in (2, 3, 4):
            blocks = [tuple(chain[i:i+size]) for i in range(0, len(chain), size)]
            for q in product(range(-1, 2*len(chain)+1, 2), (-8, -2, 0, 1, 3, 8)):
                charged = set()
                for block in blocks:
                    sign = sign_at(block, q)
                    if sign:
                        assert all(sign*orient(a, b, q) > 0 for a, b in combinations(block, 2))
                    else:
                        charged.update(line(p, q) for p in block)
                assert len(charged) <= 5*size+2
                trials += 1
    print(f'{trials} observer/partition tests including flat chains and exact tangencies')


def order_box(edges, blocks):
    by_point = [{p: block for block in role for p in block} for role in blocks]
    assert len({line(a, b) for a, b, c in edges}) == len(edges)
    groups = defaultdict(list)
    for edge in edges:
        assert orient(*edge) == 0
        cell = tuple(role[p] for role, p in zip(by_point, edge))
        signs = tuple(sign_at(cell[i], edge[j]) for i, j in permutations(range(3), 2))
        if all(signs):
            groups[cell, signs].append(edge)
    kept = max(groups.values(), key=len)
    result = [set(role) for role in zip(*kept)]
    for i, j in permutations(range(3), 2):
        for a, b in combinations(result[i], 2):
            values = [orient(a, b, q) for q in result[j]]
            assert min(values) > 0 or max(values) < 0
    return kept


def original_and_translated():
    m = 20
    def p(t):
        return t, t**3
    edges = [(p(10*m+i), p(30*m+j), p(-40*m-i-j)) for i, j in product(range(m), repeat=2)]
    blocks = [[tuple(sorted(set(role)))] for role in zip(*edges)]
    assert len(order_box(edges, blocks)) == m*m
    print('All 400 original cuspidal carriers pass the six directional secant tests')

    # The nine translated 4-by-4 fixture, with one designated mark in each of three roles.
    offsets = (0, -1, 3)
    carriers, selected, origins = set(), [], {}
    blocks = [[], [], []]
    for u, v in product(offsets, repeat=2):
        points = {}
        for i, j in product(range(4), repeat=2):
            x, y = i + 5*j + 1009*u, 7*i+j + 10007*v
            points[i, j] = (100000*x+y, y)  # shear resolves equal abscissas
        for role in range(3):
            blocks[role].append(tuple(sorted(points[i, role] for i in range(4))))
        for axis, k in product(range(2), range(4)):
            keys = sorted(ij for ij in points if ij[axis] == k)
            a, b, c, d = [points[key] for key in keys]
            assert orient(a, b, c) == orient(a, b, d) == 0
            xa, xb, xc, xd = [points[key][0] for key in keys]
            assert 3*(xd-xc)*(xb-xa) == -(xd-xa)*(xb-xc)
            carriers.add(line(a,b))
            if axis == 0:
                edge = a, b, c
                selected.append(edge)
                origins[edge] = (u, v, k)
    assert len(carriers) == 72 and len(selected) == 36
    kept = order_box(selected, blocks)
    copy = Counter(origins[e][:2] for e in kept)
    assert len(kept) == 4 and 9*max(copy.values()) >= len(kept)
    print('72 fixed-ratio copies of 8 originals; the 36 designated row copies yield a 4-carrier avoiding cell')


def pack_certificates(edges):
    """Remove a witnessed support and both terminal stars, then repeat."""
    remaining = sorted(edges)
    supports, terminals = set(), set()
    while remaining:
        target = None
        for role, labels in enumerate(role_labels(remaining)):
            seen = {}
            for vertex, label in labels.items():
                if label in seen:
                    target = (role, seen[label], vertex)
                    break
                seen[label] = vertex
            if target:
                break
        if not target:
            break
        role, first, second = target
        weights = collision_certificate(remaining, role, first, second)
        boundary = Counter()
        for index, weight in weights.items():
            for r, v in enumerate(remaining[index]):
                boundary[r, v] += (1, 1, -1)[r]*weight
        assert {v:w for v,w in boundary.items() if w} == {(role,first):1, (role,second):-1}
        support = {remaining[index] for index in weights}
        assert support.isdisjoint(supports) and {(role,first),(role,second)}.isdisjoint(terminals)
        supports.update(support)
        terminals.update(((role,first),(role,second)))
        remaining = [edge for edge in remaining if edge not in support and edge[role] not in (first, second)]
    return len(terminals)//2


def required_copy_deletions():
    pins = [(0,0),(1,2),(3,-1)]
    start = (4,7)
    panel = []
    for i, p in enumerate(pins):
        q = pins[i-1]
        mid = tuple(2*b-a for a,b in zip(start,p))
        end = tuple(3*b-2*a for a,b in zip(mid,q))
        panel.extend(((start, mid, p), (end, mid, q)))
        start = end
    def faithful(rows):
        return all(len(set(side.values())) == len(side) for side in role_labels(rows))
    assert not faithful(panel) and all(faithful(panel[:i]+panel[i+1:]) for i in range(6))
    copies = []
    for u,v in product((0,-1,3), repeat=2):
        copies.append([tuple((x+1009*u, y+10007*v) for x,y in edge) for edge in panel])
    edges = [edge for block in copies for edge in block]
    assert len({line(a,b) for a,b,c in edges if orient(a,b,c) == 0}) == 54
    assert pack_certificates(edges) == 9
    assert faithful([edge for block in copies for edge in block[1:]])
    print('54 real translated carriers: exactly 9 deletions needed and 9 independent unit transfers')


def grid_free(q):
    squares = {i*i % q for i in range(q)}
    levels = sorted(set(range(1, q))-squares)[:2]
    edges = set()
    for x in range(q):
        edges.add((x, q+x, 2*q+x))
    for slope in range(1, q):
        for intercept in range(q):
            roots = [x for x in range(q) if (x*x-slope*x-intercept) % q == 0]
            if roots:
                a, b = [(level-intercept)*pow(slope, -1, q) % q for level in levels]
                edges.add((a, q+b, 2*q+min(roots)))
    assert len(edges) == (q*q+2*q-1)//2
    third = {}
    for a, b, c in edges:
        for x,y,z in ((a,b,c),(a,c,b),(b,c,a)):
            assert (x,y) not in third
            third[x,y] = z
    # In any grid the first two disjoint rows are joined by three matching columns.
    # Their three remaining vertices must be distinct and form the third row.
    for first, second in combinations(edges, 2):
        if set(first).isdisjoint(second):
            for matched in permutations(second):
                ends = [third.get(tuple(sorted(pair)), -1) for pair in zip(first, matched)]
                if min(ends) >= 0 and not (set(ends) & (set(first)|set(second))):
                    assert tuple(sorted(ends)) not in edges
    packed = pack_certificates(edges)
    print(f'Pohoata q={q}: {3*q} marks, {len(edges)} edges, no grid, {packed} disjoint certified transfers')


if __name__ == '__main__':
    test_observers()
    original_and_translated()
    required_copy_deletions()
    for prime in (7, 11, 17):
        grid_free(prime)
