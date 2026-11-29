"""Exact checks on the old connected fixture and two incompatible interval charts."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from random import Random

from incidence_labels import role_labels
from check_rank import basis, carrier, cusp_union, monomials, tensor

PRIME = 1000003


def pinned_blocks():
    m = 20
    pieces = cusp_union(m)
    offsets = (0, 1, -1, 2, -2, 3, -3, 4)
    ranks = []
    cycle_count = 0
    cycle_offsets = ((0,2), (1,2), (1,0), (2,0), (2,1), (0,1))
    for roles, edges in pieces:
        stars = [[e for e in edges if e[2] == roles[2][m+k]] for k in offsets]
        by_pair = {(a,b):c for a,b,c in edges}
        covered, central = set(), set()
        central_pairs = {(a,b) for star in stars[:3] for a,b,_ in star}
        for i,j in product(range(2*m-1), repeat=2):
            cycle = [(roles[0][i+u], roles[1][j+v]) for u,v in cycle_offsets]
            if not all(pair in by_pair for pair in cycle):
                continue
            colors = [by_pair[pair] for pair in cycle]
            assert colors[:3] == colors[3:] and len(set(colors)) == 3
            covered.update(cycle)
            cycle_count += 1
            if all(pair in central_pairs for pair in cycle):
                central.update(cycle)
        assert central == central_pairs and len(central) == 121
        assert covered == set(by_pair)
        for first, second in combinations(stars, 2):
            assert not has_cycle(first + second)
        first, second = stars[:2]
        for side in (0, 1):
            assert len({e[side] for e in first} & {e[side] for e in second}) == 40
        blocks = [[]]
        for star in stars:
            rows = [tensor(monomials(a, PRIME), monomials(b, PRIME)) for a, b, _ in star]
            blocks.append(basis(blocks[-1] + rows, PRIME, 81))
        ranks.append(blocks)
        assert len(blocks[7]) < 81 and len(blocks[8]) == 81
    for (roles, edges), (other, more) in combinations(pieces, 2):
        a = [e for e in edges if e[2] == roles[2][m]]
        b = [e for e in more if e[2] == other[2][m]]
        assert {e[0] for e in a} & {e[0] for e in b} == {(0, 0)}
        assert not {e[1] for e in a} & {e[1] for e in b}
        assert not has_cycle(a+b)
    print(f'All 3783 original edges occur in {cycle_count} explicit three-pin six-cycles.')
    sizes = [len(x) for x in ranks[0]]
    print('Modular ranks within one cusp piece for 0 through 8 pins:', sizes)
    for allocation in ((2,2,2),(3,2,2),(3,3,2),(8,8,8)):
        total = basis((row for blocks, k in zip(ranks, allocation) for row in blocks[k]), PRIME, 100)
        if allocation == (3,2,2):
            assert len(total) == 100
        print(f'Global rank lower bound for {allocation}: {len(total)}')
    assert len(basis((row for blocks in ranks for row in blocks[-1]), PRIME, 100)) == 100


def has_cycle(edges):
    parent = {}
    def root(v):
        while parent.get(v, v) != v:
            v = parent[v]
        return v
    for a, b, _ in edges:
        left, right = root(a), root(b)
        if left == right:
            return True
        parent[left] = right
    return False


def cross(p, q):
    return (p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0])


def primitive(v):
    g = gcd(*v)
    assert g
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)


def glued_intervals(m=12):
    def point(t):
        return (t, t**3, 1)
    A = [point(10*m+i) for i in range(m)]
    B = [point(30*m+j) for j in range(m)]
    C = [point(-40*m-s) for s in range(2*m-1)]
    original = A+B+C
    # Change between two projective triangle frames with generic diagonal weights.
    source = [A[0], A[1], A[3]]
    dest = [A[0], A[1], A[2]]
    dual = [cross(source[(i+1)%3], source[(i+2)%3]) for i in range(3)]
    rng = Random(10169)
    for _ in range(32):
        scales = [rng.randrange(1, 10000) for _ in range(3)]
        def transform(p):
            coords = [s*sum(x*y for x, y in zip(v,p)) for s,v in zip(scales,dual)]
            return primitive(tuple(sum(coords[i]*dest[i][j] for i in range(3)) for j in range(3)))
        moved = list(map(transform, original))
        old = list(map(primitive, original))
        if set(old) & set(moved) != set(map(primitive,dest)) or any(p[2]==0 for p in moved):
            continue
        points = set(old) | set(moved)
        counts = Counter(primitive(cross(p,q)) for p,q in combinations(points,2))
        lines = set()
        for group in (old,moved):
            for i,j in product(range(m), repeat=2):
                line = primitive(cross(group[i],group[m+j]))
                assert sum(x*y for x,y in zip(line,group[2*m+i+j])) == 0
                lines.add(line)
        if max(counts.values()) == 3 and lines == {line for line, cnt in counts.items() if cnt==3}:
            break
    else:
        raise AssertionError('failed to find an exact generic projectivity')
    tables = [[(group[i], group[m+j], group[2*m+i+j]) for i,j in product(range(m),repeat=2)]
              for group in (old,moved)]
    def class_counts(triples):
        return [len(set(role.values())) for role in role_labels(triples)]
    assert all(class_counts(table) == [m,m,2*m-1] for table in tables)
    assert class_counts(tables[0]+tables[1]) == [1,2,2]
    # All within-role differences of a complete cyclic table are torsion.
    # Passing to the rational row span would incorrectly collapse these roles.
    cyclic = [(i,j,(i+j)%7) for i,j in product(range(7),repeat=2)]
    assert class_counts(cyclic) == [7,7,7]
    assert class_counts(reversed(cyclic)) == [7,7,7]
    assert len(points) == 8*m-5 and len(lines) == 2*m*m
    print(f'Two glued interval tables: {len(points)} rational marks, {len(lines)} distinct '
          'original exact-three lines. The three shared marks force both additive steps to zero.')


if __name__ == '__main__':
    pinned_blocks()
    glued_intervals()
