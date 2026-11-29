"""Verify selected original carriers and pencil coordinates with integer arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import sys

repo = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(repo / 'green69/quadrangles'), str(repo / 'erdos101/shared-connectors')]
from check_overlap import configuration as outliers, grid, join, on, cubic_rank
from check_shell_walks import configuration as shell


def pencil_check(name, ambient, triples, left, right, ix, outside=()):
    line = {e[:2]: join(*e[:2]) for e in triples}
    assert len(set(line.values())) == len(triples)
    neighbors = Counter(p for e in triples for p in e)
    for e in triples:
        assert set(e) == {p for p in ambient if on(p, line[e[:2]])}
    # The two cyclic permutations give distinct products through the same nine marks.
    pairs = list(zip(ix, ix[1:] + ix[:1]))
    first = [line[left[i], right[j]] for i, j in pairs]
    second = [line[left[j], right[i]] for i, j in pairs]
    assert len(set(first + second)) == 6
    def values(p):
        return tuple(prod(sum(x*y for x, y in zip(p, L)) for L in group)
                     for group in (first, second))
    marks = set(neighbors)
    base = {p for p in marks if values(p) == (0, 0)}
    assert len(base) == 9 and cubic_rank(base) == 8
    regular = marks - base
    def det(p, q):
        a, b = values(p)
        c, d = values(q)
        return a*d-b*c
    ref = next(iter(regular))
    assert all(det(ref, p) == 0 for p in marks)
    assert all(det(ref, p) != 0 for p in outside)
    regular_pairs = sum(a in regular and b in regular for a,b,_ in triples)
    assert regular_pairs > 0 and all(det(a,b) == 0 for a,b,_ in triples)
    assert any(det(ref, (x,y,1)) for x,y in product(range(4),repeat=2))
    # Reconstruct an unpinned cubic using incidence data alone. A translated
    # window contributes nine marks and six distinct original row/column lines.
    by_pair = {(a,b): frozenset((a,b,c)) for a,b,c in triples}
    windows = {}
    for i,j in product(range(len(left)-2),range(len(right)-2)):
        cycle = [(0,1),(1,2),(2,0)]
        keys = [(left[i+x],right[j+y]) for x,y in cycle+[(y,x) for x,y in cycle]]
        if any(key not in by_pair for key in keys):
            continue
        six = [by_pair[key] for key in keys]
        nine = frozenset.union(*six)
        if len(nine) != 9 or any(len(f & g) != 1 for f in six[:3] for g in six[3:]):
            continue
        assert sum(map(len,six[:3])) == len(nine) == sum(map(len,six[3:]))
        assert frozenset.union(*six[:3]) == frozenset.union(*six[3:])
        windows[i,j] = nine
    seed = windows[ix[0],ix[0]]
    extra = by_pair[left[ix[0]],right[ix[0]]] - {left[ix[0]],right[ix[0]]}
    assert len(extra) == 1 and not seed & extra
    known = (seed - {left[ix[0]]}) | extra
    assert len(known) == 9
    rounds = 0
    while True:
        added = set().union(*(w-known for w in windows.values() if len(w-known) == 1))
        if not added:
            break
        known |= added
        rounds += 1
    assert known == marks
    print(f'{name}: nine interpolation marks force {len(known)} core marks '
          f'by eight-of-nine completion in {rounds} rounds.')
    print(f'{name}: {len(ambient)} ambient marks, {len(marks)} in core, '
          f'{len(line)} original exact triples, minimum degree {min(neighbors.values())}, '
          f'{len(line)} matching A-B pairs ({regular_pairs} with both ends off base), '
          f'{len(outside)} specified pins outside the common cubic.')


def main():
    marks, triples = grid(Fraction(2), Fraction(5))
    edges = [e for _, e in triples]
    pencil_check('cyclic grid', marks, edges, marks[:4], marks[4:8], [0,1,2])
    full, prescribed, a, b, p, q, _ = outliers()
    assert all(frozenset(e) in prescribed for e in edges)
    pencil_check('outlier grid', full, edges, a, b, [0,1,2], [p,q])

    m = 32
    def pt(t):
        return t,t**3,1
    left = [pt(10*m+i) for i in range(m)]
    right = [pt(20*m+j) for j in range(m)]
    third = {k: pt(-30*m-k) for k in range(m//2,3*m//2)}
    edges = [(a,b,third[i+j]) for i,a in enumerate(left) for j,b in enumerate(right)
             if i+j in third]
    pencil_check('interval grid', left + right + list(third.values()), edges, left, right,
                 [m//2-1,m//2,m//2+1])

    points, carriers, _ = shell()
    rng = Random(69)
    best = []
    for _ in range(64):
        labels = {p:rng.randrange(4) for p in sorted(points)}
        selected = [e for e in carriers if len({labels[p] for p in e}) == 4]
        if len(selected) > len(best):
            best, color = selected, labels
    assert 32*len(best) >= 3*len(carriers)
    retained = {(*p,1) for p in points if color[p] != 3}
    rows = []
    for e in best:
        L = join((*e[0],1), (*e[1],1))
        rgb = tuple(next(p for p in e if color[p] == i) for i in range(3))
        assert {p for p in retained if on(p, L)} == {(*p,1) for p in rgb}
        rows.append(rgb)
    assert all(len({(e[i],e[j]) for e in rows}) == len(rows) for i,j in combinations(range(3),2))
    print(f'finite shell: {len(points)} original marks, {len(carriers)} original carriers, '
          f'{len(rows)} distinct rainbow exact-three lines among {len(retained)} retained marks.')


if __name__ == '__main__':
    main()
