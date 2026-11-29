"""Exact marked-pencil tests. The four roles have disjoint point labels."""
from itertools import combinations, count, product
from pathlib import Path
import runpy

grid = runpy.run_path(str(Path(__file__).parents[1] / "list-frequency" / "check_grid.py"))


def linked(edges, i, j):
    return {(e[i], e[j]) for e in edges}


def best_frame(edges, require_anchor_sides):
    ab, cd = linked(edges, 0, 1), linked(edges, 2, 3)
    ac, ad = linked(edges, 0, 2), linked(edges, 0, 3)
    bc, bd = linked(edges, 1, 2), linked(edges, 1, 3)
    roles = [set(col) for col in zip(*edges)]
    best, frame = [], None
    for p, q in product(roles[2], roles[3]):
        if require_anchor_sides and (p, q) not in cd:
            continue
        pool = [e for e in edges if e[2] != p and e[3] != q
                and (e[0], p) in ac and (e[0], q) in ad
                and (e[1], p) in bc and (e[1], q) in bd]
        for u, v in product(roles[0], roles[1]):
            anchors = (u, v, p, q)
            if require_anchor_sides and (u, v) not in ab:
                continue
            if not ((u, p) in ac and (u, q) in ad and (v, p) in bc and (v, q) in bd):
                continue
            if any(grid['on'](z, grid['join'](x, y)) for x, y, z in combinations(anchors, 3)):
                continue
            captured = [e for e in pool if e[0] != u and e[1] != v
                        and (u, e[2]) in ac and (v, e[2]) in bc
                        and (u, e[3]) in ad and (v, e[3]) in bd]
            if len(captured) > len(best):
                best, frame = captured, anchors
    return best, frame


def rainbow():
    base, carriers = grid['grid'](grid['Q'](2), grid['Q'](5))
    pairs = [(0,5),(1,6),(2,7),(3,4),(8,13),(9,14),(10,15),(11,12)]
    fourth = {}
    for i, j in pairs:
        fourth[i] = fourth[j] = grid['join'](carriers[i][0], carriers[j][0])
    return [triple + (fourth[i],) for i, (_, triple) in enumerate(carriers)]


def four_rays(m):
    # Exact polar construction from itsrainingmani's issue #63965.
    dual_points = {(1 + (m-b) + 2*(m-c) + 3*(m-d), a+b+c+d)
                   for a,b,c,d in product(range(m+1), repeat=4)}
    return [tuple((1,i,x+i*y) for i in range(4)) for x,y in sorted(dual_points)]


def add_clean_frame(edges):
    """Add four anchors and two private points on each required joining line."""
    points = {p for e in edges for p in e}
    spanned = {grid['join'](a, b) for a, b in combinations(points, 2)}
    anchors = []
    def insert(p):
        spanned.update(grid['join'](q, p) for q in points)
        points.add(p)
    for t in count(1):
        p = (t, t*t, 1)
        if not any(grid['on'](p, line) for line in spanned):
            insert(p)
            anchors.append(p)
            if len(anchors) == 4:
                break
    # A line crosses two different roles. Fill the two other roles in order.
    requests = set(combinations(enumerate(anchors), 2))
    for i, role in enumerate(zip(*edges)):
        for x in set(role):
            for j in ([2, 3] if i < 2 else [0, 1]):
                requests.add(tuple(sorted(((i, x), (j, anchors[j])))))
    colors = {grid['color'](e) for e in edges}
    family = list(edges)
    for (i, x), (j, y) in sorted(requests):
        line = grid['join'](x, y)
        assert sum(grid['on'](p, line) for p in points) == 2
        row = {i: x, j: y}
        for k in sorted({0,1,2,3}.difference(row)):
            for t in count(1):
                p = grid['normalize'](tuple(a + t*b for a,b in zip(x,y)))
                if not p[2] or p in points or any(grid['on'](p, l) for l in spanned if l != line):
                    continue
                if len(row) == 3 and grid['color'](tuple(row.values()) + (p,)) in colors:
                    continue
                insert(p)
                row[k] = p
                break
        edge = tuple(row[k] for k in range(4))
        colors.add(grid['color'](edge))
        family.append(edge)
    assert len(colors) == len(family) and grid['cap'](points) == 4
    for e in [tuple(anchors)] + edges:
        for i in [0,1]:
            for j in [2,3]:
                assert (e[i], anchors[j]) in linked(family, i, j)
                assert (anchors[i], e[j]) in linked(family, i, j)
    assert all((anchors[i], anchors[j]) in linked(family, i, j) for i,j in combinations(range(4),2))
    print('framed fixture:', len(points), 'points,', len(family), 'distinct shapes,',
          len(edges), 'original carriers simultaneously captured')
    assert (len(points), len(family)) == (116, 62)


if __name__ == '__main__':
    edges = rainbow()
    assert grid['cap']({p for e in edges for p in e}) == 4
    assert len({grid['color'](e) for e in edges}) == 16
    for order in [(0,1,2,3), (0,2,1,3), (0,3,1,2)]:
        permuted = [tuple(e[i] for i in order) for e in edges]
        assert not best_frame(permuted, False)[0]
    print('20-point fixture: no clean frame for any of the three prescribed role splits')
    add_clean_frame(edges)
    edges = four_rays(2)
    captured, _ = best_frame(edges, True)
    points = {p for e in edges for p in e}
    print('four rays:', len(points), 'points,', len(edges), 'carriers,',
          len(captured), 'captured, cap', grid['cap'](points))
    assert captured and grid['cap'](points) > 4 and len({grid['color'](e) for e in edges}) == 1
