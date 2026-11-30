"""Check two line-disjoint reconstruction towers, their real deformation and the seed gadget."""
from collections import defaultdict
from itertools import combinations, product
from math import lcm
from fractions import Fraction as Q
from random import Random

from check_two_round_layers import direction, close


def module():
    h = 5
    tags = {}
    x = {}
    edges = [[] for _ in range(2)]
    for i in range(h):
        tags[i] = [12*int(j == i) for j in range(h)]
        x[i] = Q(i, h)
    for color, step in enumerate([1,2]):
        for i in range(h):
            j = (i+step) % h
            side = []
            for sign in [-1,1]:
                k = len(tags)
                b = Q(sign-x[i], x[j]-x[i])
                coords = [12*((1-b)*a+b*c) for a,c in
                          zip([int(s == i) for s in range(h)], [int(s == j) for s in range(h)])]
                assert all(v.denominator == 1 for v in coords)
                tags[k], x[k] = list(map(int,coords)), sign
                side.append(k)
            edges[color].append((i,j,*side))
    assert len(tags) == 25 and len({tuple(v) for v in tags.values()}) == 25
    return tags, x, edges


def line_census(points):
    edges = set()
    for i, p in enumerate(points):
        slopes = defaultdict(list)
        for j in range(i+1,len(points)):
            slopes[direction(p,points[j])].append(j)
        assert all(len(t) <= 3 for t in slopes.values())
        edges.update(frozenset([i,*t]) for t in slopes.values() if len(t) == 3)
    return edges


def towers(shift):
    tags, ratio, edges = module()
    rng = Random(65143)
    def axis():
        return (rng.randrange(1,10**9),rng.randrange(1,10**9))
    def pair_sum(vec, axes):
        return tuple(sum(v*a[j] for v,a in zip(vec,axes)) for j in [0,1])
    top_axes = [axis() for _ in range(5)]
    sub_axes = {k: [axis() for _ in range(5)] for k in range(5,25)}
    time, *data = [axis() for _ in range(5)]
    points, labels = [], {}
    def add(t, k, z=None):
        key = (t,k,z) if z not in [None,0] else (t,k,None)
        if key in labels:
            return labels[key]
        X = ratio[k]
        weights = [1-X]*2+[1+X]*2
        tx, ty = pair_sum(tags[k], top_axes)
        if z is not None:
            h = 0 if X == -1 else 2
            Y = ratio[z]
            weights[h:h+2] = [2*(1-Y),2*(1+Y)]
            offset = [a-b for a,b in zip(tags[z],tags[0])]
            dx, dy = pair_sum(offset, sub_axes[k])
            tx, ty = tx+dx, ty+dy
        values = [2*t+1+int(t==2)*shift, t-1, 3-t, t+4]
        dx, dy = pair_sum([a*b for a,b in zip(weights,values)], data)
        labels[key] = len(points)
        points.append((tx+t*time[0]+dx,ty+t*time[1]+dy))
        return labels[key]
    owned = [set(),set()]
    branches = [set(),set()]
    crowns = [set(),set()]
    first_targets, final_targets = set(),set()
    for t in range(4):
        for c, cycle in enumerate(edges):
            for row in cycle:
                crowns[c].add(frozenset(add(t,v) for v in row))
                final_targets.update(add(t,v) for v in row[:2])
                for k in range(5,25):
                    branches[c].add(frozenset(add(t,k,v) for v in row))
                    first_targets.update(add(t,k,v) for v in row[:2])
                    owned[c].update(add(t,k,v) for v in row[2:])
    assert len(set(points)) == len(points) == 2020 and not owned[0] & owned[1]
    den = lcm(*(Q(a).denominator for p in points for a in p))
    actual = line_census([(int(den*x),int(den*y)) for x,y in points])
    assert not ((branches[0]|crowns[0]) & (branches[1]|crowns[1]))
    for c in [0,1]:
        assert branches[c]|crowns[c] <= actual
        stage = close(owned[c],branches[c])
        assert first_targets <= stage and final_targets <= close(stage,crowns[c])
    target_lines = {frozenset(add(t,k) for t in range(4)) for k in range(5)}
    assert len(target_lines & actual) == (0 if shift else 5)
    print(f'Time-two shift {shift}: {len(points)} real marks, {len(actual)} four-lines, '
          f'{len(first_targets)} intermediate and {len(final_targets)} final marks in both closures, '
          f'{len(target_lines & actual)}/5 target sections intact.')


def gadget():
    Q4 = list(product(range(4), repeat=4))
    axes = [(23147,43133),(73609,89107),(127399,188021),(642337,499349)]
    xy = [tuple(sum(a*v[j] for a,v in zip(p,axes)) for j in range(2)) for p in Q4]
    actual = line_census(xy)
    used = []
    for c in [0,1]:
        own = {i for i,p in enumerate(Q4) if sum(p) % 2 == c}
        lines = set()
        for j in [2*c,2*c+1]:
            groups = defaultdict(set)
            for i,p in enumerate(Q4):
                groups[p[:j]+p[j+1:]].add(i)
            lines.update(map(frozenset,groups.values()))
        assert lines <= actual and len(close(own,lines)) == 256
        used.append(lines)
    assert used[0].isdisjoint(used[1])
    print('256-mark seed gadget: complementary pools recover every mark with disjoint axis lines.')


if __name__ == '__main__':
    towers(0)
    towers(1)
    gadget()
