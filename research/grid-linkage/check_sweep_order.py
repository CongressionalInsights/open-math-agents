"""Exact straight sweep and two allowable-sequence controls. Uses only the standard library."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations

NORMALS = {'R': (0, 1), 'C': (1, 0), 'D': (1, 2), 'E': (2, 1)}


def arrangement(levels, normals=NORMALS, weight=1):
    # Send the old infinity line to t=1. Then x=L*(t-weight*v)/(1-t),
    # y=L*v/(1-t). Substitute in a*x+b*y=k.
    scale = 1000
    lines = {}
    for family, indices in levels.items():
        a, b = normals[family]
        for k in indices:
            lines[family, k] = (Fraction(-k-scale*a, scale*(b-weight*a)),
                                Fraction(k, scale*(b-weight*a)))
    return lines


def vertices(lines):
    events = defaultdict(set)
    for i, j in combinations(lines, 2):
        a, b = lines[i]
        c, d = lines[j]
        t = (d-b)/(a-c)
        events[t, a*t+b].update([i, j])
    return events


def finite_ranks(events, ordered_pairs):
    vertex = {}
    for position, wires in events.items():
        if position[0] == 1:
            continue
        rows = [k for f, k in wires if f == 'R']
        cols = [k for f, k in wires if f == 'C']
        if rows and cols:
            vertex[rows[0], cols[0]] = position
    rank = {}
    for earlier, later in ordered_pairs:
        x, y = vertex[earlier], vertex[later]
        assert x[0] == y[0] and events[x].isdisjoint(events[y])
        assert len(events[x]) == len(events[y]) == 4
        assert x not in rank and y not in rank
        rank[x], rank[y] = -1, 1
    return rank


def verify(lines, events, ordered_pairs, probe, *, resolve, shifted_family=None):
    rank = finite_ranks(events, ordered_pairs)
    # The rational shear gives actual straight crossing abscissas.
    shear = Fraction(1, 100_000)
    assert all(1 + shear*a > 0 for a, _ in lines.values())
    straight_time = {p: p[0]+shear*p[1] for p in events}
    ordered = sorted(events, key=straight_time.get)
    assert len(set(straight_time.values())) == len(events)
    assert [p[0] for p in ordered] == sorted(p[0] for p in ordered)
    if resolve or ordered_pairs:
        ordered.sort(key=lambda p: (p[0], rank.get(p, 0), p[1]))
    initial = sorted(lines, key=lambda w: lines[w][0], reverse=True)
    live = initial[:]
    used = set()
    moves = []
    def reverse(wires):
        assert 2 <= len(wires) <= 4
        start = min(live.index(w) for w in wires)
        block = live[start:start+len(wires)]
        assert set(block) == set(wires)
        for pair in combinations(block, 2):
            edge = frozenset(pair)
            assert edge not in used
            used.add(edge)
        live[start:start+len(wires)] = reversed(block)
        moves.append(frozenset(block))
    for p in ordered:
        wires = events[p]
        if p[0] != 1 or not resolve:
            reverse(wires)
            continue
        local = [w for w in live if w in wires]
        for family, k in local:
            if k % 4 == (0 if family == shifted_family else 3):
                block = {(family, k+i) for i in range(4)}
                if block <= wires:
                    reverse(block)
        # Complete the reversal, crossing each remaining pair once.
        for count, target in enumerate(reversed(local)):
            slot = min(live.index(w) for w in wires) + count
            while live[slot] != target:
                position = live.index(target)
                reverse(live[position-1:position+1])
    assert live == initial[::-1] and len(used) == len(lines)*(len(lines)-1)//2
    when = {pair: i for i, move in enumerate(moves) for pair in
            (frozenset(p) for p in combinations(move, 2))}
    def time(i,j):
        pair = frozenset([('R',i), ('C',j)])
        assert len(moves[when[pair]]) == 4
        return when[pair]
    for a,b in probe:
        i,j,k = a-1,a,a+1
        u,v,w = b-1,b,b+1
        assert max(time(r,c) for r,c in [(i,v),(j,u),(j,w),(k,v),(i,w),(k,u)]) < min(
            when[frozenset([('R',i),('R',k)])], when[frozenset([('C',u),('C',w)])])
        assert moves[when[frozenset([('R',i),('R',k)])]] == frozenset(('R',x) for x in range(i,i+4))
        assert moves[when[frozenset([('C',u),('C',w)])]] == frozenset(('C',x) for x in range(u,u+4))
        assert time(i,v) < time(j,u) and time(j,w) < time(k,v)
        assert (time(i,w) < time(k,u)) == (not ordered_pairs)
    return Counter(map(len, moves)), moves


def priorities(a,b):
    return [((a-1,b),(a,b-1)), ((a,b+1),(a+1,b)), ((a+1,b-1),(a-1,b+1))]


if __name__ == '__main__':
    levels = {'R': range(-1,3), 'C': range(-1,3), 'D': [-2,-1,1,2], 'E': [-2,-1,1,2]}
    lines = arrangement(levels)
    events = vertices(lines)
    straight, original = verify(lines, events, [], [(0,0)], resolve=False)
    abstract, reordered = verify(lines, events, priorities(0,0), [(0,0)], resolve=False)
    assert straight == abstract and set(original) == set(reordered)
    for wire in lines:
        assert [e for e in original if wire in e] == [e for e in reordered if wire in e]
    print('16 wires: identical incidence sets, opposite third comparison;', dict(straight))
    h = 10
    lines = arrangement({f: range(-h,h+1) for f in NORMALS})
    events = vertices(lines)
    centers = [(a,b) for a in range(-h,h+1) for b in range(-h,h+1)
               if a%4 == b%4 == 0 and max(abs(a),abs(b)) <= h-2
               and max(abs(a+2*b),abs(2*a+b)) <= h-3]
    orders = [pair for a,b in centers for pair in priorities(a,b)]
    counts, _ = verify(lines, events, orders, centers, resolve=True)
    print(len(lines), 'wires,', counts[4], 'fourfold moves,', len(centers),
          'violating templates; all', len(lines)*(len(lines)-1)//2, 'wire pairs checked')

    # The three wires joining reciprocal mixed vertices are x+y=constant.
    # Offset their four-wire blocks so a straight realization would force a fifth wire.
    normals = {**NORMALS, 'D': (1, 1), 'E': (1, 2)}
    lines = arrangement({f: range(-h,h+1) for f in normals}, normals, weight=3)
    events = vertices(lines)
    counts, moves = verify(lines, events, [], [], resolve=True, shifted_family='D')
    through = {frozenset(pair): event for event in moves for pair in combinations(event, 2)}
    for a,b in centers:
        assert through[frozenset([('R',a-1), ('R',a+1)])] == frozenset(
            ('R',a+i) for i in (-1,0,1,2))
        assert through[frozenset([('C',b-1), ('C',b+1)])] == frozenset(
            ('C',b+i) for i in (-1,0,1,2))
        for i,j in combinations((-1,0,1),2):
            for row,col in [(a+i,b+j), (a+j,b+i)]:
                assert through[frozenset([('R',row),('C',col)])] == frozenset([
                    ('R',row), ('C',col), ('D',a+b+i+j), ('E',col+2*row)])
        first, second, third = [('D',a+b+i) for i in (0,1,-1)]
        forced = through[frozenset([first,second])]
        assert len(forced) == 4 and third not in forced
    print(len(centers), 'dual Pappus contradictions at occupied fourfold vertices;',
          counts[4], 'fourfold moves in this incidence-only control')
