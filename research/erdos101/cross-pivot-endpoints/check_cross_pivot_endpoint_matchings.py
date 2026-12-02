"""Exact real carrier and finite-field checks for marked cross-pivot paths."""

from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
import sympy as sp


def routes(table, root, start, terminal_role, first_role):
    """Group actual two-step routes by terminal original mark."""
    root_return = {marks[first_role]: col for (row, col), marks in table.items() if row == root}
    columns = defaultdict(list)
    for (row, col), outputs in table.items():
        columns[col].append((row, outputs))
    paths = defaultdict(set)
    for partner, first in columns[start]:
        if partner == root or first[first_role] not in root_return:
            continue
        via = root_return[first[first_role]]
        for last, outputs in columns[via]:
            if last not in (partner, root):
                paths[outputs[terminal_role]].add((partner, last))
    return paths


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def rational_control():
    # A punctured three-by-three grid. The two different pivots b and e are
    # the marks on the carriers that would meet at the missing grid corner.
    p = {key: tuple(map(Fraction, xy)) for key, xy in {
        'a': (0, 3), 'b': (13, 0), 'c': (2, 11), 'e': (7, 17),
        'u': (2, 0), 'p': (0, 0), 'w': (7, 3), 'q': (2, 3),
        'v': (0, 11), 'd': (7, 11)}.items()}
    seen = set(p.values())

    def new_mark(x, y):
        for t in range(2, 10000):
            r = tuple(a+t*(b-a) for a, b in zip(x, y))
            if r not in seen and all(area(s, v, r) != 0 or
                                     (area(x, y, s) == area(x, y, v) == 0)
                                     for s, v in combinations(seen, 2)):
                seen.add(r)
                return r
        raise AssertionError("No fresh rational mark was found")

    triples = [('b','u','p'), ('a','v','p'), ('c','v','d'),
               ('c','u','q'), ('a','w','q'), ('e','w','d'),
               ('a','u','z'), ('b','w','f')]
    records, intended = {}, set()
    for row, col, name in triples:
        anchor, column = p[row], p[col]
        if name not in p:
            p[name] = new_mark(anchor, column)
        fourth = new_mark(anchor, column)
        assert area(anchor, column, p[name]) == area(anchor, column, fourth) == 0
        records[row, col] = (p[name], fourth)
        intended.add(frozenset((anchor, column, p[name], fourth)))
    all_lines = {frozenset(r for r in seen if area(x, y, r) == 0)
                 for x, y in combinations(seen, 2)}
    assert max(map(len, all_lines)) == 4
    assert {line for line in all_lines if len(line) == 4} == intended

    fixed_tie = chain = 0
    for choice in product(range(2), repeat=len(records)):
        selected = {key: (out[bit],) for (key, out), bit in zip(records.items(), choice)}
        ends = routes(selected, 'a', 'u', 0, 0)
        paired = any(('b','c') in pairs and ('c','e') in pairs for pairs in ends.values())
        assert not any(('b','c') in pairs and ('c','b') in pairs for pairs in ends.values())
        chain += paired
        # Form all genuine displacement equations at this root with the same
        # global selection on both uses of a carrier.
        output_list = sorted({item for outputs in selected.values() for item in outputs})
        rows = ['b','c','e']
        equations = []
        for (row, col), (x,) in selected.items():
            if row == 'a' or ('a', col) not in selected:
                continue
            (root_mark,) = selected['a', col]
            v = [0]*(len(output_list)+len(rows))
            v[output_list.index(x)] += 1
            v[output_list.index(root_mark)] -= 1
            v[len(output_list)+rows.index(row)] -= 1
            equations.append(v)
        kernel = sp.Matrix(equations).nullspace()
        forced = all(point[len(output_list)] == point[len(output_list)+2] for point in kernel)
        assert forced == paired
        fixed_tie += forced
    assert chain == fixed_tie == 4
    print(f"Real control: {len(seen)} rational marks, eight actual four-point lines, no five "
          f"collinear. Exactly {chain}/256 global output choices force the b,e row tie "
          "and witness the nonreversing b,c / c,e chain.")


def field_control(p, all_starts):
    rows = tuple(range(2, 2+p//8))
    columns = sorted(set(range(p))-{(s+t) % p for s in rows for t in rows})
    def mark(s, col, k):
        return (k, ((1-k+k*s)*col-k*s*s) % p)
    def pivot(s):
        inverse = pow((1-s) % p, -1, p)
        return inverse, -s*s*inverse % p
    points = {pivot(s) for s in rows}
    points.update((0, col) for col in columns)
    points.update(product((1, 2), range(p)))
    table = {(s, col): (mark(s, col, 1), mark(s, col, 2)) for s, col in product(rows, columns)}
    for (s, col), outputs in table.items():
        anchor = pivot(s)
        assert all(area(anchor, (0,col), z) % p == 0 for z in outputs)
    # Every nonvertical line is indexed by its slope and intercept. This
    # census checks the marked cap throughout the plane away from three rails.
    for slope in range(p):
        counts = Counter((y-slope*x) % p for x, y in points)
        assert max(counts.values()) <= 4
        for s in rows:
            col = (slope+s*s)*pow(s-1, -1, p) % p
            if col in columns:
                assert counts[col] == 4
    vertical = Counter(x for x,y in points)
    assert {x for x in vertical if vertical[x] > 4} == {0, 1, 2}
    a, b = rows[:2]
    # Compute returns only by lookup of the actual, tagged points.
    root_return = [{out[k]: u for (s,u),out in table.items() if s == a} for k in (0,1)]
    hits = Counter()
    least_joint_domain = len(columns)
    for c in rows[2:]:
        for sigma, tau in product((0,1), repeat=2):
            joint = 0
            for u in columns:
                v = root_return[sigma].get(table[b,u][sigma])
                w = root_return[tau].get(table[c,u][tau])
                if v is None or w is None:
                    continue
                joint += 1
                for rho in (0,1):
                    if table[c,v][rho] == table[b,w][rho]:
                        hits[c,sigma,tau,rho] += 1
            least_joint_domain = min(least_joint_domain, joint)
    assert least_joint_domain >= p-3*(p-len(columns))
    for (c,sigma,tau,rho),count in hits.items():
        assert (sigma,tau,rho) not in ((0,0,0),(1,1,1)) and count <= 1
    assert all(sum(hits[c,s,t,r] for s,t,r in product((0,1),repeat=3)) <= 6 for c in rows[2:])
    stats = Counter()
    if all_starts:
        tied = {row: {row} for row in rows if row != a}
        for u in columns:
            fibers = routes(table, a, u, 0, 0)
            terminal = {}
            alternatives_at_fourth = defaultdict(list)
            for d, pairs in fibers.items():
                g = dict(pairs)
                assert len(g) == len(set(g.values())) == len(pairs)
                for first, middle in g.items():
                    v = root_return[0][table[first,u][0]]
                    fourth = table[middle,v][1]
                    assert (d, fourth) not in terminal
                    terminal[d,fourth] = first, middle
                    alternatives_at_fourth[fourth].append(d)
                    if middle in g:
                        outer = g[middle]
                        merged = tied[first] | tied[outer]
                        for row in merged:
                            tied[row] = merged
                stats['routes'] += len(g)
                stats['nonreciprocal_chains'] += sum(c in g and g[c] != s for s,c in g.items())
                stats['reciprocal'] += sum(c in g and g[c] == s for s,c in g.items())
                stats['endpoint_cells_with_alternatives'] += len(g) >= 2
            stats['endpoint_cells'] += len(fibers)
            common = defaultdict(list)
            for fourth, outputs in alternatives_at_fourth.items():
                for x, z in combinations(sorted(outputs), 2):
                    common[x,z].append(fourth)
            for (x,z), shared in common.items():
                for y,w in combinations(shared, 2):
                    stats['terminal_rectangles'] += 1
                    tags = [terminal[edge] for edge in ((x,y), (x,w), (z,y), (z,w))]
                    stats['rectangles_with_eight_pivots'] += len(set().union(*map(set, tags))) == 8
        assert stats['nonreciprocal_chains'] > 0 and stats['reciprocal'] == 0
        assert stats['rectangles_with_eight_pivots'] > 0
        stats['largest_forced_tie_class'] = max(map(len, tied.values()))
        assert stats['largest_forced_tie_class'] == len(rows)-1
    print(f"F_{p} control: {len(points)} marks, {len(table)} selected four-point lines, three "
          f"long support lines. At fixed a={a}, b={b}, the minimum joint domain across partners "
          f"and first choices is {least_joint_domain}; {sum(hits.values())} coincident "
          f"branch/start records across all {len(rows)-2} other partners.")
    if all_starts:
        print("Fixed first output role at this root:", dict(sorted(stats.items())))


if __name__ == '__main__':
    rational_control()
    field_control(97, False)
    field_control(257, True)
