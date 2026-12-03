"""Exact controls for two neighboring pivots. Run with the Python standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import ceil
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / 'corridor-interpolation'))
from check_corridor_interpolation import PRIME, all_lines, cubic_kernel, cubic_row, dot, primitive, secants


def eligible_patch(base, p, q, spokes, allowed):
    """One clean certificate from genuine records in a cap-three set."""
    if not set(base) <= allowed:
        return None
    at_p = [s for s in spokes[p] if s.isdisjoint(base) and s <= allowed]
    at_q = [s for s in spokes[q] if s.isdisjoint(base) and s <= allowed]
    for a, b in combinations(at_p, 2):
        for c in at_q:
            ids = set(base) | a | b | c
            if len(ids) == 9:
                return tuple(sorted(ids))
    return None


def component_sizes(graph):
    unseen = set(graph)
    sizes = []
    tree_degrees = []
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        queue = [start]
        degree = defaultdict(int)
        for v in queue:
            for w in sorted(graph[v] & unseen):
                unseen.remove(w)
                queue.append(w)
                degree[v] += 1
                degree[w] += 1
        assert len({p for p, label in queue}) == len(queue)
        sizes.append(len(queue))
        tree_degrees.append(max(degree.values(), default=0))
    return sorted(sizes), sorted(tree_degrees)


def replacements(base, p, q, primary, secondary, spokes, rows):
    """Refit both ends of a single-spoke replacement over the rationals."""
    frame = set(base) | primary | secondary
    if len(frame) != 7:
        return None
    labels = []
    for v in (p,q):
        local = []
        for pair in spokes[v]:
            if pair.isdisjoint(frame):
                rank, form = cubic_kernel([rows[i] for i in frame | pair], modular=False)
                assert rank == 9
                local.append((pair,form))
        labels.append(local)
    tested = passed = 0
    for (a,f),(b,g) in product(*labels):
        if a.isdisjoint(b):
            tested += 1
            passed += (f == g)
    return dict(tested=tested, passed=passed)


def box_controls(copies, m=4):
    # No ordering or factor labels are available to fitting, scoring or certification.
    digits = range(-m, m+1)
    values = sorted({a+(8*m+3)*b for a, b in product(digits, repeat=2)})
    curves = [{(t, t**3, 1) for t in values}]
    if copies == 2:
        curves.append({(t, 2*t**3+10**12*t, 1) for t in values})
    points = sorted(set.union(*curves))
    Random(731496).shuffle(points)
    rows = list(map(cubic_row, points))
    modular_rows = [tuple(c % PRIME for c in row) for row in rows]
    universe = set(range(len(points)))
    triples = sorted(all_lines(points))
    spokes = defaultdict(list)
    for triple in triples:
        for p in triple:
            spokes[p].append(frozenset(set(triple)-{p}))
    assert all(len({i for s in v for i in s}) == 2*len(v) for v in spokes.values())
    # Propose one fit per oriented baseline pair. Use modular nonvanishing for
    # rank and rejection only. Every retained form and support is rational.
    proposals = 0
    modular_support = {}
    by_signature = defaultdict(list)
    exact_points = {}
    lists = defaultdict(set)
    for base in triples:
        for p, q in permutations(base, 2):
            seed = eligible_patch(base, p, q, spokes, universe)
            if seed is None:
                continue
            proposals += 1
            rank, key = cubic_kernel([modular_rows[i] for i in seed])
            assert rank == 9
            if key not in modular_support:
                modular_support[key] = {i for i in universe if dot(key, modular_rows[i]) % PRIME == 0}
            keep = [v for v in (p,q) if sum(s <= modular_support[key] for s in spokes[v]) >= 9]
            if not keep:
                continue
            form = next((f for f in by_signature[key] if set(seed) <= exact_points[f]), None)
            if form is None:
                rank, form = cubic_kernel([rows[i] for i in seed], modular=False)
                assert rank == 9 and form is not None
                by_signature[key].append(form)
                exact_points[form] = {i for i in universe if dot(form, rows[i]) == 0}
            for v in keep:
                if sum(s <= exact_points[form] for s in spokes[v]) >= 9:
                    lists[v].add(form)
    initial_slots = sum(map(len,lists.values()))
    offers = defaultdict(set)
    for base in triples:
        for p,q in permutations(base,2):
            for f in lists[p]:
                if set(base) <= exact_points[f] and sum(s <= exact_points[f] for s in spokes[q]) >= 9:
                    offers[q].add(f)
    for p, fs in offers.items():
        lists[p].update(fs)
    # Inspect both outcomes on seven-point frames along one baseline. Counts
    # are exhaustive within each retained frame, not across all baselines.
    center = max(universe, key=lambda p: len(spokes[p]))
    base = next(row for row in triples if center in row)
    q = next(p for p in base if p != center)
    frames = {}
    for a,b in product(spokes[center],spokes[q]):
        if a.isdisjoint(base) and b.isdisjoint(base):
            report = replacements(base,center,q,a,b,spokes,rows)
            if report and report['tested']:
                bucket = 'has_agreement' if report['passed'] else 'no_agreement'
                frames.setdefault(bucket,report)
                if len(frames) == copies:
                    break
    assert 'has_agreement' in frames and len(frames) == copies
    # Consult the construction only for the independent assertions about recovery.
    recovered = {frozenset(points[i] for i in exact_points[f]) for fs in lists.values() for f in fs}
    assert recovered == {frozenset(c) for c in curves}
    graph = {(p, f): set() for p, fs in lists.items() for f in fs}
    e = rejected = 0
    for base in triples:
        for p, q in combinations(base, 2):
            certified = False
            for f, g in product(lists[p], lists[q]):
                shared = exact_points[f] & exact_points[g]
                seed = eligible_patch(base, p, q, spokes, shared)
                if seed is None:
                    rejected += 1
                    continue
                assert f == g
                graph[p, f].add((q, g))
                graph[q, g].add((p, f))
                certified = True
            e += certified
    sizes, branching = component_sizes(graph)
    assert e == 3*len(triples) and sizes == [len(values)]*copies
    assert branching[0] > 2 and (rejected > 0) == (copies == 2)
    return dict(marks=len(points), cap=3, genuine_triples=len(triples), mixed_fits_tested=proposals,
                initial_local_slots=initial_slots, local_list_slots=len(graph), certified_pivot_pairs=e, rejected_list_comparisons=rejected,
                list_bound_marks=1+ceil(Q(2*e, len(graph))), component_mark_counts=sizes,
                spanning_forest_edges=sum(s-1 for s in sizes), forest_max_degrees=branching,
                fixed_frame_replacements=frames)


def sparse_frame():
    rng = Random(36942)
    p,q,r = (1,0,0),(0,1,0),(1,1,0)
    points = [p,q,r,(2,0,1),(3,0,1),(0,5,1),(0,7,1)]
    slots = [[], []]
    for side in range(2):
        for i in range(1, 9):
            a,b = rng.sample(range(2000, 70000), 2)
            s = i+10
            pair = [(a,s,1),(b,s,1)] if side == 0 else [(s,a,1),(s,b,1)]
            points.extend(pair)
            slots[side].append(pair)
    triples = [row for row in secants(points).values() if len(row) >= 3]
    assert len(triples) == 19 and all(len(row) == 3 for row in triples)
    def lift(point):
        x,y,_ = point
        return x-y, (1-Q((x-2)*(x-3),6)-Q((y-5)*(y-7),35))/(x*y)
    keys = [set(),set()]
    for side in range(2):
        for pair in slots[side]:
            (t,w),(u,v) = map(lift,pair)
            slope = (w-v)/(t-u)
            key = (w-slope*t,slope)
            keys[side].add(key)
            rank, form = cubic_kernel([cubic_row(v) for v in points[:7]+pair], modular=False)
            assert rank == 9 and sum(dot(form,cubic_row(v)) == 0 for v in points) == 9
    assert [len(v) for v in keys] == [8,8] and keys[0].isdisjoint(keys[1])
    return dict(marks=len(points), cap=3, triples=len(triples), clean_extensions_per_pivot=[8,8],
                cross_replacements=64, agreeing_replacements=0, largest_tested_fit=9)


def exceptional_fibers():
    base = [(1,0,0),(0,1,0),(1,1,0),(5,0,1),(-5,0,1),(0,5,1),(0,-5,1)]
    rank, form = cubic_kernel([cubic_row(p) for p in base+[(4,3,1),(-4,3,1)]], modular=False)
    assert rank == 9
    # The nonzero candidate Z*(X^2+Y^2-25*Z^2) already passes all nine equations.
    assert all(z*(x*x+y*y-25*z*z) == 0 for x,y,z in base+[(4,3,1),(-4,3,1)])
    def lift(x,y):
        return x-y, Q(x*x+y*y-25,25*x*y)
    for t in (-5,5):
        assert {lift(y+t,y) for y in range(8,18)} == {(t,Q(2,25))}
    assert lift(4,3) == lift(-3,-4) == (1,0)
    return dict(cubic_kernel_rank=rank, unique_cubic='Z*(X^2+Y^2-25*Z^2)',
                contracted_fibers=[-5,5], ordinary_fiber_with_two_preimages=1)


def plus(u,v):
    return tuple(a+b for a,b in zip(u,v))


def minus(u,v):
    return tuple(a-b for a,b in zip(u,v))


def scale(c,v):
    return tuple(c*a for a in v)


def mv(A,v):
    return tuple(dot(row,v) for row in A)


def mm(A,B):
    return tuple(tuple(dot(row,col) for col in zip(*B)) for row in A)


def affine_at(f, v):
    A,b = f
    return plus(mv(A,v),b)


def derivative(x):
    d = (x-1)**2
    return (tuple(scale(1/d,(-x-d,x*x+d))),tuple(scale(1/d,(-1-d,x+d))))


def actual_map(A, chain):
    s,t,u = chain
    delta = mv(A,minus(t,s))
    i = next(i for i,a in enumerate(delta) if a)
    k = (u[i]-t[i])/delta[i]
    linear = tuple(scale(k, row) for row in A)
    result = (linear,minus(t,mv(linear,s)))
    assert k and (affine_at(result,s),affine_at(result,t)) == (t,u)
    return result


def fixed_gap():
    ratios = [Q(6,5),Q(5,4),Q(3,2),Q(2),Q(5,2),Q(7)]
    for x in ratios:
        a = 1/(x-1)
        b = a+1
        A,B = ((0,a*(a-b)),(1,-b)),((0,b*(b-a)),(1,-a))
        J = ((0,-1),(1,0))
        assert b/a == x and mm(J,mm(B,A)) == tuple(scale(a-b,r) for r in mm(A,B))
    return dict(cross_ratios=list(map(str,ratios)), common_line_action='z -> -1/z')


def capped_corridor():
    rng = Random(1869127)
    marks = [(0,0,1),(1,0,1),(3,0,1),(5,0,1)]
    x = Q(6,5)
    A, B = ((x-1,1),(0,1)), ((x,0),(x,1-x))
    D = derivative(x)
    assert mm(D,mm(B,A)) == mm(A,B) and mm(D,D) == ((-1,0),(0,-1))
    images = [D[0][i]/D[1][i] for i in (0,1)]
    assert 1 < images[0] < images[1] < x
    assert mv(D,(1,1))[0] == x*mv(D,(1,1))[1] and mv(D,(x,1))[0] == mv(D,(x,1))[1]
    maps = [[],[]]
    finite = set()
    for pivot, base_matrix in enumerate((A,B)):
        for j in range(8):
            slope = rng.randrange(2000, 70000) * (-1 if pivot else 1)
            xs = [Q(t) + Q(rng.randrange(-70,71),997) for t in (1-pivot,3,5)]
            chain = []
            for t in xs:
                y = slope*(t-pivot)
                marks.append(primitive((t.numerator*y.denominator, y.numerator*t.denominator,
                                        t.denominator*y.denominator)))
                chain.append((3*(t-1)/y, 2*t/y))
            finite.update(chain)
            maps[pivot].append(actual_map(base_matrix,chain))
    rich = [v for v in secants(marks).values() if len(v) >= 3]
    assert len(rich) == 17 and all(len(v) == 4 for v in rich)
    centers = set()
    for f,g in product(*maps):
        v = minus(affine_at(f,g[1]),mv(D,affine_at(g,f[1])))
        C = (D,v)
        center = scale(Q(1,2),plus(v,mv(D,v)))
        assert mm(D,mm(g[0],f[0])) == mm(f[0],g[0]) and affine_at(C,center) == center
        assert all(affine_at(C,w) not in finite for w in finite)
        assert all(affine_at(C,affine_at(C,w)) == minus(scale(2,center),w) for w in finite)
        centers.add(center)
    assert len(centers) == 64
    return dict(marks=len(marks), global_cap=4, complete_balanced_lines=len(rich),
                independent_auxiliary_choices=[8,8], commutators=64, distinct_centers=len(centers),
                off_baseline_marked_transfers=0, baseline_cross_ratio=str(x),
                interior_unmarked_images=list(map(str,images)))


def main():
    print(json.dumps(dict(one_box=box_controls(1), joined_boxes=box_controls(2),
                          sparse_frame=sparse_frame(), exceptional_fibers=exceptional_fibers(),
                          fixed_gap=fixed_gap(), complete_corridor=capped_corridor()),
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
