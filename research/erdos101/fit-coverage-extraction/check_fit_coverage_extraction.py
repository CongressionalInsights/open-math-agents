"""Exact arithmetic for the marked-fit obstruction and reciprocal subrow extraction."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from random import Random
import json
import sys

here = Path(__file__).resolve().parent
sys.path.append(str(here.parent / "multibase-rank-five"))
from check_multibase_rank_five import (
    all_rich_lines, compatible_bases, cross, dot, dyad, echelon, integer_point,
    pairing_poles, polar_at, primitive,
)


def four_station_obstruction():
    # Each Gram class is fixed before projection. Use small integer coefficients
    # for this instance and check every projected pair-line and pencil map.
    digits = list(product(range(2), repeat=6))
    coeffs = Random(10169).sample(range(1, 10000019), 14)

    def project(station, height):
        vec = (station, *height)
        return (dot(coeffs[:7], vec), dot(coeffs[7:], vec), 1)

    records = []
    for r, u in product(digits, repeat=2):
        if (dot(r,r), dot(u,u), dot(r,u)) != (2,3,1):
            continue
        record = (project(-1, [-6*x for x in r]), project(0, [5*y for y in u]),
                  project(5, [30*(x+y) for x,y in zip(r,u)]),
                  project(10, [60*x+55*y for x,y in zip(r,u)]))
        records.append(tuple(primitive(v) for v in record))
    layers = [set(layer) for layer in zip(*records)]
    marks = set.union(*layers)
    rich = all_rich_lines(marks)
    cap = max(map(len, rich.values()))
    full = {line: pts for line, pts in rich.items() if len(pts) == 4}
    named = {cross(p,q): {p,q,r,s} for p,q,r,s in records}
    assert cap == 4 and len(marks) == sum(map(len, layers))
    assert len(named) == len(records) == 180
    assert all(full[line] == group for line, group in named.items())
    fits = compatible_bases(marks, [sorted(group) for group in full.values()])
    assert fits["best_carriers_at_one_map"] == 1
    assert fits["pairs_with_a_shared_base"] == 0
    poles = pairing_poles((-1,0,5,10))
    assert set(poles) == {(Fraction(25,8), Fraction(825,64)), (Fraction(-5,2), Fraction(75,4)),
                          (Fraction(5,6), Fraction(-275,36))}
    # The two positive residues represent distinct square classes 33 and 3.
    assert Fraction(825,64) == 33*Fraction(5,8)**2
    assert Fraction(75,4) == 3*Fraction(5,2)**2
    return dict(marks=len(marks), station_sizes=list(map(len,layers)), cap=cap, named_lines=len(named),
                all_four_mark_lines=len(full), distinct_fitted_base_maps=2*(len(marks)-4)*len(full),
                max_carriers_at_one_map=1, map_carrier_pair_collisions=0)


def paired_rows(triples):
    rows = defaultdict(dict)
    for triple in triples:
        for a in triple:
            b,c = sorted(triple - {a})
            rows[a][(b,c)] = dyad(b,c)
    return rows


def largest_four_subrow(pairs, prime=1000003):
    """Find all largest rank-four subsets modulo a prime and confirm the winner over Q."""
    keys = tuple(pairs)
    values = list(pairs.values())
    assert echelon(values,prime)[0] == 5
    spaces = set()
    largest = set()
    size = 0
    for four in combinations(values,4):
        rank, basis = echelon(four,prime)
        if rank != 4:
            continue
        space = tuple(tuple(v) for v in basis)
        if space in spaces:
            continue
        spaces.add(space)
        group = frozenset(pair for pair,row in pairs.items() if all(dot(row,v)%prime == 0 for v in basis))
        if len(group) > size:
            size = len(group)
            largest = {group}
        elif len(group) == size:
            largest.add(group)
    assert len(largest) == 1
    winner, = largest
    assert echelon([pairs[pair] for pair in keys if pair in winner])[0] == 4
    return winner


def mate_vector(a, form, p):
    linear, quadratic = dot(dyad(a,p), form), dot(dyad(p,p), form)
    return tuple(linear*x-quadratic*y for x,y in zip(p,a))


def detector_rows(anchors, forms, p):
    return [dyad(a,mate_vector(a,forms[a],p)) for a in anchors]


def observed_anchors(rows, forms, probe):
    """Choose six independent anchors with many common neighbors inside the measured graph."""
    neighbors = {a: {p for pair in cells for p in pair} for a,cells in rows.items()}
    order = {p:i for i,p in enumerate(sorted(rows))}
    masks = {a: sum(1 << order[p] for p in group) for a,group in neighbors.items()}
    witness = min(rows, key=lambda a: (-len(neighbors[a]), a))
    best = ()
    score = 0
    for six in combinations(sorted(neighbors[witness]),6):
        shared = masks[six[0]]
        for a in six[1:]:
            shared &= masks[a]
        count = shared.bit_count()
        if count > score and echelon(detector_rows(six,forms,probe),1000003)[0] == 6:
            best,score = six,count
    assert best
    return best, set.intersection(*(neighbors[a] for a in best))


def symmetric_triple(a,b,c):
    return [sum(a[i]*b[j]*c[k] for i,j,k in set(permutations(idx)))
            for idx in combinations_with_replacement(range(3),3)]


def three_rich_layers(m=12):
    origin = (Fraction(7,3), Fraction(23,5))
    scales = (1,2,5)
    indices = [i for i in range(-m,m+1) if i]
    points = {(k,t): integer_point((origin[0]+k*(t-origin[0]),
                                     origin[1]+k*(t**3-origin[1]),1))
              for k,t in product(scales,indices)}
    marks = set(points.values())
    assert len(marks) == 6*m
    rich = all_rich_lines(marks)
    triples = {frozenset(g) for g in rich.values()}
    assert max(map(len,triples)) == 3
    within = {frozenset(points[k,t] for t in tri)
              for k in scales for tri in combinations(indices,3) if sum(tri) == 0}
    crossings = {frozenset(points[k,t] for k in scales) for t in indices}
    assert triples == within | crossings
    rows = paired_rows(triples)
    forms = {}
    recovered = defaultdict(int)
    degrees = []
    for a, pairs in rows.items():
        rank, basis = echelon(list(pairs.values()))
        assert rank == 5
        form = integer_point(basis[0])
        assert dot(dyad(a,a),form) != 0 and all(dot(row,form)==0 for row in pairs.values())
        forms[a] = form
        degrees.append(len(pairs))
        for pair in largest_four_subrow(pairs):
            recovered[frozenset((a,*pair))] += 1
    # Only here do we compare the unlabeled computation to the generating labels.
    assert set(recovered) == within and set(recovered.values()) == {3}
    tensor_rank = echelon([symmetric_triple(*sorted(tri)) for tri in triples])[0]
    assert tensor_rank == 10

    probe = (1,2,1)
    anchors,common = observed_anchors(rows,forms,probe)
    layer, = {k for (k,t),p in points.items() if p in anchors}
    assert all(p in {points[layer,t] for t in indices} for p in common)
    assert echelon(detector_rows(anchors,forms,probe))[0] == 6
    for u in common:
        assert all(dot(w,forms[u]) == 0 for w in detector_rows(anchors,forms,u))
    # Restriction to (t,t^3,1) has degree <=36. 37 distinct zeros certify divisibility.
    for t in range(-18,19):
        p = integer_point((origin[0]+layer*(t-origin[0]), origin[1]+layer*(t**3-origin[1]),1))
        assert echelon(detector_rows(anchors,forms,p))[0] <= 5
    assert len(common) >= 3
    # A clean cohort also tests the universal symbolic hyperplane case. Its common
    # kernel over the function field has dimension one at a general point.
    anchors = [points[1,t] for t in range(1,7)]
    assert echelon(detector_rows(anchors,forms,probe))[0] == 6
    clean = {a: polar_at(a) for a in anchors}
    assert all(dot(dyad(a,a),clean[a])==0 for a in anchors)
    for p in (probe,(3,5,2),(-3,7,1)):
        ws = detector_rows(anchors,clean,p)
        assert all(dot(w,polar_at(p))==0 for w in ws)
        assert dot(dyad(p,p),polar_at(p)) == 3*(p[0]**3-p[1]*p[2]**2)
    assert echelon(detector_rows(anchors,clean,probe))[0] == 5
    return dict(marks=len(marks), cap=3, actual_triples=len(triples), min_full_degree=min(degrees),
                max_full_degree=max(degrees), full_rank_five_pivots=len(forms), self_polar_full_pivots=0,
                common_symmetric_tensor_nullity=10-tensor_rank, unique_maximum_rank_four_rows=len(rows),
                triples_recovered_at_all_three_pivots=len(recovered), crossing_triples=len(crossings),
                finite_field_prime=1000003, symbolic_detector_rank_at_probe=6,
                common_actual_neighbors=len(common), distinct_cusp_identity_tests=37,
                clean_symbolic_rank_at_probe=5)


def cubic_polar_test():
    # Diagonalize a smooth cubic as X^3 + 2Y^3 + (X+Y-Z)^3.
    def tensor(a,b,c):
        def third(p):
            return p[0]+p[1]-p[2]
        return a[0]*b[0]*c[0] + 2*a[1]*b[1]*c[1] + third(a)*third(b)*third(c)

    axes = ((1,0,0), (0,1,0), (0,0,1))
    def contraction(a):
        return tuple(tensor(a,axes[i],axes[j]) for i,j in combinations_with_replacement(range(3),2))

    four = ((1,0,1),(0,1,1),(2,-1,1),(-1,2,1))
    assert len(all_rich_lines(four)) == 1 and all(tensor(p,p,p) for p in four)
    assert [tri for tri in combinations(four,3) if tensor(*tri)==0] == [four[:3], (four[0],four[1],four[3])]
    a,b = four[:2]
    assert tensor(a,a,b) == tensor(a,b,b) == 0

    unknowns = [tuple(int(i==j) for i in range(6)) for j in range(6)]
    for a in ((3,2,1),(8,-3,1),(4,5,2)):
        # For a linear Phi(P), the universal identity is a cubic in P. Values
        # on the 4-by-4 affine grid determine it. The kernel is one-dimensional.
        equations = []
        for x,y in product(range(4),repeat=2):
            p = (x,y,1)
            equations.append([tensor(a,p,mate_vector(a,m,p)) for m in unknowns])
        rank,basis = echelon(equations)
        assert rank == 5 and integer_point(basis[0]) == integer_point(contraction(a))
    return dict(off_cubic_marks_on_one_line=4, certified_triples_on_line=2,
                recovered_cubic_contractions=3, companion_rank=5)


if __name__ == "__main__":
    print(json.dumps(dict(erdos=four_station_obstruction(), green=three_rich_layers(), shared_polar=cubic_polar_test()),indent=2))
