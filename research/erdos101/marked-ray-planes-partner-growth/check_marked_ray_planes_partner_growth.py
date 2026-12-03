"""Rational certificates for observed ray planes and complete partner arrays."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from random import Random
import json
import sys

siblings = Path(__file__).resolve().parent.parent
for name in ("grid-incidences-reciprocal-partners", "pinned-grids-carrier-spectra",
             "corridor-interpolation", "pencil-agreement-faces"):
    sys.path.append(str(siblings / name))
from check_corridor_interpolation import cross, dot, integer_vector, primitive
from check_grid_incidences_reciprocal_partners import forms, parameters
from check_pinned_grids_carrier_spectra import A, AP, B, BP, BASE, coefficient, grid, meet


def phi(t):
    return (160*(t-4)*(t-2)*(t+6), 77*(t-1)*(t-5)*(t+6), 132*(t-1)*(t-4)*(t+5))


def lift(t):
    x, y, z = phi(t)
    X, Y, Z = phi(t+2)
    denominator = X*Y*y
    c, v = Z*Y*y, Z*(z-x)*X
    w = -Z**2*(z-x) + Z**2*y - Z*X*y + Z*(z-x)*Y
    return (denominator, c, v, w)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * x * determinant([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]))


def ray_plane(u, t, w):
    # Coefficients of 1, c, ab, and -abc+ac-a+bc in that order.
    return integer_vector(((1-u)*(t+u)*(w+u), -t*w-u*(1-u), u*t*w, t*w))


def secants(marks):
    lines = defaultdict(set)
    for p, q in combinations(marks, 2):
        lines[primitive(cross(p, q))].update((p, q))
    return lines


def dense_cusp():
    par = list(range(10, 81, 10))
    marks = {primitive(phi(t)) for t in range(-90, 91)}
    assert [primitive(phi(t)) for t in (1, 2, 4, 5, -6)] == [A, AP, B, BP, BASE]
    anchors = []
    raw_u, raw_v = [], []
    for t in par:
        p, mate = primitive(phi(t)), primitive(phi(t+2))
        pts, _, _, u, v = grid(p, mate)
        assert u not in marks and v not in marks
        marks.update((u, v))
        for first, second, third in ((B, p, phi(-4-t)), (A, p, phi(-1-t)),
                                     (A, B, phi(-5)), (AP, p, phi(-2-t))):
            assert dot(cross(first, second), third) == 0
        raw_u.append(cross(cross(B, phi(t+2)), cross(BP, phi(t))))
        raw_v.append(cross(cross(A, phi(t+2)), cross(AP, phi(t))))
        co = parameters(p, mate)
        a, b, c, _ = co
        reduced = (1, c, a*b, -a*b*c+a*c-a+b*c)
        vec = lift(t)
        assert tuple(Q(h, vec[0]) for h in vec) == reduced
        anchors.append((pts, co, reduced))
    ranks = [determinant(raw_u[:3]) % 1009, determinant(raw_v[:3]) % 1009,
             determinant([lift(t) for t in par[:4]]) % 1009]
    assert all(ranks)
    lines = secants(marks)
    line_cap = max(map(len, lines.values()))
    assert line_cap <= 15
    observed = [sorted(line-{AP}) for line in lines.values() if AP in line and len(line) >= 3]
    planes = {}
    incidences = regular_hits = geometric_hits = 0
    for row in observed:
        for p, w in combinations(row, 2):
            x, y, z = p
            X, Y, Z = w
            regular = x*X*y*Y*(z-y)*(x+y-z) != 0
            if regular:
                u, t, h = Q(z-y, x), Q(y, x), Q(Y, X)
                assert u == Q(Z-Y, X)
                plane = ray_plane(u, t, h)
                assert plane not in planes and plane == ray_plane(u, h, t)
                planes[plane] = (p, w)
            for base, co, reduced in anchors:
                f, g = forms(co, p)
                F, G = forms(co, w)
                success = f*G == F*g
                endpoints = int(p not in base)+int(w not in base)
                geometric_hits += endpoints*success
                if regular:
                    hit = sum(a*b for a,b in zip(plane, reduced)) == 0
                    incidences += hit
                    if co[3]*x+y-z:
                        assert hit == success
                        regular_hits += endpoints*hit
    return dict(grids=len(anchors), marks=len(marks), cubic_core=181, cap=line_cap,
                ordered_rich_pairs=sum(len(v)*(len(v)-1) for v in lines.values() if len(v)>=3),
                regular_observed_planes=len(planes), plane_incidences=incidences,
                regular_ordered_witnesses=regular_hits, all_ordered_witnesses=geometric_hits,
                determinants_mod_1009=ranks)


def coarse_blocks(m):
    def pair(x, step):
        return primitive(phi(x)), primitive(phi(x+step))
    anchored_a, anchored_b = pair(1,1), pair(4,1)
    records = [(anchored_a, anchored_b, pair(-6,1))]
    target_pairs = set()
    for j in range(m,2*m):
        t = 10*j
        target = pair(t,2)
        target_pairs.add(target)
        _, _, _, u, v = grid(*target)
        records.extend((((u,primitive(phi(-4-t))),anchored_b,target),
                        (anchored_a,(v,primitive(phi(-1-t))),target)))
        for h in range(3*m,4*m):
            x = 10*h+1
            records.append((pair(x,2),pair(-2-t-x,2),target))
    for j in range(10*m,11*m):
        y = 10*j
        records.append((anchored_a,pair(y,1),pair(-2-y,1)))
    for j in range(14*m,15*m):
        x = 10*j
        records.append((pair(x,1),anchored_b,pair(-5-x,1)))
    pools = [set(rec[i] for rec in records) for i in range(3)]
    endpoints = [p for pool in pools for item in pool for p in item]
    assert len(endpoints) == len(set(endpoints))
    used_lines = set()
    for rec in records:
        for prime in range(3):
            p,q,w = [item[int(i==prime)] for i,item in enumerate(rec)]
            line = primitive(cross(p,q))
            assert dot(line,w)==0 and line not in used_lines
            used_lines.add(line)
    assert all(len({(rec[i],rec[j]) for rec in records})==len(records)
               for i,j in combinations(range(3),2))
    around_a = {z for a,b,z in records if a==anchored_a}
    around_b = {z for a,b,z in records if b==anchored_b}
    assert around_a & around_b == target_pairs | {pair(-6,1)}
    target_degrees = {sum(rec[2]==p for rec in records) for p in target_pairs}
    assert target_degrees == {m+2}
    return dict(parameter_count=m, records=len(records), used_physical_lines=len(used_lines),
                chosen_link=len(target_pairs), fixed_pair_degrees=[len(around_a),len(around_b)],
                third_pair_degree=m+2)


def complete_arrays(r, s):
    rng = Random(101690612)
    marks, carriers = set(), []
    def bank_line():
        x, y, dx, dy = [rng.randrange(1000, 1000000) for _ in range(4)]
        pts = tuple((x+h*dx, y+h*dy, 1) for h in range(4))
        assert not marks.intersection(pts)
        marks.update(pts)
        carriers.append(pts)
        return pts
    left = [bank_line() for _ in range(r)]
    right = [bank_line() for _ in range(s)]
    tests = [(i,j,k) for i,j in combinations(range(4), 2) for k in range(4) if k not in (i,j)]
    hits = {base: [] for base in left+right}
    def test(base, partner, connector):
        for i,j,k in tests:
            p, q, m = base[i], base[j], partner[k]
            v, w = connector[i,k][j], connector[j,k][i]
            point = meet(p,q,v,w)
            assert point not in base
            assert coefficient(p,m,v)*coefficient(m,q,w) == -coefficient(p,q,point)
            hits[base].append(point)
    for e,f in product(left,right):
        connector = {}
        for i,k in permutations(range(4),2):
            p, q = e[i], f[k]
            scale = rng.randrange(1009, 10000000)
            line = [None]*4
            line[i], line[k] = p, q
            for h in sorted(set(range(4))-{i,k}):
                v = scale*Q(h-i,k-h)
                line[h] = integer_vector([x+v*y for x,y in zip(p,q)])
                assert line[h] not in marks
                marks.add(line[h])
            connector[i,k] = tuple(line)
            carriers.append(tuple(line))
        test(e,f,connector)
        test(f,e,{(k,i):line for (i,k),line in connector.items()})
    for line in carriers:
        p,q,v,w = line
        assert coefficient(p,q,v)/coefficient(p,q,w) == Q(4,3)
    assert all(len(set(hits[e])) == 12*s for e in left)
    assert all(len(set(hits[f])) == 12*r for f in right)
    assert len(carriers)==r+s+12*r*s and len(marks)==4*(r+s)+24*r*s
    lines = secants(marks)
    assert {frozenset(line) for line in lines.values() if len(line)>2} == set(map(frozenset,carriers))
    counts = Counter(map(len,lines.values()))
    assert counts == {2:comb(len(marks),2)-6*len(carriers),4:len(carriers)}
    return dict(bases=r, partners=s, marks=len(marks), four_lines=counts[4],
                ordinary_lines=counts[2], distinct_per_base=12*s, distinct_per_partner=12*r,
                chord_identities=24*r*s, common_labelled_cross_ratio="4/3")


if __name__ == "__main__":
    print(json.dumps(dict(cusp=dense_cusp(), blocks=coarse_blocks(8),
                          arrays=complete_arrays(3,4)),indent=2))
