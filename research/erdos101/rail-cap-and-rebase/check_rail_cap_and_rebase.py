"""Exact fixtures for the two additive strips and the acnodal change of base.

Run with Python 3. All plane computations use integer homogeneous coordinates or
fractions. The cyclic table has a separate finite group realization in the note.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import json


def primitive(values):
    common = gcd(*values)
    if not common:
        raise ValueError("coincident projective points or lines")
    sign = 1 if next(x for x in values if x) > 0 else -1
    return tuple(sign * (x // common) for x in values)


def cross(v, w):
    a, b, c = v
    x, y, z = w
    return primitive((b*z-c*y, c*x-a*z, a*y-b*x))


def incident(line, point):
    return sum(a*b for a, b in zip(line, point)) == 0


def plane(x, y):
    x, y = F(x), F(y)
    return primitive((x.numerator*y.denominator, y.numerator*x.denominator,
                      x.denominator*y.denominator))


def carrier(lam, tau, u):
    pivot = plane(1/(1-3*lam), 3*tau/(1-3*lam))
    column = plane(0, u)
    first = plane(1, 3*(lam*u+tau))
    second = plane(2, (6*lam-1)*u+6*tau)
    line = cross(pivot, column)
    assert incident(line, first) and incident(line, second)
    return pivot, column, first, second


def line_cap(points):
    counts = defaultdict(set)
    for p, q in combinations(points, 2):
        counts[cross(p, q)].update((p, q))
    return max(map(len, counts.values()))


def relocation_templates():
    m, q, step = 8192, 1024, 154
    n = 1000*m
    classes = [(F(1),0,2,2*q), (F(1,2),-3*n//2-m,1,m-1),
               (F(2),4*n+2,2,2*m-2), (F(-1),5*n+2,2,2*m-2)]
    results = {}
    for lam, base, spacing, span in classes:
        assert 8*step <= span and step % spacing == 0
        widths = (step/lam, 6*step/(6*lam-1))
        common_marks = []
        selected = set()
        for index, width in enumerate(widths, 2):
            assert (10*width).denominator == 1
            marks, outputs = set(), defaultdict(set)
            lines = set()
            for i, j in product(range(9), range(5)):
                u = j*width
                assert abs(u) <= 12*m and (10*u).denominator == 1
                record = carrier(lam, base+i*step, u)
                selected.add(record)
                lines.add(cross(*record[:2]))
                marks.update(record[:2])
                outputs[i+j].add(record[index])
            assert len(lines) == 45
            assert all(len(values) == 1 for values in outputs.values())
            assert len(set.union(*outputs.values())) == 13
            marks.update(next(iter(outputs[k])) for k in range(1, 12))
            assert len(marks) == 25
            common_marks.append(marks)
        shared = common_marks[0] & common_marks[1]
        assert len(shared) >= 10 and len(selected) <= 81
        joining = carrier(lam, base+step, 0)
        assert set(joining) <= set.union(*common_marks)
        results[str(lam)] = {"designated_lines": len(selected),
                             "marks_on_each_forced_cubic": 25,
                             "shared_marks": len(shared)}
    return results


def deletion_example():
    m = 3
    base = -3*(1000*m)//2-3
    pairs = {(0,2),(0,3),(1,0),(1,1),(1,3),(2,0)}
    cells = {(i,j):carrier(F(1,2), base+i, j)
             for i,j in product(range(3),range(4))}
    marks = set().union(*(cells[e] for e in pairs))
    surviving = {e for e, line in cells.items() if set(line) <= marks}
    assert surviving == pairs and line_cap(marks) == 4
    return {"m":m, "retained_marks":len(marks), "designated_lines":len(surviving)}


@cache
def cotangent(exponent):
    # The multiplier (2-i)/(2+i) has infinite order. Cotangents use
    # t(z*w)=(t(z)*t(w)-1)/(t(z)+t(w)).
    if exponent < 0:
        return -cotangent(-exponent)
    if exponent == 1:
        return F(2)
    if exponent < 1:
        raise ValueError("the identity is the flex at infinity")
    t = cotangent(exponent-1)
    return (2*t-1)/(t+2)


@cache
def acnode(exponent):
    t = cotangent(exponent)
    return plane(1+t*t, t*(1+t*t))


def beam(center, point):
    a,b = center
    x,y,w = point
    return primitive((y-b*w,x-a*w))


def bracket(v, w):
    return v[0]*w[1]-v[1]*w[0]


def best_projective_fit(source, target):
    assert len(set(source)) == len(source) and len(set(target)) == len(target)
    ids = range(len(source))
    ds = [[bracket(x,y) for y in source] for x in source]
    dt = [[bracket(x,y) for y in target] for x in target]
    best = 0
    for i,j,k in combinations(ids, 3):
        a, b = ds[j][k]*dt[j][i], dt[j][k]*ds[j][i]
        score = sum(ds[x][i]*dt[x][k]*a == dt[x][i]*ds[x][k]*b for x in ids)
        best = max(best, score)
        if best == len(source):
            break
    return best


def rational_rebases():
    rows = [*range(2,9),44]
    cols = range(14,24)
    outputs = {(a,u):acnode(-a-u) for a,u in product(rows,cols)}
    marks = set(map(acnode,rows)) | set(map(acnode,cols)) | set(outputs.values())
    cells = {cross(acnode(a),acnode(u)) for a,u in product(rows,cols)}
    assert len(cells) == len(outputs) == 80
    assert all(incident(cross(acnode(a),acnode(u)),x) for (a,u),x in outputs.items())
    assert line_cap(marks) == 3
    scores, fitted, node_scores = {}, Counter(), Counter()
    for a in rows:
        start = [outputs[a,u] for u in cols]
        maps = {b:dict(zip(start,[outputs[b,u] for u in cols])) for b in rows if b != a}
        wins = 0
        for b,c in ((b,c) for b in maps for c in maps if b != c):
            for x in start:
                y, z = maps[b][x], maps[c][x]
                if y in maps[c] and z in maps[b]:
                    w = maps[c][y]
                    if w == maps[b][z] and len({x,y,z,w}) == 4:
                        wins += 1
        scores[str(a)] = wins
        for b in maps:
            points = [maps[b][x] for x in start]
            fitted[best_projective_fit([beam((0,1),x) for x in start],
                                       [beam((2,0),x) for x in points])] += 1
            node_scores[best_projective_fit([beam((0,0),x) for x in start],
                                            [beam((0,0),x) for x in points])] += 1
    assert scores["44"] == 0 and all(scores[str(a)] > 0 for a in rows[:-1])
    assert max(fitted) <= 6 and node_scores == {10:56}
    # Reconstruct every marked output from both external rays.
    centers = [plane(0,1),plane(2,0)]
    for x in set(outputs.values()):
        assert cross(cross(centers[0],x),cross(centers[1],x)) == x
    return {"points":len(marks),"designated_lines":len(cells),"maximum_on_line":3,
            "ordered_physical_compositions_by_base":scores,
            "external_best_fit_histogram":dict(fitted),"node_best_fit_histogram":dict(node_scores)}


def center_recovery():
    # A pair of centers evaluates the tensor of their six quadratic monomials.
    # Do not normalize the wedge of two marked points: those pair-dependent
    # scale factors occur on different sides of the cross-ratio identity.
    monomials = list(combinations_with_replacement(range(3), 2))

    def wedge(v, w):
        return tuple(v[(i+1)%3]*w[(i+2)%3] - v[(i+2)%3]*w[(i+1)%3]
                     for i in range(3))

    def quadratic(v, w):
        return [v[i]*w[j] + (v[j]*w[i] if i != j else 0) for i,j in monomials]

    wedges = {}
    for a in (2,3,4,5):
        pts = [acnode(-a-u) for u in range(14,20)]
        wedges[a] = [[wedge(x,y) for y in pts] for x in pts]

    prime = 1009
    assert all(prime % d for d in range(2,32))
    basis = {}
    constraints = 0
    v = (4,0,3,4,0,0)
    for b in (3,4,5):
        source, target = wedges[2], wedges[b]
        for i,j,k,x in combinations(range(6),4):
            sn = quadratic(source[x][i],source[j][k])
            sd = quadratic(source[x][k],source[j][i])
            tn = quadratic(target[x][i],target[j][k])
            td = quadratic(target[x][k],target[j][i])
            coeff = [sn[s]*td[t]-sd[s]*tn[t] for s,t in product(range(6),repeat=2)]
            # Exhibit two independent kernel tensors over the integers.
            assert coeff[35] == 0
            assert sum(v[t]*(coeff[6*t+5]+coeff[30+t]) for t in range(6)) == 0
            constraints += 1
            # A nonzero minor modulo this prime also gives a nonzero integer minor.
            row = [a % prime for a in coeff]
            for pivot, unit in sorted(basis.items()):
                val = row[pivot]
                if val:
                    row = [(a-val*z) % prime for a,z in zip(row,unit)]
            if any(row):
                pivot = next(j for j,z in enumerate(row) if z)
                inverse = pow(row[pivot],-1,prime)
                basis[pivot] = [(a*inverse) % prime for a in row]
    assert (constraints,len(basis)) == (45,34)
    return {"reference":2, "partners":[3,4,5], "columns":list(range(14,20)),
            "cross_ratio_equations":constraints,"variables":36,"prime":prime,
            "rank_over_Q":len(basis),"explicit_kernel_dimension":2}


def thinned_cyclic_table():
    p = 13
    table = {(a,u) for a,u in product(range(p),repeat=2)
             if (a*a+5*u*u+3*a*u+2*a+u) % p not in (0,1,2)}
    by_base = Counter()
    for a,u,b,c in product(range(p),repeat=4):
        if not b or not c or b == c or (b+c) % p == 0:
            continue
        if all(((a+i)%p,(u+j)%p) in table for i in (0,b,c) for j in (0,b,c)):
            start = (-a-u)%p
            assert len({start,(start-b)%p,(start-c)%p,(start-b-c)%p}) == 4
            by_base[a] += 1
    assert len(by_base) == p
    return {"order":p, "cells":len(table), "ordered_nine_cell_patterns":sum(by_base.values()),
            "least_patterns_at_a_base":min(by_base.values())}


def abstract_affine_table():
    prime = 11
    group = list(product(range(1,prime),range(prime)))
    counts = Counter()
    for v,t in group:
        if (v,t) != (1,0):
            centralizer = sum((v*s+t-w*t-s) % prime == 0 for w,s in group)
            counts[centralizer] += 1
    assert counts == {10:99,11:10}
    return {"group_order":len(group),"centralizers_of_nonidentity_pins":dict(counts)}


if __name__ == "__main__":
    print(json.dumps({"two_strips":relocation_templates(),"deletion":deletion_example(),
                      "rational_acnodal":rational_rebases(),
                      "center_recovery":center_recovery(),"thinned_cyclic":thinned_cyclic_table(),
                      "abstract_affine_table":abstract_affine_table()},indent=2,sort_keys=True))
