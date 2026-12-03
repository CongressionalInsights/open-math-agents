"""Exact checks for polar partners on four-mark lines and cubic pencil fibers."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from pathlib import Path
from random import Random
import json
import sys

here = Path(__file__).resolve().parent
sys.path.append(str(here.parent / "multibase-rank-five"))
from check_multibase_rank_five import all_rich_lines, cross, dot, echelon, integer_point, primitive

MONOMIALS = tuple(combinations_with_replacement(range(3), 3))
SLOTS = tuple(tuple(permutations(I)) for I in MONOMIALS)


def evaluate(form, p):
    return sum(c*p[i]*p[j]*p[k] for c,(i,j,k) in zip(form,MONOMIALS))


def polar6(form, a, b, c):
    """Six times symmetric polarization of the ordinary monomial coefficients."""
    return sum(coef*sum(a[i]*b[j]*c[k] for i,j,k in slots)
               for coef,slots in zip(form,SLOTS))


def bracket6(f, g):
    """Six times the alternating line-restriction invariant in dual coordinates."""
    out = defaultdict(int)
    for left,I in zip(f,MONOMIALS):
        for right,J in zip(g,SLOTS):
            if not left or not right:
                continue
            for perm in J:
                if any(i==j for i,j in zip(I,perm)):
                    continue
                term = tuple(sorted(3-i-j for i,j in zip(I,perm)))
                sign = prod(1 if (j-i)%3==1 else -1 for i,j in zip(I,perm))
                out[term] += left*right*sign
    return tuple(out[term] for term in MONOMIALS)


def exact_det(mat):
    a = [list(map(Fraction,row)) for row in mat]
    result = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i,len(a)) if a[j][i]),None)
        if pivot is None:
            return 0
        if pivot != i:
            a[pivot],a[i] = a[i],a[pivot]
            result = -result
        result *= a[i][i]
        for j in range(i+1,len(a)):
            ratio = a[j][i]/a[i][i]
            for k in range(i+1,len(a)):
                a[j][k] -= ratio*a[i][k]
    return result


def hesse_kernel():
    mixed = [1,2,3,5,7,8]
    axes = [tuple(int(i==j) for i in range(10)) for j in range(10)]
    for t in range(-3,4):
        f = (1,0,0,0,t,0,1,0,0,1)
        cols = [bracket6(f,e) for e in axes]
        assert not any(cols[4]) and not any(map(sum,zip(cols[0],cols[6],cols[9])))
        sub = [[cols[j][i] for j in mixed] for i in mixed]
        assert exact_det(sub)==64*(t**3+27)**2
        assert echelon(cols)[0]==(6 if t==-3 else 8)
    # Seven evaluations determine a determinant polynomial of degree at most six.
    return dict(mixed_block_size=6, distinct_exact_evaluations=7,
                normalized_determinant="(t^3+27)^2/729", smooth_kernel_dimension=2)


def singular_controls(m=10):
    # Conic plus transverse or tangent line, over the ordinary monomial basis.
    axes = [tuple(int(i==j) for i in range(10)) for j in range(10)]
    cases = [((0,0,0,0,1,0,0,0,0,-1), [0,1,2,3,5,6,7,8], 2304),
             ((0,0,0,0,0,1,0,-1,0,0), [0,1,2,3,4,5,6,8], 4608)]
    for form,indices,det in cases:
        cols = [bracket6(form,axis) for axis in axes]
        assert not any(cols[9]) and not any(bracket6(form,form))
        assert exact_det([[cols[j][i] for j in indices] for i in indices])==det
        assert echelon(cols)[0]==8

    # On this irreducible nodal cubic the observed triples have product -1 in
    # one pencil coordinate, and all marks avoid the binary tensor X^3+Y^3.
    binary = (1,0,0,0,0,0,1,0,0,0)
    marks = {}
    for k in range(-m,m+1):
        if k:
            t = -Fraction(2)**k
            marks[k] = integer_point((t*t,t,t**3+1))
    lines = all_rich_lines(marks.values())
    genuine = {frozenset(g) for g in lines.values()}
    expected = {frozenset(marks[k] for k in tri) for tri in combinations(marks,3) if sum(tri)==0}
    assert genuine==expected and max(map(len,genuine))==3
    assert all(evaluate(binary,p) for p in marks.values())
    assert all(polar6(binary,*tri)==0 for tri in genuine)
    return dict(conic_line_minor_determinants=[case[2] for case in cases], binary_off_cubic_marks=len(marks),
                binary_true_triples=len(genuine), binary_example_cap=3)


def four_layer_net():
    coeffs = Random(10169).sample(range(1,10000019),14)
    def project(h,v):
        vec = (h,*v)
        return primitive((dot(coeffs[:7],vec),dot(coeffs[7:],vec),1))

    digits = list(product(range(2),repeat=6))
    named = []
    for r,u in product(digits,repeat=2):
        if (dot(r,r),dot(u,u),dot(r,u)) != (2,3,1):
            continue
        named.append((project(-1,[-6*x for x in r]),project(0,[5*y for y in u]),
                      project(5,[30*(x+y) for x,y in zip(r,u)]),
                      project(10,[60*x+55*y for x,y in zip(r,u)])))
    marks = set().union(*named)
    rich = all_rich_lines(marks)
    full = {frozenset(g) for g in rich.values() if len(g)==4}
    assert max(map(len,rich.values()))==4 and full==set(map(frozenset,named))
    assert len(marks)==275 and len(full)==180

    # Parameters [i:j:k] specify i X^3 + j Y^3 + k Z^3 on one fixed net.
    # Full rank of the two constraints makes this the only parameter for the pair.
    witnesses = defaultdict(int)
    off_diagonal = 0
    for index,line in enumerate(named):
        for a,b in combinations(line,2):
            first = tuple(x*x*y for x,y in zip(a,b))
            second = tuple(x*y*y for x,y in zip(a,b))
            f = cross(first,second)
            assert dot(first,f)==dot(second,f)==0 and all(f)
            assert all(dot(f,tuple(x**3 for x in p)) for p in line)
            assert all(dot(f,tuple(x*y*z for x,y,z in zip(a,b,c)))==0 for c in line)
            witnesses[f] |= 1 << index
            off_diagonal += 1
    # Every subpencil through two distinct witnesses is represented at each of
    # them. Count actual carrier names once even when it fits several pairs.
    maximum = max(mask.bit_count() for mask in witnesses.values())
    for origin,origin_mask in witnesses.items():
        by_pencil = defaultdict(int)
        for other,mask in witnesses.items():
            if origin != other:
                by_pencil[cross(origin,other)] |= mask
        maximum = max(maximum,max((mask | origin_mask).bit_count() for mask in by_pencil.values()))
    return dict(marks=len(marks), cap=4, complete_carriers=len(full), named_off_cubic_pair_fits=off_diagonal,
                distinct_diagonal_net_members=len(witnesses), max_carriers_on_one_net_member=max(v.bit_count() for v in witnesses.values()),
                max_carriers_over_all_subpencils_of_this_net=maximum, carriers_covered_by_net=len(full))


# G is the smooth Weierstrass cubic Y^2 Z = X^3-X Z^2+Z^3. H is det(Hess G)/8.
G = (-1,0,0,0,0,1,0,1,0,-1)
H = (0,0,-3,3,0,9,0,0,0,-1)
F = tuple(i+j for i,j in zip(G,H))


def elliptic_add(p,q):
    if p is None:
        return q
    if q is None:
        return p
    x,y = p
    u,v = q
    if x==u and y==-v:
        return None
    slope = (3*x*x-1)/(2*y) if p==q else (v-y)/(u-x)
    new_x = slope*slope-x-u
    return new_x,slope*(x-new_x)-y


def invariant(p):
    return Fraction(evaluate(G,p),evaluate(F,p))


def raw_mate(a,b):
    lhs,rhs = polar6(F,a,a,b),polar6(F,a,b,b)
    return tuple(lhs*y-rhs*x for x,y in zip(a,b))


def smooth_off_diagonal(m=12):
    assert not any(bracket6(F,G)) and echelon([F,G])[0]==2
    # F(x,y,1) = (3x+1)y^2 - (x^3+3x^2-10x+2).
    cubic_disc = 3**2*(-10)**2-4*(-10)**3-4*3**3*2-27*2**2+18*3*(-10)*2
    assert cubic_disc==3496
    x = Fraction(-1,3)
    assert x**3+3*x*x-10*x+2==Fraction(152,27)
    current = None
    p = (Fraction(0),Fraction(1))
    marks = {}
    for t in range(1,m+1):
        current = elliptic_add(current,p)
        x,y = current
        marks[t],marks[-t] = integer_point((x,y,1)),integer_point((x,-y,1))
    rich = all_rich_lines(marks.values())
    assert max(map(len,rich.values()))==3
    expected = {frozenset(marks[t] for t in triple) for triple in combinations(marks,3) if sum(triple)==0}
    assert expected=={frozenset(g) for g in rich.values()}
    assert all(evaluate(G,x)==0 and evaluate(F,x)!=0 for x in marks.values())
    assert all(polar6(F,*tri)==0 for tri in expected)
    removed = marks[5]
    incomplete = {p for p in marks.values() if p!=removed}
    remaining = all_rich_lines(incomplete)
    assert cross(marks[-2],marks[-3]) not in remaining
    assert primitive(raw_mate(marks[-2],marks[-3]))==removed

    # Add all physical outputs of a fixed exterior pivot from the one input fiber.
    center = (2,3,1)
    outputs = {b: primitive(raw_mate(center,b)) for b in marks.values()}
    output_labels = {invariant(c) for c in outputs.values()}
    assert len(output_labels)==len(marks) and output_labels.isdisjoint({invariant(center),Fraction(0)})
    enlarged = {center,*marks.values(),*outputs.values()}
    seen = all_rich_lines(enlarged)
    added = {frozenset((center,b,c)) for b,c in outputs.items()}
    assert {frozenset(g) for g in seen.values()} == expected | added
    assert all(polar6(F,*tri)==0 for tri in added)
    assert all(evaluate(G,raw_mate(center,x))==0 for x in outputs.values())
    powers = list(combinations_with_replacement(range(3),5))
    matrix = [[prod(p[i] for i in term) for term in powers] for p in outputs.values()]
    assert echelon(matrix,1000003)[0]==21

    # A separate all-distinct-label star counts only certified original lines.
    actual = {center}
    labels = {invariant(center)}
    stars = set()
    for t in range(2,150):
        b = (t,t*t+3*t+2,1)
        raw = raw_mate(center,b)
        if not any(raw):
            continue
        c = primitive(raw)
        if c in actual or b in actual or c==b or not evaluate(F,c) or not evaluate(F,b):
            continue
        new_values = {invariant(b),invariant(c)}
        if len(new_values)!=2 or labels & new_values:
            continue
        line = frozenset((center,b,c))
        candidate = actual | line
        if {frozenset(g) for g in all_rich_lines(candidate).values()} != stars | {line}:
            continue
        assert polar6(F,center,b,c)==0
        actual,stars,labels = candidate,stars | {line},labels | new_values
        if len(stars)==12:
            break
    assert len(stars)==12 and len(labels)==len(actual)
    return dict(off_diagonal_marks=len(marks), all_true_triples=len(rich), cap=3,
                triples_after_deleting_one_mark=len(remaining), missing_mate_recovered=True,
                sextic_fixture_marks=len(enlarged), sextic_fixture_triples=len(seen),
                original_inputs_on_one_fiber=len(marks), distinct_actual_output_labels=len(output_labels),
                quintic_evaluation_rank=21, quintic_rank_prime=1000003,
                distinct_label_star_marks=len(actual), distinct_label_star_triples=len(stars))


if __name__=="__main__":
    print(json.dumps(dict(hesse=hesse_kernel(), singular=singular_controls(), erdos=four_layer_net(), green=smooth_off_diagonal()),indent=2))
