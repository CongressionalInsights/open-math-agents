"""Exact examples for the five-ray test and the change of base on four-marked lines."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb, lcm
from pathlib import Path
import json

from sympy import Matrix

# The preceding release supplies integer projective arithmetic and the cap enumerator.
here = Path(__file__).resolve().parent
helper_name = "check_trimmed_rows_shared_spectra.py"
helper_file = next(p for p in (here / helper_name, here.parent / "trimmed-rows-shared-spectra" / helper_name)
                   if p.is_file())
spec = spec_from_file_location("integer_geometry", helper_file)
geo = module_from_spec(spec)
spec.loader.exec_module(geo)
cross, det = geo.cross, geo.det


def probe_minor(rays, height):
    rows = []
    for x, y, z in rays:
        w = (height-y)*(height-z)
        row = [Q(1), x, x*x, w, x*w]
        den = lcm(*(v.denominator for v in row))
        rows.append([int(v*den) for v in row])
    return geo.singular_exact(rows)


def affine(u, v):
    d = lcm(u.denominator, v.denominator)
    return geo.primitive((int(u*d), int(v*d), d))


def check_false_probes():
    rays = [(Q(x), Q(1,x), Q(1,x-1)) for x in range(6, 33, 3)]
    b, bp = (1,0,0), (0,1,0)
    marks = {b, bp} | {affine(x, h) for x,y,z in rays for h in (y,z)}
    next_x = 100
    for x,y,z in rays:
        a, c = affine(x,y), affine(x,z)
        mates = []
        for h in (z,y):
            horizontal = cross(b, affine(x,h))
            other_secants = {cross(p,q) for p,q in combinations(marks,2)} - {horizontal}
            while True:
                mate = affine(Q(next_x),h)
                next_x += 1
                if all(sum(k*v for k,v in zip(line,mate)) for line in other_secants):
                    break
            marks.add(mate)
            mates.append(mate)
        ap, cp = mates
        assert det(ap,c,b) == det(a,cp,b) == det(a,c,bp) == 0
        assert len({a,ap,c,cp,b,bp}) == 6 and cross(ap,c) != cross(a,cp)
    cap, _ = geo.line_cap(marks)
    assert cap <= 4
    samples = list(combinations(rays,5))
    counts = {t:sum(probe_minor(s,t) for s in samples) for t in (-1,0,1,2)}
    assert counts == {-1:len(samples),0:0,1:len(samples),2:0}
    return dict(rays=len(rays), marks=len(marks), cap=cap, five_ray_sets=len(samples),
                singular_sets_at_probe={str(t):k for t,k in counts.items()})


def check_cusp():
    N = 14

    def point(t):
        return t,t**3,1

    def pair(t):
        return point(t),point(t+1)

    rows = [pair(30*N+10*i) for i in range(N)]
    outs = [pair(60*N+3+10*j) for j in range(N)]
    cols = [pair(-90*N-4-10*k) for k in range(2*N-1)]
    marks = {p for family in (rows,cols,outs) for pair_ in family for p in pair_}
    assert len(marks) == 2*(len(rows)+len(outs)+len(cols))
    cap,_ = geo.line_cap(marks)
    assert cap == 3
    j_of = {b:j for j,(b,_) in enumerate(outs)}
    records = set()
    for i,(a,ap) in enumerate(rows):
        for k,(z,zp) in enumerate(cols):
            l1,l2 = cross(ap,z),cross(a,zp)
            if l1 == l2:
                continue
            j = j_of.get(cross(l1,l2))
            if j is not None and det(a,z,outs[j][1]) == 0:
                records.add((i,k,j))
    assert records == {(i,i+j,j) for i,j in product(range(N), repeat=2)}
    col_degree = Counter(k for _,k,_ in records)
    pivot_j = N//2
    b,bp = outs[pivot_j]
    origin = (0,1,0)
    assert det(b,bp,origin)

    def chart(p):
        return det(p,bp,origin),det(b,p,origin),det(b,bp,p)

    def xy(p):
        X,Y,H = chart(p)
        return Q(X,H), Q(Y,H)

    rays = []
    points = []
    for i,k,j in sorted(records):
        if j != pivot_j or col_degree[k] < N//2:
            continue
        a,ap = rows[i]
        z,zp = cols[k]
        x,y = xy(a)
        xp,height = xy(z)
        assert x == xp and xy(ap)[1] == height and xy(zp)[1] == y and y != height
        rays.append((x,y,height))
        points.extend([a,z])
    assert len({x for x,_,_ in rays}) == len(rays) == N
    samples = list(combinations(rays,5))
    assert all(probe_minor(s,t) for s in samples for t in (0,1,2))

    def cubic_row(p):
        X,Y,H = chart(p)
        return (X*Y**2,H*Y**2,X**2*Y,X*Y*H,Y*H**2,X**2*H,X*H**2,H**3)

    basis = Matrix([cubic_row(p) for p in points]).nullspace()
    assert len(basis) == 1
    coeff, = basis
    assert all(sum(v*c for v,c in zip(cubic_row(p),coeff)) == 0 for p in marks)
    return dict(marks=len(marks),cap=cap,records=len(records),designated_row_outputs=N,
                output_degree=N,retained_rays=len(rays),minimum_retained_column_degree=min(col_degree[i+pivot_j] for i in range(N)),
                five_ray_sets=comb(N,5),symbolically_singular_sets=len(samples),cubic_nullity=len(basis),
                original_marks_on_reconstructed_cubic=len(marks))


def coordinate(zero, infinity, unit, site, off):
    return Q(det(zero,site,off)*det(unit,infinity,off),det(site,infinity,off)*det(zero,unit,off))


def check_switches():
    # This instance uses the sibling construction with three partners and no payload.
    s = 3
    times = (10,11)
    T = len(times)
    project = geo.projection(2+2*s+T+2, 101000+s*91)
    zero = (0,)*s
    marks = set()

    def enter(raw):
        p = project(raw)
        marks.add(p)
        return p

    def vec(X,Y,tag,height):
        return (1,*X,*Y,*(int(i==tag) for i in range(T+2)),height)

    def inf(X,Y):
        return (0,*X,*Y,*(0,)*(T+3))

    def replace_bit(X,r,value):
        return X[:r]+(value,)+X[r+1:]

    def outside(t,X,Y):
        return vec(X,tuple(t*j for j in Y),t-times[0],0)

    def bank(side,X):
        steps = range(13,13+s) if side == 0 else range(10*(T+20),10*(T+20)+s)
        shifted = tuple(y*r for y,r in zip(X,steps))
        return vec(shifted if side == 0 else zero, shifted if side == 1 else zero,T+side,1)

    masks = range(1<<s)
    bit = lambda x: geo.bits(x,s)
    rootraw, columns = {}, {}
    for t,x,y in product(times,masks,masks):
        X,Y = bit(x),bit(y)
        raw = outside(t,X,Y)
        p = enter(raw)
        if (x.bit_count()+y.bit_count())%2:
            rootraw[t,x,y] = raw
        else:
            columns[t,x,y] = p
        for r in range(s):
            enter(outside(t,replace_bit(X,r,2),Y))
            enter(outside(t,X,replace_bit(Y,r,2)))
    for side,x in product((0,1),masks):
        enter(bank(side,bit(x)))
        for r in range(s):
            enter(bank(side,replace_bit(bit(x),r,2)))
    for raw in rootraw.values():
        for side,bmask in product((0,1),masks):
            if bmask.bit_count()%2:
                continue
            endpoint = bank(side,bit(bmask))
            m = enter(geo.combine(raw,endpoint))
            n = enter(geo.combine(raw,endpoint,1,2))
            assert len({m,n,project(raw),project(endpoint)}) == 4
            assert det(project(raw),project(endpoint),m) == det(project(raw),project(endpoint),n) == 0

    readings, raw_readings, banksets = {}, {}, {}
    partnermarks = []
    for r in range(s):
        unit = bit(1<<r)
        f = tuple(enter(raw) for raw in (inf(unit,unit),inf(unit,tuple(-x for x in unit)),inf(unit,zero),inf(zero,unit)))
        partnermarks.append(set(f))
        qi,_,k,l = f
        F = cross(k,l)
        for col,v in columns.items():
            t,x,y = col
            X,Y = bit(x),bit(y)
            a = project(rootraw[t,x^(1<<r),y])
            w = columns[t,x^(1<<r),y^(1<<r)]
            d = project(outside(t,replace_bit(X,r,2),Y))
            e = project(outside(t,bit(x^(1<<r)),replace_bit(Y,r,2)))
            assert det(k,a,v) == det(k,a,d) == det(l,a,w) == det(l,a,e) == 0
            assert len({k,a,v,d}) == len({l,a,w,e}) == 4
            D = cross(k,a)
            site = cross(F,cross(v,w))
            transferred_site = cross(D,cross(qi,e))
            g = coordinate(k,l,qi,site,a)
            mu = coordinate(l,a,e,w,k)
            J = coordinate(a,k,v,transferred_site,l)
            assert J == g*mu and g == t*(1-2*X[r])*(1-2*Y[r])
            readings[r,col], raw_readings[r,col] = J,g
            for side,pivot in enumerate((k,l)):
                lines = set()
                for mask in masks:
                    if mask.bit_count()%2 == 0:
                        continue
                    u = project(bank(side,bit(mask)))
                    b = project(bank(side,bit(mask^(1<<r))))
                    extra = project(bank(side,replace_bit(bit(mask),r,2)))
                    assert len({u,b,pivot,extra}) == 4 and det(pivot,u,b) == det(pivot,b,extra) == 0
                    base = cross(a,b)
                    assert all(sum(i*j for i,j in zip(base,p)) != 0 for p in f)
                    lines.add(base)
                banksets[r,col,side] = lines
    assert all(p.isdisjoint(q) for p,q in combinations(partnermarks,2))
    cap, four = geo.line_cap(marks)
    assert cap == 4
    keep = {(r,col) for r in range(s) for col in columns}
    for col in columns:
        freq = Counter(readings[r,col] for r in range(s))
        top = min(freq,key=lambda value:(-freq[value],value))
        keep.difference_update((r,col) for r in range(s) if readings[r,col] == top)
        assert all(2*count <= s for val,count in freq.items() if val != top)

    def weights(allowed):
        common_comparisons = matches = signed_raw_matches = 0
        npairs = 0
        for r,g in product(range(s),repeat=2):
            if r == g:
                continue
            left = {v for rr,v in allowed if rr == r}
            right = {v for gg,v in allowed if gg == g}
            common = left & right
            intersections = []
            for side in (0,1):
                bank_r = set().union(*(banksets[r,col,side] for col in left))
                bank_g = set().union(*(banksets[g,col,side] for col in right))
                intersections.append(len(bank_r & bank_g))
            per_col = (1<<(s-1))**2 * intersections[0] * intersections[1]
            npairs += bool(common and per_col)
            common_comparisons += per_col*len(common)
            matches += per_col*sum(readings[r,v] == readings[g,v] for v in common)
            signed_raw_matches += per_col*sum(abs(raw_readings[r,v]) == abs(raw_readings[g,v]) for v in common)
        assert signed_raw_matches == common_comparisons
        return dict(ordered_pairs_with_positive_weight=npairs,weighted_comparisons=common_comparisons,
                    same_transferred_reading=matches,predicted_by_two_signed_raw_directions=signed_raw_matches)

    all_cells = set(readings)
    before,after = weights(all_cells),weights(keep)
    assert after["weighted_comparisons"] > 0 and after["same_transferred_reading"] == 0
    return dict(marks=len(marks),cap=cap,four_lines=four,partners=s,columns=len(columns),
                verified_change_of_base_identities=len(readings),surviving_switches_after_one_value=len(keep),
                untrimmed=before,after_trimming=after)


if __name__ == "__main__":
    print(json.dumps(dict(green=dict(linear_reuse=check_cusp(),two_probe_example=check_false_probes()),
                          erdos=check_switches()),indent=2))
