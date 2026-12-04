"""Exact rational configurations for two-probe closure and area comparisons in one pencil."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations, product
from math import comb, lcm
from pathlib import Path
import json

here = Path(__file__).resolve().parent
helper = "check_trimmed_rows_shared_spectra.py"
path = next(p for p in (here/helper,here.parent/"trimmed-rows-shared-spectra"/helper) if p.is_file())
spec = spec_from_file_location("integer_geometry",path)
geo = module_from_spec(spec)
spec.loader.exec_module(geo)
cross,det = geo.cross,geo.det


def vector(x,y,z,t):
    w = (t-y)*(t-z)
    row = [Q(1),x,x*x,w,x*w]
    den = lcm(*(a.denominator for a in row))
    return tuple(int(den*a) for a in row)


def green(m=5):
    index = range(-m,m+1)

    def nodal(t):
        t = Q(t)
        a,b = t.numerator,t.denominator
        return geo.primitive((a*b*b,a*a*b,b**3-a**3))

    b,bp,o = nodal(3),nodal(-3),(0,1,0)
    assert det(b,bp,o)

    def chart(p):
        return geo.primitive((det(p,bp,o),det(b,p,o),det(b,bp,p)))

    def pair(t):
        return chart(nodal(t)),chart(nodal(-t))

    families = [{i:pair(size*Q(5)**i) for i in index} for size in (Q(2),Q(-1,6),Q(3))]
    # The column exponent is the negative of the row-plus-output exponent.
    families[1] = {-k:col for k,col in families[1].items()}
    rows,cols,outs = families
    def xy(p):
        return Q(p[0],p[2]),Q(p[1],p[2])
    t0 = xy(chart(nodal(Q(1,9))))[1]
    t1 = (xy(rows[0][0])[1]+xy(cols[0][0])[1])/2
    t2 = 2*t1-t0
    assert t0 != t1

    def reflect(p):
        x,y,h = p
        return geo.primitive((x*t1.denominator,2*t1.numerator*h-y*t1.denominator,h*t1.denominator))

    reflected = [{i:tuple(reflect(p) for p in ps) for i,ps in family.items()}
                 for family in (cols,rows,outs)]
    protected = {p for family in families for p in family[0]}
    assert all(reflected[i][0] == family[0] for i,family in enumerate(families))
    marks_a = {p for family in families for ps in family.values() for p in ps}
    marks_b = {p for family in reflected for ps in family.values() for p in ps}
    bad = (marks_a & marks_b) - protected
    for family in families+reflected:
        for k in [k for k,ps in family.items() if bad.intersection(ps)]:
            del family[k]
    allroles = [set(family.values())|set(other.values()) for family,other in zip(families,reflected)]
    marks = {p for role in allroles for ps in role for p in ps}
    assert len(marks) == 2*sum(map(len,allroles))
    cap,_ = geo.line_cap(marks)
    assert cap <= 6

    def proper(rec):
        (p,pp),(z,zp),(b,bp) = rec
        return (len({p,pp,z,zp,b,bp}) == 6 and cross(pp,z) != cross(p,zp)
                and det(pp,z,b) == det(p,zp,b) == det(p,z,bp) == 0)

    def core(i,k,j):
        return rows[i],cols[k],outs[j]

    recs = {core(i,i+j,j) for i in rows for j in outs if i+j in cols}
    rr,rc,ro = reflected
    recs.update((rr[k],rc[k-j],ro[j]) for k in rr for j in ro if k-j in rc)
    assert all(map(proper,recs))
    original_outputs = {bb for pp,_,bb in recs if pp == rows[0]}
    trimmed = {r for r in recs if r[2] in original_outputs}
    by_output = dict(allroles[2])
    actual = set()
    for row,col in product(allroles[0],allroles[1]):
        p,pp = row
        z,zp = col
        first,second = cross(pp,z),cross(p,zp)
        if first != second:
            bb = cross(first,second)
            if bb in by_output and det(p,z,by_output[bb]) == 0:
                actual.add((row,col,(bb,by_output[bb])))
    assert recs <= actual
    global_degree = Counter(r[2] for r in recs)
    degrees = [Counter(r[k] for r in trimmed) for k in range(3)]
    assert set(degrees[1]) == allroles[1]
    beta = min(len(original_outputs), min(global_degree[b] for b in original_outputs))/Q(len(marks))
    assert min(degrees[1].values()) >= beta**2*len(marks)/2

    def fiber(rec):
        (p,pp),(z,zp),bb = rec
        x,y = xy(p)
        xx,h = xy(z)
        assert xx == x and xy(pp)[1] == h and xy(zp)[1] == y
        assert bb == outs[0]
        return x,y,h

    star = [core(i,i,0) for i in rows if i in cols]
    reflected_star = [(rr[i],rc[i],ro[0]) for i in rc if i in rr]
    rays = {r:fiber(r) for r in star+reflected_star}
    true_rays = {r:rays[r] for r in star}
    assert len({x for x,_,_ in true_rays.values()}) == len(star)
    ev = {(r,t):vector(*ray,t) for r,ray in rays.items() for t in (t0,t1,t2)}
    def passes(sample,t):
        return geo.singular_exact([ev[r,t] for r in sample])

    # For a genuine cubic away from its exceptional probe, the four functions
    # 1, x, x², W are independent on each four distinct verticals.
    assert all(not geo.singular_exact([ev[r,t][:4] for r in group])
               for group in combinations(star,4) for t in (t1,t2))
    assert all(geo.singular_exact([ev[r,t0][:4] for r in group]) for group in combinations(star,4))
    # Check W at the exceptional probe is affine, including the fifth vector coordinate.
    affine_points = []
    for x,y,z in true_rays.values():
        w = (t0-y)*(t0-z)
        d = lcm(x.denominator,w.denominator)
        affine_points.append((int(d*x),int(d*w),d))
    assert all(det(affine_points[0],affine_points[1],p) == 0 for p in affine_points[2:])
    assert all(passes(group,t) for group in combinations(star,5) for t in (t0,t1,t2))
    count = both = all_three = 0
    for fours in combinations(star,4):
        used = {rays[r][0] for r in fours}
        for last in reflected_star:
            x,y,z = rays[last]
            if x in used or y+z == 2*t1:
                continue
            sample = (*fours,last)
            count += 1
            both += passes(sample,t0) and passes(sample,t1)
            all_three += passes(sample,t2)
    assert count and both == count and all_three == 0
    @lru_cache(None)
    def rank_four(group,t):
        rows = [ev[r,t] for r in group]
        return any(not geo.singular_exact([(*row[:3],row[j]) for row in rows]) for j in (3,4))
    same_two = triples = regular_two = regular_failures = distinct_fives = 0
    for sample in combinations(rays,5):
        if len({rays[r][0] for r in sample}) != 5:
            continue
        distinct_fives += 1
        if all(passes(sample,t) for t in (t0,t1)):
            same_two += 1
            success = passes(sample,t2)
            triples += success
            if all(rank_four(four,t) for four in combinations(sample,4) for t in (t0,t1)):
                regular_two += 1
                regular_failures += not success
    return dict(marks=len(marks),line_cap=cap,core_records=len(recs),all_genuine_records=len(actual),records_into_designated_outputs=len(trimmed),
                outputs_of_designated_row=len(original_outputs),minimum_restricted_degrees=[min(d.values()) for d in degrees],
                first_block_rays=len(star),second_block_rays=len(reflected_star),pure_five_ray_sets=comb(len(star),5),
                mixed_sets_passing_both_but_failing_third=count,
                tested_five_ray_sets=distinct_fives,passing_two=same_two,passing_three=triples,
                passing_two_with_every_four_independent=regular_two,third_probe_failures_among_these=regular_failures,probes=list(map(str,(t0,t1,t2))))


def coordinate(zero,inf,one,p,off):
    return Q(det(zero,p,off)*det(one,inf,off),det(p,inf,off)*det(zero,one,off))


def dyadic(q):
    return q>0 and (q.numerator & (q.numerator-1)) == 0 and (q.denominator & (q.denominator-1)) == 0


def half_interval(q):
    while q >= 1:
        q /= 2
    while q < Q(1,2):
        q *= 2
    return q


def menu(areas):
    # For positive absolute opposite products A,B,C with one the sum of the other two.
    out = set()
    for large,major,minor in permutations(range(3)):
        weights = [Q(0)]*3
        weights[large] = 1
        weights[major] = half_interval(Q(areas[major],areas[large]))
        weights[minor] = 1-weights[major]
        if dyadic(weights[minor]*Q(areas[large],areas[minor])):
            j = weights[0]/weights[1]
            out.add(-j if large == 2 else j)
    return out


def erdos():
    s,times = 3,(3,4)
    mask,odds = range(1<<s),[1,2,4,7]
    zero = (0,)*s
    project = geo.projection(2+2*s+len(times)+2,101273)
    marks = set()
    def enter(raw):
        p = project(raw)
        marks.add(p)
        return p
    def raw(X,Y,key,h):
        return (1,*X,*Y,*(int(i==key) for i in range(len(times)+2)),h)
    def inf(X,Y):
        return (0,*X,*Y,*(0,)*(len(times)+3))
    def bits(x):
        return geo.bits(x,s)
    def over(X,r):
        return X[:r]+(2,)+X[r+1:]
    def layer(t,X,Y):
        return raw(X,tuple(t*y for y in Y),t-times[0],0)
    def bank(side,X):
        v = tuple(y*((13 if side==0 else 220)+r) for r,y in enumerate(X))
        return raw(v if side==0 else zero,v if side==1 else zero,len(times)+side,1)
    roots, columns = {}, {}
    for t,x,y in product(times,mask,mask):
        X,Y = bits(x),bits(y)
        a = layer(t,X,Y)
        p = enter(a)
        if (x.bit_count()+y.bit_count())%2:
            roots[t,x,y] = a
        else:
            columns[t,x,y] = p
        for r in range(s):
            enter(layer(t,over(X,r),Y))
            enter(layer(t,X,over(Y,r)))
    for side,x in product((0,1),mask):
        enter(bank(side,bits(x)))
        for r in range(s):
            enter(bank(side,over(bits(x),r)))
    bases = [set(),set()]
    for a,side,x in product(roots.values(),(0,1),mask):
        if x in odds:
            continue
        b = bank(side,bits(x))
        h,j = enter(geo.combine(a,b)),enter(geo.combine(a,b,1,2))
        A,B = project(a),project(b)
        assert len({A,B,h,j}) == 4 and det(A,B,h) == det(A,B,j) == 0
        bases[side].add(cross(A,B))
    shared_base = [cross(project(roots[times[0],1,0]),project(bank(side,zero))) for side in (0,1)]
    data = {}
    partners = []
    for r in range(s):
        unit = bits(1<<r)
        qi,qj,k,l = tuple(enter(w) for w in (inf(unit,unit), inf(unit,tuple(-z for z in unit)),
                                             inf(unit,zero),inf(zero,unit)))
        F = cross(k,l)
        partners.append({qi,qj,k,l})
        witnessed = [set(),set()]
        for key,v in columns.items():
            t,x,y = key
            a = project(roots[t,x^(1<<r),y])
            w = columns[t,x^(1<<r),y^(1<<r)]
            d = project(layer(t,over(bits(x),r),bits(y)))
            e = project(layer(t,bits(x^(1<<r)),over(bits(y),r)))
            assert len({a,v,d,k}) == len({a,w,e,l}) == 4
            assert det(k,a,v) == det(k,a,d) == det(l,a,w) == det(l,a,e) == 0
            g = coordinate(k,l,qi,cross(F,cross(v,w)),a)
            mu = coordinate(l,a,e,w,k)
            J = coordinate(a,k,v,cross(cross(a,k),cross(qi,e)),l)
            P = det(v,qi,l)*det(v,e,k)
            B = det(v,qi,k)*det(v,e,l)
            C = det(v,qi,e)*det(v,l,k)
            assert P-B == C and Q(P,B) == J == g*mu and C
            data[r,key] = J,(abs(P),abs(B),abs(C))
            for side,pivot in enumerate((k,l)):
                for j in odds:
                    u = project(bank(side,bits(j)))
                    bb = project(bank(side,bits(j^(1<<r))))
                    fourth = project(bank(side,over(bits(j),r)))
                    assert det(pivot,u,bb) == det(pivot,bb,fourth) == 0
                    base = cross(a,bb)
                    assert base in bases[side] and all(sum(i*j for i,j in zip(base,p)) for p in partners[-1])
                    witnessed[side].add(base)
        assert all(shared_base[side] in witnessed[side] and witnessed[side]==bases[side] for side in (0,1))
    assert all(a.isdisjoint(b) for a,b in combinations(partners,2))
    cap,four = geo.line_cap(marks)
    assert cap == 4
    tested = allowed = changed = 0
    reference_supports = set()
    for col in columns:
        # The same j=1 mate in each bank succeeds everywhere, and the independently
        # chosen two original base lines above are witnessed on all three partners.
        for f,g in permutations(range(s),2):
            J,A = data[f,col]
            Jg,B = data[g,col]
            options = menu(B)
            assert Jg in options and len(options) <= 6
            if Jg == 3:
                reference_supports.add(tuple(sorted(options)))
            tested += 1
            yes = all(dyadic(Q(A[i]*B[1],B[i]*A[1])) for i in (0,2))
            assert yes == (J in options)
            if yes:
                allowed += 1
                changed += J != Jg
    expected = (Q(-3),Q(3,4),Q(3,2),Q(3))
    assert reference_supports == {expected} and changed>0 and allowed<tested
    return dict(marks=len(marks),line_cap=cap,four_lines=four,genuine_bases_in_each_shared_bank=list(map(len,bases)),
                common_witnesses=len(columns),switches=len(data),ordered_shared_witness_comparisons=tested,
                comparisons_with_dyadic_area_ratios=allowed,dyadic_comparisons_with_changed_reading=changed,
                admissible_readings_at_reference_three=list(map(str,expected)))


if __name__ == "__main__":
    print(json.dumps(dict(green=green(),erdos=erdos()),indent=2))
