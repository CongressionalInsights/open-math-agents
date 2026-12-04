"""Finite certificates for the anchored-probe and multiplicative-rank results."""
from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import prod
from pathlib import Path
import json

import sympy as sp
from sympy.ntheory.modular import crt

here = Path(__file__).resolve().parent
helper_name = "check_trimmed_rows_shared_spectra.py"
helper = next(p for p in (here/helper_name,here.parent/"trimmed-rows-shared-spectra"/helper_name) if p.is_file())
spec = spec_from_file_location("integer_geometry",helper)
geo = module_from_spec(spec)
spec.loader.exec_module(geo)
cross,det = geo.cross,geo.det

prime = 1000000007


def normal(v):
    last = next(x%prime for x in reversed(v) if x%prime)
    inv = pow(last,-1,prime)
    return tuple(int(x*inv%prime) for x in v)


def cross_mod(p,q):
    return normal((p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]))


def dot(p,q):
    return sum(a*b for a,b in zip(p,q))%prime


def cap_mod(points):
    pts = sorted(points)
    return max(1+max(Counter(cross_mod(p,q) for q in pts[i+1:]).values(),default=0)
               for i,p in enumerate(pts))


def cusp(t):
    return normal((4-t,t-3,t**3-37*t+84))


def cubic(perturb):
    X,Y,H = sp.symbols("X Y H")
    f = (27*X+64*Y+H)*(X+Y)**2-(3*X+4*Y)**3
    f += perturb*(26*Y-H)*(24*X+H)*(11*X+H)
    f = sp.expand(f)
    d = f.subs(H,1).coeff(Y,2)
    b = f.subs(H,1).coeff(Y,1)
    a = f.subs(H,1).coeff(Y,0)
    delta = sp.Poly(sp.expand(b*b-4*d*a),X)
    assert d != 0 and sp.gcd(sp.gcd(d,b),a) == 1
    # Both anchor readings are exact over Q. The first is the same rational
    # function in the two blocks and the second is affine on each block.
    assert sp.cancel(f.subs({Y:sp.Rational(1,26),H:1})/d -
                     (24*X+1)*(39*X+1)/(676*(11*X+1))) == 0
    assert sp.cancel(f.subs({Y:sp.Rational(1,12),H:1})/d -
                     (1+168*perturb)*(24*X+1)/144) == 0
    if perturb:
        # The quadratic cover of the x-line has four simple finite branch
        # roots. The three simple points at infinity give good reduction too.
        assert sp.degree(sp.gcd(delta,delta.diff())) == 0
        reduced = sp.Poly(delta.as_expr(),X,modulus=prime)
        assert reduced.degree() == 4 and reduced.gcd(reduced.diff()).degree() == 0
        assert sp.Poly(d,X,modulus=prime).gcd(sp.Poly(b,X,modulus=prime)).degree() == 0
        leading = sp.expand(f.subs(H,0) - X*Y*((10+6864*perturb)*X+11*Y))
        assert leading == 0 and (10+6864*perturb)*11 % prime != 0
    fn = sp.lambdify((X,Y,H),f,"math")
    df = sp.lambdify((X,Y,H),[f.diff(w) for w in (X,Y,H)],"math")

    def residual(p,q):
        assert fn(*p)%prime == fn(*q)%prime == 0
        if p != q:
            a,b = dot(df(*q),p),dot(df(*p),q)
        else:
            grad = [int(g%prime) for g in df(*p)]
            assert any(grad)
            # A point on the tangent other than p, chosen by a rule that also
            # has a rational lift. Use a coordinate axis off the tangent dual point.
            for axis in ((1,0,0),(0,1,0),(0,0,1)):
                if all(grad[i]*axis[j]%prime == grad[j]*axis[i]%prime for i,j in combinations(range(3),2)):
                    continue
                candidate = cross_mod(grad,axis)
                if candidate != p:
                    q = candidate
                    break
            else:
                raise AssertionError("Missing tangent direction")
            a,b = fn(*q)%prime,dot(df(*q),p)
        out = normal(tuple(a*u-b*v for u,v in zip(p,q)))
        assert fn(*out)%prime == 0
        return out
    return residual


def green(m=5,step_a=37,step_b=17,perturb=1):
    residual = cubic(perturb)
    anchor, mate = cusp(3),cusp(4)
    def walk(p,distance):
        u,v = (anchor,mate) if distance>=0 else (mate,anchor)
        for _ in range(abs(distance)):
            p = residual(u,residual(v,p))
        return p

    indices = range(-m,m+1)
    A = [{i:(cusp(seed+sign*i*step_a),cusp(seed+1+sign*i*step_a)) for i in indices}
         for seed,sign in ((-9,1),(5,-1),(3,1))]
    B = [{i:(walk(cusp(seed),sign*i*step_b),walk(cusp(seed+1),sign*i*step_b)) for i in indices}
         for seed,sign in ((-9,1),(5,-1),(3,1))]
    roles = [set(a.values())|set(b.values()) for a,b in zip(A,B)]
    points = {p for role in roles for pair in role for p in pair}
    assert len(points) == 2*sum(map(len,roles))
    cap = cap_mod(points)
    assert cap == 3
    selected = {(rows[i],cols[i+j],outs[j]) for rows,cols,outs in (A,B)
                for i,j in product(indices,repeat=2) if i+j in indices}
    by_out = dict(roles[2])
    actual = set()
    for row,col in product(*roles[:2]):
        p,pp = row
        z,zp = col
        first,second = cross_mod(pp,z),cross_mod(p,zp)
        if first != second:
            hit = cross_mod(first,second)
            if hit in by_out and det(p,z,by_out[hit])%prime == 0:
                actual.add((row,col,(hit,by_out[hit])))
    assert selected == actual
    anchors = {out for row,_,out in actual if row == A[0][0]}
    assert anchors == roles[2]
    neighbors = [{pair:{rec[2] for rec in actual if rec[k] == pair} for pair in roles[k]} for k in (0,1)]
    central = A[2][0]
    rays = {rec for rec in actual if rec[2] == central}
    def xy(p):
        return tuple(a*pow(p[2],-1,prime)%prime for a in p[:2])
    def evaluation(rec,t):
        (p,pp),(z,zp),_ = rec
        x,y = xy(p)
        xx,h = xy(z)
        assert xx == x and xy(pp)[1] == h and xy(zp)[1] == y
        w = (t-y)*(t-h)%prime
        return (1,x,x*x%prime,w,x*w%prime)
    t,u = [xy(p)[1] for p in A[0][0]]
    assert t*26%prime == u*12%prime == 1
    heights = (t,u,(2*u-t)%prime)
    ev = {(r,h):evaluation(r,h) for r in rays for h in heights}
    bank_a,bank_b = [{(rows[i],cols[i],outs[0]) for i in indices} for rows,cols,outs in (A,B)]
    assert bank_a|bank_b == rays and len(bank_a & bank_b) == 1
    first = both = closed = common = common_pass = common_closed = common_weight = 0
    for sample in combinations(rays,5):
        # The two pencils of cubics certify the positive tests over the rationals.
        # Determinants nonzero modulo the prime certify the negative tests there.
        na,nb = sum(r in bank_a for r in sample),sum(r in bank_b for r in sample)
        prediction = (True,max(na,nb)>=4,max(na,nb)==5)
        passed = tuple(not geo.full_rank_mod([ev[r,h] for r in sample],prime) for h in heights)
        assert passed[0] and passed[1]==prediction[1]
        if passed[1]:
            assert passed[2]==prediction[2]
        first += 1
        both += passed[1]
        closed += passed[1] and passed[2]
        row_alts,col_alts = [set.intersection(*(neighbors[k][r[k]] for r in sample))-{central} for k in (0,1)]
        if len(row_alts)>=2 and len(col_alts)>=2:
            common += 1
            common_pass += passed[1]
            common_closed += passed[1] and passed[2]
        common_weight += len(row_alts)*len(col_alts)-len(row_alts & col_alts)
    return dict(m=m,rational_translation_steps=[step_a,step_b],reduction_prime=prime,marks=len(points),cap=cap,
                induced_records=len(actual),designated_outputs=len(anchors),
                minimum_degrees=[min(Counter(r[k] for r in actual).values()) for k in range(3)],
                central_rays=len(rays),first_probe=first,both_probes=both,all_three=closed,
                two_probe_false_positives=both-closed,with_two_other_outputs_in_each_role=common,
                both_among_these=common_pass,all_three_among_these=common_closed,
                distinct_ordered_alternative_output_pairs_over_all_fives=common_weight)


def coordinate(zero,inf,one,p,off):
    return Q(det(zero,p,off)*det(one,inf,off),det(p,inf,off)*det(zero,one,off))


def erdos():
    s = 3
    signs = sorted({a*(4**r) for r in range(s) for a in (-2,-1,1,2)})
    moduli = []
    q = max(signs)-min(signs)
    for _ in signs:
        q = int(sp.nextprime(q))
        moduli.append(q)
    tau = int(crt(moduli,[pow(c,-1,p) for c,p in zip(signs,moduli)])[0])
    times = (tau,)
    assigned = dict(zip(signs,moduli))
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
        return raw(X,tuple(t*(4**r)*y for r,y in enumerate(Y)),t-times[0],0)
    def bank(side,X):
        v = tuple(y*((13+r) if side==0 else 4**r*(3*tau+20+r)) for r,y in enumerate(X))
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
            jcoef = (1-2*bits(x)[r])*(2-bits(y)[r])*4**r
            assert g == tau*4**r*(1-2*bits(x)[r])*(1-2*bits(y)[r]) and mu in (Q(2),Q(-1))
            assert J == jcoef*tau and jcoef in assigned
            data[r,key] = jcoef,(abs(P),abs(B),abs(C))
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
    assert all((1-c*tau)%p==0 and all((1-d*tau)%p for d in signs if d!=c) for c,p in assigned.items())
    ranked = 0
    for key in columns:
        coeffs = [data[r,key][0] for r in range(s)]
        assert len(set(map(abs,coeffs))) == s
        for g in range(s):
            rows = []
            for r in range(s):
                if r == g:
                    continue
                cr,fr = data[r,key]
                cg,fg = data[g,key]
                x = Q(fr[0]*fg[1],fr[1]*fg[0])
                y = Q(fr[2]*fg[1],fr[1]*fg[2])
                assert x == abs(Q(cr,cg)) and y == abs(Q(1-cr*tau,1-cg*tau))
                assert x.numerator.bit_count()==x.denominator.bit_count()==1
                def valuation(a,p):
                    e=0
                    while a%p==0:
                        e+=1
                        a//=p
                    return e
                rows.append([valuation(y.numerator,assigned[c])-valuation(y.denominator,assigned[c])
                             for j,c in enumerate(coeffs) if j!=g])
            assert sp.Matrix(rows).rank()==s-1
            ranked += 1
    per_witness = s*(s-1)
    nw = len(columns)*len(odds)**2*prod(map(len,bases))
    return dict(partners=s,marks=len(marks),cap=cap,four_lines=four,columns=len(columns),
                row_mates_per_bank=len(odds),common_bases_per_bank=list(map(len,bases)),single_integer_parameter=str(tau),
                private_primes=dict((str(c),p) for c,p in assigned.items()),full_shared_witnesses=nw,
                successful_ordered_comparisons=nw*per_witness,verified_pencil_identities=len(data),
                verified_reference_rank_matrices=ranked,rank_at_every_reference=s-1)


if __name__ == "__main__":
    print(json.dumps(dict(green=green(),erdos=erdos()),indent=2))
