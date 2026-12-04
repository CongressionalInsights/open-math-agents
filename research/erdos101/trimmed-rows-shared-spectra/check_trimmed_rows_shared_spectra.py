"""Exact projected configurations for the slice construction and the shared direction spectra."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd
from random import Random
import json


def primitive(v):
    g = gcd(*v)
    assert g, "Zero does not represent a projective point"
    sign = next(x for x in reversed(v) if x)
    return tuple(x // (g if sign > 0 else -g) for x in v)


def cross(p, q):
    return primitive((p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0]))


def det(p, q, r):
    return (p[0]*(q[1]*r[2]-q[2]*r[1]) - p[1]*(q[0]*r[2]-q[2]*r[0])
            + p[2]*(q[0]*r[1]-q[1]*r[0]))


def combine(p, q, first=1, second=1):
    return tuple(first*x+second*y for x, y in zip(p, q))


def line_cap(marks, ordinary=None):
    """Each line is counted at its earliest point, keeping only one pencil in memory."""
    ordinary = set() if ordinary is None else ordinary
    points = sorted(marks)
    maximum = 1
    four = 0
    for i, p in enumerate(points):
        counts = Counter(cross(p, q) for q in points[i+1:])
        assert all(k == 1 or line not in ordinary for line,k in counts.items())
        if counts:
            maximum = max(maximum, 1+max(counts.values()))
            four += sum(k == 3 for k in counts.values())
    return maximum, four


def projection(dimension, seed):
    rng = Random(seed)
    matrix = [[rng.randrange(-10**8, 10**8) for _ in range(dimension)] for _ in range(3)]

    @lru_cache(None)
    def image(v):
        assert len(v) == dimension
        return primitive(tuple(sum(x*y for x, y in zip(row, v)) for row in matrix))
    return image


def bits(mask, dim):
    return tuple((mask >> i) & 1 for i in range(dim))


def full_rank_mod(rows, prime=1000000007):
    a = [[x % prime for x in r] for r in rows]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return False
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][i], -1, prime)
        for j in range(i+1, len(a)):
            coefficient = a[j][i]*inv % prime
            for k in range(i+1, len(a)):
                a[j][k] = (a[j][k]-coefficient*a[i][k]) % prime
    return True


def singular_exact(rows):
    """Fraction-free integer elimination is needed only when the modular minor vanishes."""
    a = [list(row) for row in rows]
    previous = 1
    for i in range(len(a)-1):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return True
        a[i], a[pivot] = a[pivot], a[i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k] = (a[i][i]*a[j][k]-a[j][i]*a[i][k]) // previous
        previous = a[i][i]
    return a[-1][-1] == 0


def green():
    m, q, s = 8, 4, 2
    project = projection(m+3, 690481)
    slices = {k: [b for b in range(1 << m) if b.bit_count() == k] for k in {s,q,q-s}}
    size = len(slices[q])
    origin = bits(slices[q][0], m)
    y0 = 60*size+3

    def cusp(t):
        w = t-y0
        return project((1, *origin, w, t**3-(1-w)*y0**3-w*(y0+1)**3))

    def cp(t):
        return cusp(t), cusp(t+1)

    cube_rows = [(project((0,*bits(a,m),1,0)), project((0,*bits(a,m),0,0))) for a in slices[s]]
    cube_cols = [(project((1,*bits(z,m),0,0)), project((1,*bits(z,m),-1,0))) for z in slices[q-s]]
    cube_outs = [(project((1,*bits(b,m),0,0)), project((1,*bits(b,m),1,0))) for b in slices[q]]
    core_rows = [cp(30*size+10*i) for i in range(size)]
    core_outs = [cp(y0+10*j) for j in range(size)]
    sums = range(size//2-1, 3*size//2-1)
    core_cols = [cp(-1-30*size-y0-10*k) for k in sums]
    assert core_outs[0] == cube_outs[0]
    rows = cube_rows + core_rows
    cols = cube_cols + core_cols
    outs = dict(cube_outs + core_outs)
    marks = {p for family in (rows, cols, outs.items()) for pair in family for p in pair}
    assert len(marks) == 2*(len(rows)+len(cols)+len(outs))
    cap, _ = line_cap(marks)
    assert cap == 3
    expected = {(a,z,b) for a,S in zip(cube_rows,slices[s]) for z,Z in zip(cube_cols,slices[q-s])
                for b,B in zip(cube_outs,slices[q]) if S & Z == 0 and S | Z == B}
    expected.update((a,core_cols[i+j-sums.start],b) for i,a in enumerate(core_rows)
                    for j,b in enumerate(core_outs) if i+j in sums)
    actual = set()
    for (a,ap), (z,zp) in product(rows, cols):
        la, lz = cross(ap,z), cross(a,zp)
        if la == lz:
            continue
        b = cross(la,lz)
        if b in outs and det(a,z,outs[b]) == 0:
            actual.add(((a,ap),(z,zp),(b,outs[b])))
    assert actual == expected
    degrees = [Counter(r[i] for r in actual) for i in range(3)]
    assert all(degrees[0][a] == comb(m-s,q-s) for a in cube_rows)
    assert all(degrees[1][z] == comb(m-q+s,s) for z in cube_cols)
    assert all(degrees[2][b] == comb(q,s) for b in cube_outs[1:])
    # A set fits degree d precisely when every full-size evaluation minor vanishes.
    assert all(det(*t) for t in combinations((b[0] for b in cube_outs), 3))
    fits = {}
    for degree in (2, 3):
        powers = [(i,j,degree-i-j) for i in range(degree+1) for j in range(degree-i+1)]
        evaluation = {p: tuple(p[0]**i*p[1]**j*p[2]**k for i,j,k in powers) for p in outs}
        width = len(powers)
        maximum = width-1
        checks = 0
        for a in cube_rows:
            row = sorted(b[0] for aa,_,b in actual if aa == a)
            dependent = set()
            for candidate in combinations(row, width):
                checks += 1
                data = [evaluation[x] for x in candidate]
                if not full_rank_mod(data) and singular_exact(data):
                    dependent.add(candidate)
            if dependent:
                for count in range(len(row), max(width-1,maximum), -1):
                    if any(all(face in dependent for face in combinations(subset,width))
                           for subset in combinations(row,count)):
                        maximum = count
                        break
        fits[degree] = dict(full_size_minors=checks,maximum_in_any_exceptional_row=maximum)
    return dict(marks=len(marks), cap=cap, records=len(actual), dense_core=3*size**2//4,
                exceptional_rows=len(cube_rows), outputs_in_each_bad_row=degrees[0][cube_rows[0]],
                least_degree=min(min(c.values()) for c in degrees), curve_fits=fits)


def erdos(s, d, T):
    times = tuple(range(10,10+T))
    dim = 2+2*s+2*d+T+2
    project = projection(dim, 101000+s*91+d)
    rst = tuple(range(13,13+s))
    sst = tuple(range(10*(T+20),10*(T+20)+s))
    payload_size = 1 << (2*d)
    zero = (0,)*s
    def vec(x,y,z,key,height):
        return (1,*x,*y,*z,*(int(i==key) for i in range(T+2)),height)
    def inf(x,y):
        return (0,*x,*y,*(0,)*(2*d+T+3))
    def axis(r):
        return tuple(int(i==r) for i in range(s))
    partners=[]
    for r in range(s):
        unit=axis(r)
        partners.append(tuple(map(project,[inf(unit,unit), inf(unit,tuple(-x for x in unit)),
                                           inf(unit,zero), inf(zero,unit)])))
    marks={p for f in partners for p in f}
    roots, columns, row_banks, base_ends = {}, {}, [{},{}], [{},{}]
    raw_parent={}
    def enter(v):
        p=project(v)
        marks.add(p)
        return p
    def outside(t,X,Y,P):
        return vec(X,tuple(t*y for y in Y),tuple(2*z for z in bits(P,2*d)),t-times[0],0)
    def bank(kind,X,P):
        v=tuple(z*step for z,step in zip(X,rst if kind==0 else sst))
        payload=tuple((2 if j<d else 1)*b for j,b in enumerate(bits(P,2*d)))
        return vec(v if kind==0 else zero, v if kind==1 else zero,payload,T+kind,1)
    def overflow(X,r):
        return X[:r]+(2,)+X[r+1:]
    for t,x,y,p in product(times, range(1<<s), range(1<<s), range(payload_size)):
        X,Y=bits(x,s),bits(y,s)
        raw=outside(t,X,Y,p)
        point=enter(raw)
        (roots if (x.bit_count()+y.bit_count())%2 else columns)[t,x,y,p]=point
        raw_parent[point]=raw
        for r in range(s):
            enter(outside(t,overflow(X,r),Y,p))
            enter(outside(t,X,overflow(Y,r),p))
    for kind,x,p in product(range(2),range(1<<s),range(payload_size)):
        X=bits(x,s);raw=bank(kind,X,p);point=enter(raw)
        (row_banks if x.bit_count()%2 else base_ends)[kind][x,p]=point
        raw_parent[point]=raw
        for r in range(s):
            enter(bank(kind,overflow(X,r),p))
    carrier_lines=set()
    for a in roots.values():
        for kind in (0,1):
            for b in base_ends[kind].values():
                m=enter(combine(raw_parent[a],raw_parent[b]))
                n=enter(combine(raw_parent[a],raw_parent[b],1,2))
                assert det(a,b,m)==det(a,b,n)==0 and len({a,b,m,n})==4
                carrier_lines.add(cross(a,b))
    C=T*2**(2*s-1);J=2**(s-1)
    N=(2+2*s)*C*4**d+(4+2*s)*J*4**d+4*s+4*C*J*12**d
    M=2*C*J*16**d
    assert len(marks)==N and len(carrier_lines)==M
    profiles={key:[] for key in columns}
    fixed_sites={}
    shapes=set()
    ordinary=set()
    direction_sites=set()
    for r,f in enumerate(partners):
        k,l=f[2],f[3]
        covered=set()
        for (t,x,y,p),v in columns.items():
            X,Y=bits(x,s),bits(y,s)
            a=roots[t,x^(1<<r),y,p]
            w=columns[t,x^(1<<r),y^(1<<r),p]
            dp=project(outside(t,overflow(X,r),Y,p))
            ep=project(outside(t,bits(x^(1<<r),s),overflow(Y,r),p))
            assert det(a,v,k)==det(a,dp,k)==det(a,w,l)==det(a,ep,l)==0
            site=cross(cross(v,w),cross(k,l))
            rev=cross(cross(dp,ep),cross(k,l))
            # Normalize using the actual q_i mark of F, recovering its signed direction gauge.
            def reading(S):
                return Fraction(det(k,S,a)*det(f[0],l,a),det(S,l,a)*det(k,f[0],a))
            gamma=reading(site)
            assert gamma == t*(1-2*X[r])*(1-2*Y[r])
            assert rev not in f and site not in f
            ordinary.add(cross(v,w))
            direction_sites.update((site,rev))
            shapes.add(reading(rev)/gamma)
            profiles[t,x,y,p].append(gamma)
            for kind, pivot, witness in ((0,k,v),(1,l,w)):
                for (j,P),u in row_banks[kind].items():
                    b=base_ends[kind][j^(1<<r),P]
                    extra=project(bank(kind,overflow(bits(j,s),r),P))
                    assert det(pivot,u,b)==det(pivot,b,extra)==0
                    base=cross(a,b)
                    covered.add(base)
                    chord=cross(u,witness)
                    ordinary.add(chord)
                    hit=cross(base,chord)
                    assert hit!=u and hit!=witness
                    if kind==0:
                        fixed_sites.setdefault((v,u),set()).add(hit)
        assert covered==carrier_lines
    assert all(len(sites)==s for sites in fixed_sites.values())
    joint={tuple(values) for values in profiles.values()}
    assert len(joint)==T*2**(s-1)
    assert all(len({z[r] for z in joint})==2*T for r in range(s))
    assert all(profiles[t,0,0,0]==[t]*s for t in times)
    assert all(len({(z[i],z[j]) for z in joint})<=4*T for i,j in combinations(range(s),2))
    cap,all_four=line_cap(marks,ordinary)
    def concurrency(site):
        assert site not in marks
        pencil=Counter(cross(site,p) for p in marks)
        return sum(count >= 2 for count in pencil.values())
    most_lines=max(map(concurrency,direction_sites))
    assert cap==4 and all_four>=M
    return dict(partners=s,payload_half_dimension=d,positive_magnitudes=T,marks=N,cap=cap,
                full_columns=len(columns),rows_per_middle=len(row_banks[0]),active_bases=M,
                all_four_point_lines=all_four,base_partner_incidences=s*M,
                ordinary_transfer_and_opposite_chords=len(ordinary),
                most_spanned_lines_through_a_tested_direction=most_lines,
                single_partner_values=2*T,joint_signed_profiles=len(joint),
                largest_two_partner_spectrum=max(len({(z[i],z[j]) for z in joint}) for i,j in combinations(range(s),2)),
                reciprocal_to_chord_factors=sorted(map(str,shapes)))


if __name__=="__main__":
    print(json.dumps(dict(green=green(), erdos=[erdos(2,1,3),erdos(3,0,2)]),indent=2))
