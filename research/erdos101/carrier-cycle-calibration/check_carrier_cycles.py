"""Exact tests for cycles and map certificates at a fixed marked frame.

Python 3 standard library. No enumeration of large point sets is required.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product

SLOPE = (Q(1), Q(1, 2), Q(2), Q(-1))
OFFSET = (Q(0), Q(-3, 2), Q(4), Q(5))
CENTRES = tuple(map(Q, (0, 1, 5, 4, 6))) + (Q(-3, 2), Q(-9, 5), Q(24, 5))
STATIONS = (1, 2)


def affine_coeff(k, row):
    return (SLOPE[row], Q(1)) if k == 1 else ((6*SLOPE[row]-1)/5, Q(6, 5))


def branch_certificate():
    counts = Counter()
    exceptional = []
    worst = Q(0)
    for i, j, k, l, r, w in product(range(4), range(4), STATIONS, STATIONS, STATIONS, CENTRES):
        if i == j == 0:
            continue
        a, b = affine_coeff(k, i)
        c, e = affine_coeff(l, j)
        x, f = affine_coeff(r, i)
        y, _ = affine_coeff(r, j)
        L, P, R = y*a-x*c, y*b-f, f-x*e
        mean = L*w + P*OFFSET[i] + R*OFFSET[j]
        if mean:
            worst = max(worst, (12*abs(L)+3*(abs(P)+abs(R)))/abs(mean))
            counts["separated"] += 1
        elif i == j and L == 0 and P == -R != 0:
            counts["different heights"] += 1
        elif L == 0 and ((i == 0 and R == 0 != P) or (j == 0 and P == 0 != R)):
            counts["different from root"] += 1
        else:
            exceptional.append((i,j,k,l,r,w))
    assert counts == {"separated":670, "different heights":96, "different from root":192}
    assert worst == 225
    assert set(exceptional) == {(1,2,1,2,1,1),(2,1,2,1,1,1)}
    assert min(abs(Q(-1)-w) for w in CENTRES) == Q(1,2)
    crosses = [(OFFSET[j]-OFFSET[i])/(SLOPE[i]-SLOPE[j]) for i,j in combinations(range(4),2)]
    assert min(abs(c-d) for c,d in combinations(crosses,2)) == Q(1,3)
    assert min(abs(c-d) for c,d in product(crosses,CENTRES)) == Q(1,3)
    print("960 branch and input intervals: 670 separated, 288 nonzero height differences, "
          "2 impossible root returns. Largest error ratio 225; construction uses N=1000m.")


def row_table(m, q):
    N = 1000*m
    return ([(0, Q(2*r)) for r in range(q+1)]
            + [(j, OFFSET[j]*N + (-i if j == 1 else 2*i))
               for j in (1,2,3) for i in range(1,m+1)])


def ordinate(k, row, u):
    kind, offset = row
    if k == 1:
        return 3*(SLOPE[kind]*u+offset)
    return (6*SLOPE[kind]-1)*u+6*offset


def point(row):
    kind, offset = row
    x = 1/(1-3*SLOPE[kind])
    return (x, x*3*offset)


def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def period(a, edges):
    x = edges[a]
    for k in range(1, len(edges)+1):
        if x == a:
            return k
        if x not in edges:
            return 0
        x = edges[x]
    return 0


def real_frames(m, q):
    N = 1000*m
    rows = row_table(m,q)
    actual_inputs = set()
    tally = Counter()
    def observed(x):
        assert (10*x).denominator == 1 and min(abs(x-c*N) for c in CENTRES) <= 12*m
        actual_inputs.add(x)
    for (root, u, t) in product(rows[:q+1], range(0,2*q+1,2), range(0,2*q+1,2)):
        z = N+t
        observed(Q(u)); observed(Q(z))
        d = ordinate(1,root,z)
        G, F, alternate = {}, {}, {}
        for s in rows:
            if s == root:
                continue
            kind, offset = s
            g = (z+root[1]-offset)/SLOPE[kind]
            f = SLOPE[kind]*u+offset-root[1]
            h = ((6*SLOPE[kind]-1)*u+6*(offset-root[1]))/5
            for value in (g,f,h):
                observed(value)
            assert ordinate(1,s,g) == d and ordinate(1,root,f) == ordinate(1,s,u)
            assert ordinate(2,root,h) == ordinate(2,s,u)
            assert g not in G and f not in F.values()
            G[g], F[g], alternate[g] = s, f, h
        assert G.keys().isdisjoint(alternate.values())
        cycles = Counter(period(g,F) for g in G)
        assert set(cycles) <= {0,3} and cycles[3] >= 3*(m-7*q)
        if q == 0:
            assert cycles == {3:3*m}
        tally.update(cycles)
    # Realize the whole subtable on the columns actually used by the tests.
    for s,k in product(rows,STATIONS):
        for u in actual_inputs:
            assert area(point(s),(0,u),(k,ordinate(k,s,u))) == 0
    for u in actual_inputs:
        assert len({ordinate(1,s,u) for s in rows}) == len(rows)
    for a,b,c in combinations(rows,3):
        if len({a[0],b[0],c[0]}) == 3:
            assert area(point(a),point(b),point(c)) != 0
    print(f"Real table m={m}, q={q}: {(q+1)**3} fixed frames, {tally[3]} edges on 3-cycles, "
          f"{tally[0]} on paths, 0 reciprocals. Checked {len(rows)*len(actual_inputs)} "
          "distinct selected four-point carriers on the used columns.")


def normalized_line(p, q):
    a,b,c = (p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0])
    first = next(i for i in (a,b,c) if i)
    return tuple(Q(i,first) for i in (a,b,c))


def complete_carriers(core, carriers):
    pts = set(core)
    cnt = Counter(normalized_line(p,q) for p,q in combinations(core,2))
    for group in carriers:
        p,q = sorted(group)[:2]
        for i in range(1,10000):
            if len(group)==4:
                break
            raw = tuple(p[k]+i*q[k] for k in range(3))
            scale = next(x for x in reversed(raw) if x)
            h = tuple(Q(x,scale) for x in raw)
            if h in pts:
                continue
            extra = {normalized_line(h,x) for x in pts-group}
            if extra.isdisjoint(cnt):
                cnt.update(normalized_line(h,x) for x in pts)
                group.add(h); pts.add(h)
        assert len(group)==4
    assert max(cnt.values()) == 6 and sum(k==6 for k in cnt.values()) == len(carriers)
    return pts


def pencil_model(target):
    """Make the directed graph physically, in an affine chart with u,d at infinity."""
    a,u,d = (0,0,1),(1,0,0),(0,1,0)
    slopes = list(target)
    # Deterministic rational choices, checked exhaustively for unintended triples.
    # Trial selection avoids accidental incidences. The paper gives generic existence.
    for trial in range(1, 100):
        V, P, S = {}, {}, {}
        for i,t in enumerate(slopes,1):
            x = Q(37*i**3 + 149*i + 131*trial)
            y = Q(71*i**5 + 103*i**2 + 59*trial*trial)
            V[t] = (x,t*x,1)
            P[target[t]] = (y/target[t],y,1)
            S[t] = (x,y,1)
        core = [a,u,d,*V.values(),*P.values(),*S.values()]
        carriers = [set((a,V[t],P[t])) for t in slopes]
        carriers += [set((u,S[t],P[target[t]])) for t in slopes]
        carriers += [set((d,S[t],V[t])) for t in slopes]
        cnt = Counter(normalized_line(p,q) for p,q in combinations(core,2))
        if max(cnt.values()) == 3 and sum(k==3 for k in cnt.values()) == len(carriers):
            break
    else:
        raise AssertionError("No suitable rational sample")
    carriers.extend([{a,u},{a,d}])
    pts = complete_carriers(core, carriers)
    assert len(pts)==6*len(slopes)+7
    for t in slopes:
        assert normalized_line(a,V[t]) == normalized_line(a,P[t])
        assert normalized_line(u,S[t]) == normalized_line(u,P[target[t]])
        assert normalized_line(d,S[t]) == normalized_line(d,V[t])
    return len(pts), len(carriers)


def cr(a,b,c,d):
    return (a-c)*(b-d)/((a-d)*(b-c))


def orientation(a,b,c):
    return (a-b)*(b-c)*(c-a)>0


def cycles_and_calibrations():
    def mob(x):
        return -1/(x+1)
    phi = {}
    for s in map(Q,(2,4)):
        phi[s],phi[mob(s)],phi[mob(mob(s))] = mob(s), mob(mob(s)), s
    assert set(phi)==set(phi.values()) and all(period(g,phi)==3 for g in phi)
    for A in combinations(phi,4):
        assert cr(*A)==cr(*(phi[x] for x in A))
    for A in combinations(phi,3):
        assert orientation(*A)==orientation(*(phi[x] for x in A))
    print("Cap-four order-three projectivity:", pencil_model(phi), "points and four-point lines.")

    pts = list(map(Q,range(1,9)))
    # A reflection composed with disjoint adjacent transpositions in its left half.
    changed = [pts[1],pts[0],pts[3],pts[2],*pts[4:]]
    pi = {x:9-y for x,y in zip(pts,changed)}
    wrong = sum(orientation(*A)==orientation(*(pi[x] for x in A)) for A in combinations(pts,3))
    assert wrong == len(pts)*(len(pts)-2)//4 and all(period(x,pi)==4 for x in pts)
    print("Cap-four order example:",pencil_model(pi),f"points and lines; {wrong} positive triples.")

    ordered = list(map(Q,range(1,13)))
    actual = {x:13-x for x in ordered}
    actual[1],actual[2] = actual[2],actual[1]
    A=(Q(3),Q(4),Q(5))
    failed=sum(cr(*A,x)!=cr(*(actual[y] for y in A),actual[x]) for x in ordered if x not in A)
    reciprocal=sum(period(x,actual)==2 for x in ordered)
    assert failed==2 and reciprocal==8 and orientation(*A)!=orientation(*(actual[x] for x in A))
    assert pencil_model(actual)==(79,38)
    print("Positive cap-four sample: 79 points and 38 four-point lines, 2 calibration "
          "failures and 8 reciprocal edges. The finite lower bound gives 6.")

    long_orbit=[Q((-2)**i) for i in range(8)]
    wrap=dict(zip(long_orbit,long_orbit[1:]+long_orbit[:1]))
    assert all(period(x,wrap)==8 for x in long_orbit) and sum(wrap[x]!=-2*x for x in long_orbit)==1

    # Finite cross-ratio criterion, checked on every permutation of six directions.
    pts = list(map(Q,range(1,7)))
    for image in permutations(pts):
        pi = dict(zip(pts,image))
        lengths = [period(x,pi) for x in pts]
        two = lengths.count(2)
        V=sum(orientation(*A)==orientation(*(pi[x] for x in A)) for A in combinations(pts,3))
        assert (two+2)*len(pts)+12*V >= len(pts)**2
        for A in combinations(pts,3):
            if orientation(*A)==orientation(*(pi[x] for x in A)):
                continue
            bad = sum(cr(*A,y)!=cr(*(pi[x] for x in A),pi[y]) for y in pts if y not in A)
            for L in (2,3,4,5,6):
                if sum(2<=k<=L for k in lengths)>L*bad:
                    assert two >= len(pts)-2*bad-2
    print("Checked the short-cycle / cross-ratio bound on every permutation of six directions.")



def physical_map_calibration():
    a,u,d = (0,0,1),(1,0,0),(0,1,0)
    b,c = (2,11,1),(7,17,1)
    V3,V2 = (2,6,1),(7,14,1)
    P2,P3 = (Q(11,2),11,1),(Q(17,3),17,1)
    core = [a,u,d,b,c,V3,V2,P2,P3]
    prescribed = [{a,V3,P3},{a,V2,P2},{u,b,P2},{u,c,P3},{d,b,V3},{d,c,V2},{a,u},{a,d}]
    for ck in ((-2,-2),(-4,-4),(-2,-4)):
        carriers = [set(s) for s in prescribed]
        marks = list(core)
        audited = {b:[],c:[]}
        directions = {Q(2),Q(3)}
        for pivot,F,G,h,k in [(b,2,3,20,-2),(b,2,3,21,-2),(c,3,2,22,ck[0]),(c,3,2,23,ck[1])]:
            h,k=Q(h),Q(k)
            y=F+k*h/(h-G)
            assert y not in directions and h not in directions and h!=y
            directions.update((h,y))
            lines={normalized_line(i,j) for i,j in combinations(marks,2)}
            for t in range(1,200):
                V=(t,h*t,1)
                if V in marks or any(normalized_line(V,p) in lines for p in marks):
                    continue
                line=normalized_line(pivot,V)
                aa,bb,cc=line
                if aa+bb*y==0:
                    continue
                px=-cc/(aa+bb*y)
                P=(px,y*px,1)
                if P in marks or any(normalized_line(P,p) in lines for p in marks):
                    continue
                if any(normalized_line(V,p)==line for p in marks if p!=pivot):
                    continue
                break
            else:
                raise AssertionError("No clean physical transfer found")
            assert normalized_line(pivot,P)==normalized_line(pivot,V)
            actual_x,actual_y=V[1]/V[0],P[1]/P[0]
            audited[pivot].append((actual_y-F)*(actual_x-G)/actual_x)
            marks.extend([V,P]); carriers.extend([{a,V},{a,P},{pivot,V,P}])
        assert audited[b]==[-2,-2] and audited[c]==list(ck)
        pts=complete_carriers(marks,carriers)
        assert len(pts)==47 and len(carriers)==20
    print("Three rational 47-point cap-four completions of the same two-cycle: commuting, "
          "noncommuting and incompatible with a single formula on the second row.")


def same_maps():
    def mm(a,b):
        return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j] for i,j in product(range(2),repeat=2))
    def proportional(a,b):
        return all(a[i]*b[j]==a[j]*b[i] for i,j in combinations(range(4),2))
    for P,Qv,k,h in product((-3,-2,1,2,3),repeat=4):
        if P==Qv:
            continue
        B,C=(P+k,-P*Qv,1,-Qv),(Qv+h,-P*Qv,1,-P)
        assert proportional(mm(B,C),mm(C,B)) == (k==h or (k==Qv-P and h==P-Qv))
    print("Checked both commutation branches, including the pair of projective involutions.")


if __name__=="__main__":
    branch_certificate()
    real_frames(12,0)
    real_frames(24,2)
    cycles_and_calibrations()
    physical_map_calibration()
    same_maps()
