"""Exact incidence, cubic coefficient, and original-line checks for all controls."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import sys
import sympy as sp
from controls import conflict_panel,cubic_panel,cusp,window,marks,orient,line

X,Y=sp.symbols('x y')
powers=((3,0),(2,1),(1,2),(0,3),(2,0),(1,1),(0,2),(1,0),(0,1),(0,0))
def coeff(f):
    p=sp.Poly(f,X,Y)
    return [p.coeff_monomial(X**i*Y**j) for i,j in powers]

def form(e):
    a,b,c=line(e[0],e[1])
    return a*X+b*Y+c

def basis(grid):
    parts=[sp.prod(form(e) for e in half) for half in (grid[:3],grid[3:])]
    return sp.Matrix([coeff(p) for p in parts])

def check_grid(g):
    rows,cols=[list(map(set,h)) for h in (g[:3],g[3:])]
    assert all(orient(*e)==0 for e in g)
    assert len({line(e[0],e[1]) for e in g})==6
    assert all(len(a&b)==1 for a,b in product(rows,cols))
    assert len(marks(g))==9
    assert all(len(marks(half))==9 for half in (g[:3],g[3:]))

def car_set(g):
    return {line(e[0],e[1]) for e in g}

def connected(nodes,adj):
    found={next(iter(nodes))}
    stack=list(found)
    while stack:
        for v in adj[stack.pop()]:
            if v not in found:
                found.add(v)
                stack.append(v)
    return found==set(nodes)

def panel_checks(m=16):
    panel=cubic_panel(m)
    gs={(i,j):window(panel,i,j) for i,j in product(range(m-2),repeat=2)}
    sets={k:marks(g) for k,g in gs.items()}
    matrices={}
    f=sp.Matrix([coeff(Y-X**3)])
    for k,g in gs.items():
        check_grid(g)
        U=basis(g)
        assert U.rank()==2 and U.col_join(f).rank()==2
        matrices[k]=U
    assert len(set(sets.values()))==len(gs)
    U,V=matrices[0,0],matrices[1,0]
    z,=U.col_join(-V).T.nullspace()
    recovered=z[0]*U[0,:]+z[1]*U[1,:]
    F=sp.Poly(sum(c*X**i*Y**j for c,(i,j) in zip(recovered,powers)),X,Y).monic()
    assert F.as_expr()==X**3-Y
    assert all(F.eval(dict(zip((X,Y),p)))==0 for p in marks(panel.values()))
    # Each window receives its (0,1) cell as a different original carrier.
    assert len({line(g[0][0],g[0][1]) for g in gs.values()})==len(gs)
    triangles=[]
    for i,j in product(range(m-3),repeat=2):
        a,b,c,d=(i,j),(i+1,j),(i,j+1),(i+1,j+1)
        triangles.extend(((a,b,c),(b,c,d)))
    edge_to_tri=defaultdict(list)
    for z,tr in enumerate(triangles):
        A,B,C=[sets[t] for t in tr]
        assert len(A&B&C)==6
        for a,b in combinations(tr,2):
            assert len(sets[a]&sets[b])==7
            edge_to_tri[tuple(sorted((a,b)))].append(z)
    adj=defaultdict(set)
    for ix in edge_to_tri.values():
        for a,b in combinations(ix,2):
            adj[a].add(b)
            adj[b].add(a)
    assert connected(range(len(triangles)),adj)
    assert len(set.union(*(car_set(g) for g in gs.values())))==m*m-2
    pts=set.union(*(set(s) for s in sets.values()))
    assert len(pts)==4*m-3
    print('Single cubic:',len(gs),'grid pencils,',len(edge_to_tri),'tested overlap edges,',
          len(triangles),'certifying triangles,',m*m-2,'distinct lines,',len(pts),'marks.')
    return gs,sets,matrices

def conflict_check():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'two-hit'))
    from incidence_labels import role_labels
    base=conflict_panel()
    copies=[ [tuple((x+1009*u,y+10007*v) for x,y in e) for e in base]
             for u,v in product((0,-1,3),repeat=2)]
    assert len(set().union(*(marks(c) for c in copies)))==90
    assert len(set.union(*(car_set(c) for c in copies)))==54
    assert all(orient(*e)==0 for c in copies for e in c)
    # Any connected grid stays in a copy. All six lines in that copy have ten marks.
    assert all(len(marks(c))==10 for c in copies)
    assert sp.Matrix([[x**i*y**j for i,j in powers] for x,y in marks(base)]).rank()==10
    labs=role_labels([e for c in copies for e in c[1:]])
    assert all(len(set(role.values()))==len(role) for role in labs)
    assert all(all(len(set(v.values()))==len(v) for v in role_labels(base[:i]+base[i+1:]))
               for i in range(6))
    print('Conflict fixture: 54 original carriers, nine disjoint transfers, exact repair 9, zero designated grids.')

def net_check():
    levels={-120:(-8,3,5),0:(-7,0,7),120:(-5,-3,8)}
    params=((-120,-120),(0,120),(120,0))
    mats=[]
    gridsets=[]
    for u,v in params:
        xs,ys=levels[u],levels[v]
        assert all(t**3-49*t==u for t in xs) and all(t**3-49*t==v for t in ys)
        def edge(pairs):
            return tuple((xs[i],ys[j]) for i,j in sorted(pairs,key=lambda ij:sum(ij)%3))
        g=tuple([edge([(i,j) for j in range(3)]) for i in range(3)]+
                [edge([(i,j) for i in range(3)]) for j in range(3)])
        check_grid(g)
        mats.append(basis(g))
        gridsets.append(marks(g))
    assert len(set.union(*(set(s) for s in gridsets)))==27
    joints=[]
    for U,V in combinations(mats,2):
        assert U.col_join(V).rank()==3
        z,=U.col_join(-V).T.nullspace()
        joint=(z[0]*U[0,:]+z[1]*U[1,:])
        joints.append(joint)
    assert sp.Matrix.vstack(*joints).rank()==3
    # Each affine pairwise common cubic is smooth even over C, hence geometrically irreducible.
    # Its form is alpha*P(x)+beta*P(y)+gamma. At infinity nonzero alpha,beta ensure smoothness.
    for vec in joints:
        poly=sum(c*X**i*Y**j for c,(i,j) in zip(vec,powers))
        assert vec[0]!=0 and vec[3]!=0
        gb=sp.groebner([poly,sp.diff(poly,X),sp.diff(poly,Y)],X,Y,domain=sp.QQ)
        assert list(gb)==[1]
    pts=set().union(*gridsets)
    assert sp.Matrix([[x**i*y**j for i,j in powers] for x,y in pts]).rank()==10
    paircounts=Counter(line(p,q) for p,q in combinations(pts,2))
    cap=max(i for i in range(2,28) if i*(i-1)//2==max(paircounts.values()))
    print('Noncubic net: 27 marks, 18 distinct designated carriers, cap',cap,
          ', three different smooth common cubics for its three pairs; no joint cubic.')

def translated_check(gs):
    g=gs[0,0]
    shift=lambda p:(p[0]+1009,p[1]+10007)
    h=tuple(tuple(shift(p) for p in e) for e in g)
    check_grid(h)
    assert basis(g).col_join(basis(h)).rank()==4
    print('Two translated proper grids: four independent pencil generators, no common cubic.')

def additive_grid_core_check():
    # Columns map the four independent corner values to the nine cells of a zero-sum grid.
    I=sp.eye(4)
    a,b,c,d=[I.col(i) for i in range(4)]
    nodes=(a,b,-a-b,c,d,-c-d,-a-c,-b-d,a+b+c+d)
    counts=[]
    for k in (4,5,6,7):
        count=0
        for chosen in combinations(range(9),k):
            missing=set(range(9))-set(chosen)
            while missing:
                lines=([u for u in missing if u//3==j] for j in range(3))
                cols=([u for u in missing if u%3==j] for j in range(3))
                one=next((v[0] for v in (*lines,*cols) if len(v)==1),None)
                if one is None:
                    break
                missing.remove(one)
            full=sp.Matrix.hstack(*(nodes[j] for j in chosen)).rank()==4
            assert full==(not missing)
            count+=full
        counts.append(count)
    assert counts==[81,117,84,36]
    print('Generating subsets of sizes 4,5,6,7:',counts)


def check_jump_between_components():
    m,r=4,12
    unit=sp.eye(r)
    a,b,c,d=[unit.col(i) for i in range(4)]
    vectors=(a,b,-a-b,c,d,-c-d,-a-c,-b-d,a+b+c+d)
    role=lambda i,j:(i+j)%3
    radix=6*m+5
    def grid(shifts):
        def point(i,j):
            k=role(i,j)
            v=vectors[3*i+j]+shifts[k]
            assert all(abs(z)<=m for z in v)
            t=sum(int(z)*radix**h for h,z in enumerate(v))+(1,3,-4)[k]*radix**r
            return cusp(t)
        def edge(ix):
            return tuple(point(*ij) for ij in sorted(ix,key=lambda ij:role(*ij)))
        return tuple([edge([(i,j) for j in range(3)]) for i in range(3)]+
                     [edge([(i,j) for i in range(3)]) for j in range(3)])
    zero=sp.zeros(r,1)
    remote=(unit.col(4),unit.col(5),-unit.col(4)-unit.col(5))
    g=grid((zero,zero,zero))
    h=grid(remote)
    check_grid(g)
    check_grid(h)
    assert not (marks(g)&marks(h))
    assert all(v[4]==v[5]==0 for v in vectors)
    assert all(shift[4]!=0 or shift[5]!=0 for shift in remote)
    assert basis(g).col_join(basis(h)).rank()==3
    print("12-dimensional box: disjoint proper grids in different local components linked at the cubic.")


if __name__=='__main__':
    gs,sets,matrices=panel_checks()
    conflict_check()
    net_check()
    translated_check(gs)
    additive_grid_core_check()
    check_jump_between_components()
    print('Viewer signs:',[orient(cusp(29),cusp(31),cusp(t)) for t in (-70,-50)])
