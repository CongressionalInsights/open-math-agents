"""Two-mark tests in the original coordinates; computations are over the rationals."""
from collections import Counter
from itertools import combinations, product
import sympy as sp
from check_linkage import X,Y,powers,coeff
from controls import cubic_panel,window,marks,cusp,orient


def line(p,q):
    a,b=q[1]-p[1],p[0]-q[0]
    c=-a*p[0]-b*p[1]
    divisor=a if a else b
    return tuple(sp.Rational(x,divisor) for x in (a,b,c))


def basis(grid):
    factors=[a*X+b*Y+c for a,b,c in (line(e[0],e[1]) for e in grid)]
    return sp.Matrix([coeff(sp.prod(half)) for half in (factors[:3],factors[3:])])


def check_grid(grid):
    assert len(marks(grid))==9 and len({line(e[0],e[1]) for e in grid})==6
    assert all(orient(*e)==0 for e in grid)
    assert all(len(set(r)&set(c))==1 for r,c in product(grid[:3],grid[3:]))


def polynomials(grid):
    return [sum(c*X**i*Y**j for c,(i,j) in zip(row,powers))
            for row in basis(grid).tolist()]


def evaluations(grid,points):
    terms=[sp.Poly(p,X,Y).terms() for p in polynomials(grid)]
    def value(p):
        x,y=p
        a,b=[sum(c*x**i*y**j for (i,j),c in poly) for poly in terms]
        return (None if a==b==0 else ('infinity' if b==0 else sp.Rational(a,b)))
    return {p:value(p) for p in points}


def conic_list(grid):
    f,g=polynomials(grid)
    pts=marks(grid)
    lines={line(p,q) for p,q in combinations(pts,2)}
    conics=set()
    for a,b,c in lines:
        if sum(a*x+b*y+c==0 for x,y in pts)!=3:
            continue
        p=(sp.Rational(-c,a),0) if a else (0,sp.Rational(-c,b))
        for t in range(5):
            q=p[0]+t*b,p[1]-t*a
            u,v=[poly.subs({X:q[0],Y:q[1]}) for poly in (f,g)]
            if u or v:
                break
        assert u or v
        factor=sp.Poly(a*X+b*Y+c,X,Y)
        residual=sp.Poly(v*f-u*g,X,Y).exquo(factor)
        # A nonsingular homogeneous plane conic is geometrically irreducible.
        z=sp.Symbol('z')
        h=residual.homogenize(z).as_expr()
        if sp.hessian(h,(X,Y,z)).det()!=0:
            conics.add(residual.monic().as_expr())
    return conics


def signature_classes(g,h,points):
    a,b=evaluations(g,points),evaluations(h,points)
    return Counter((a[p],b[p]) for p in points if a[p] is not None and b[p] is not None)


def separated_panel():
    panel=cubic_panel()
    g,h=window(panel,6,7),window(panel,7,7)
    pts=marks(panel.values())
    assert set(signature_classes(g,h,pts).values())=={52}
    values=[evaluations(anchor,pts) for anchor in (g,h)]
    four=[cusp(t) for t in (29,31,-70,-50)]
    assert all(len({v[p] for p in four})==1 and v[four[0]] is not None for v in values)
    assert [orient(four[0],four[1],p) for p in four[2:]]==[-199980,127980]
    print('Cubic control: 52 nonbase marks in one joint fiber, including both opposing viewers.')


def roots(t):
    den=1+t+t*t
    a,b=(t*t-1)/den,-t*(2+t)/den
    rr=(a,b,-a-b)
    assert len(set(rr))==3 and len({v**3-v for v in rr})==1
    return rr


def net_control(count=12):
    grids=[];levels=[]
    for j in range(count):
        xs=roots(sp.Rational(1,j+4))
        ys=roots(sp.Rational(1,2*j+29))
        levels.append((xs[0]**3-xs[0],ys[0]**3-ys[0]))
        def edge(indices):
            return tuple((xs[i],ys[k]) for i,k in sorted(indices,key=lambda z:sum(z)%3))
        grids.append(tuple([edge([(i,k) for k in range(3)]) for i in range(3)]+
                           [edge([(i,k) for i in range(3)]) for k in range(3)]))
    assert all(orient(*three)!=0 for three in combinations(levels,3))
    pts=set().union(*(marks(g) for g in grids))
    assert len(pts)==9*count
    sig=signature_classes(grids[0],grids[1],pts)
    assert len(sig)==count-2 and set(sig.values())=={9}
    assert not (conic_list(grids[0])&conic_list(grids[1]))
    # Their unique common cubic pulls back the line through the first two level pairs.
    # Every other grid is off it, and all three points on every line pass both tests.
    print(f'Coplanar controls: {len(pts)} marks, {count-2} nonbase fibers of size nine, '
          f'{6*(count-2)} false-positive original triples.')


def pascal_grid(ts):
    chords=lambda a,b:(a+b,-a*b)
    rows=[chords(ts[i],ts[(i+1)%6]) for i in (0,2,4)]
    cols=[chords(ts[i],ts[(i+1)%6]) for i in (1,3,5)]
    def vertex(i,j):
        m,b=rows[i];n,c=cols[j];x=sp.Rational(c-b,m-n)
        return x,m*x+b
    def edge(indices):
        return tuple(vertex(i,j) for i,j in sorted(indices,key=lambda z:sum(z)%3))
    g=tuple([edge([(i,j) for j in range(3)]) for i in range(3)]+
            [edge([(i,j) for i in range(3)]) for j in range(3)])
    check_grid(g)
    return g


def skew_conic():
    ts=(1,2,4,8,16,32)
    g,h=pascal_grid(ts),pascal_grid([t+100 for t in ts])
    assert basis(g).col_join(basis(h)).rank()==4
    assert conic_list(g)&conic_list(h)=={X**2-Y}
    p=(0,0)
    edges=[(p,(t,t*t),(t+1,t*(t+1))) for t in range(200,220)]
    # The private marks here form the distinct parabola y=x(x-1).
    assert all(orient(*e)==0 for e in edges)
    pts=marks(edges)
    av,bv=[evaluations(z,pts) for z in (g,h)]
    assert all(av[a]==av[b]!=None and bv[a]==bv[b]!=None for a,b,c in edges)
    assert all(not(av[a]==av[c] and bv[a]==bv[c]) for a,b,c in edges)
    allpts=pts|marks(g)|marks(h)
    counts=Counter(line(a,b) for a,b in combinations(allpts,2))
    assert max(counts.values()) == 3
    print('Skew Pascal anchors: unique shared conic y=x², 20 two-mark hits, '
          'zero three-mark hits; largest pair multiplicity on any line',max(counts.values()))


if __name__=='__main__':
    separated_panel()
    net_control()
    skew_conic()
