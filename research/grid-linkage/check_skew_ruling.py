"""Exact Pappus pencil control. Points and lines have integral homogeneous coordinates."""
from itertools import combinations, product
from math import gcd
from functools import reduce
from collections import Counter
import sympy as sp

x, y, z = xyz = sp.symbols('x y z')
powers = [(i,j,3-i-j) for i in range(4) for j in range(4-i)]


def norm(v):
    a = tuple(map(int,v))
    g = reduce(gcd,a)
    assert g
    sign = 1 if next(k for k in a if k) > 0 else -1
    return tuple(sign*k//g for k in a)


def cross(a,b):
    return norm((a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]))


def form(lines):
    return sp.Poly(sp.prod(sum(i*j for i,j in zip(l,xyz)) for l in lines),*xyz)


def coeff(f):
    return sp.Matrix([f.coeff_monomial(m) for m in powers])


def nodes(grid):
    u,v = grid
    assert len(set(u+v)) == 6
    pts = {cross(a,b) for a,b in product(u,v)}
    assert len(pts)==9
    return pts


def rank(pts):
    return sp.Matrix([[a**i*b**j*c**k for i,j,k in powers] for a,b,c in pts]).rank()


def cap(pts):
    pairs = Counter(cross(p,q) for p,q in combinations(pts,2))
    return max(j for j in range(2,len(pts)+1) if j*(j-1)//2 in pairs.values())


def pappus():
    lo = [(i,0,1) for i in (0,3,11)]
    hi = [(i,1,1) for i in (2,7,18)]
    forward = [cross(lo[i],hi[(i+1)%3]) for i in range(3)]
    back = [cross(lo[(i+1)%3],hi[i]) for i in range(3)]
    mid = [cross(a,b) for a,b in zip(forward,back)]
    top = [cross(lo[0],lo[1]),cross(hi[0],hi[1]),cross(mid[0],mid[1])]
    assert sum(a*b for a,b in zip(top[2],mid[2]))==0
    return forward,back,top


def normalized_forms(net):
    a,b,e = map(form,net)
    m = coeff(a).row_join(coeff(b))
    u,v = m.gauss_jordan_solve(coeff(e))[0]
    assert u*v != 0 and u*a+v*b == e
    return u*a,v*b


def main():
    first = pappus()
    h = sp.Matrix([[2,-3,7],[5,1,-4],[1,4,3]])
    second = [[norm(h*sp.Matrix(l)) for l in triangle] for triangle in first]
    a,c = normalized_forms(first)
    b,d = normalized_forms(second)
    assert sp.Matrix.hstack(*map(coeff,[a,b,c,d])).rank()==4
    anchors = [nodes(g) for g in zip(first,second)]
    original = set.union(*anchors)
    carriers = [l for triangle in (*first,*second) for l in triangle]
    assert len(original)==27 and len(set(carriers))==18
    assert all(sum(sum(i*j for i,j in zip(p,l))==0 for p in original)==3 for l in carriers)
    opposite = [nodes(first[:2]),nodes(second[:2])]
    assert rank(set.union(*opposite)) == 10
    marked = original.union(*opposite)
    assert len(marked)==45
    sextic = a*d-b*c
    assert not sextic.is_zero and sextic.total_degree()==6
    # A Q-irreducible form with a smooth rational zero is absolutely irreducible.
    f = sextic.clear_denoms(convert=True)[1].primitive()[1]
    assert [(q.total_degree(),e) for q,e in f.factor_list()[1]] == [(6,1)]
    smooth_point = (7,1,164)
    assert smooth_point in original
    assert any(f.diff(v).as_expr().subs(dict(zip(xyz,smooth_point))) != 0 for v in xyz)
    assert all(sextic.as_expr().subs(dict(zip(xyz,p)))==0 for p in marked)
    assert all(rank(anchors[i]|anchors[j])==10 for i,j in combinations(range(3),2))
    assert all(sum(i*j for i,j in zip((1,13,127),p))!=0 for p in marked)
    print('Three proper skew anchors: 27 original marks, 18 distinct designated triples, cap',cap(original))
    print('Opposite grids: 18 further nodes, cubic evaluation rank 10. Their lines reuse anchor carriers.')
    print('Absolutely irreducible sextic verified at all 45 points; combined cap',cap(marked))


if __name__=='__main__':
    main()
