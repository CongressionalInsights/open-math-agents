"""Exact interpolation tests. Run with Python 3 and SymPy."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from sympy import Matrix, zeros


def eval_matrix(points, d):
    powers = [(k-j,j) for k in range(d+1) for j in range(k+1)]
    return Matrix([[x**i*y**j for i,j in powers] for x,y in points])


def marked_carriers(points):
    joins = {}
    for i,j in combinations(range(len(points)), 2):
        x,y = points[i]
        u,v = points[j]
        if x == u:
            key = ('vertical', x)
        else:
            slope = F(v-y,u-x)
            key = (slope,y-slope*x)
        joins.setdefault(key,set()).update((i,j))
    assert max(map(len,joins.values()))==4
    return [(line, sorted(ids)) for line,ids in joins.items() if len(ids)==4]


def relation_matrix(points, carriers):
    M = zeros(len(carriers),len(points))
    D = zeros(len(carriers),4)
    for row, (line, ids) in enumerate(carriers):
        if line[0]=='vertical':
            coord, direction = 1, (0,1)
        else:
            coord, direction = 0, (1,line[0])
        t = [points[i][coord] for i in ids]
        for j,i in enumerate(ids):
            M[row,i] = F(1,prod(t[j]-t[k] for k in range(4) if j!=k))
        a,b = direction
        for j in range(4):
            D[row,j] = a**(3-j)*b**j
    E = eval_matrix(points,3)
    assert (M*E[:,:6]).is_zero_matrix and M*E[:,6:] == D
    return M,D


def star():
    pairs = list(combinations(range(1,6),2))
    U = [(-i-j,-i*j) for i,j in pairs]
    S = U + [(0,-1)]
    carriers = marked_carriers(S)
    assert len(carriers)==5 and all(sum(i in ids for _,ids in carriers)==2 for i in range(10))
    M,D = relation_matrix(S,carriers)
    assert M.rank()==D.rank()==4 and M[:,10:].rank()==0
    E2,E3 = (eval_matrix(U,d) for d in (2,3))
    assert E2.rank()==6 and E3.rank()==10
    products = Matrix([[row[i]*row[j] for i in range(6) for j in range(i,6)]
                       for row in E2.tolist()])
    assert products.rank()==10
    for column,pair in enumerate(pairs):
        indicator = [prod(y-k*x-k*k for k in range(1,6) if k not in pair) for x,y in U]
        assert [i for i,e in enumerate(indicator) if e] == [column]
    # Designate just the first nine nodes as a second check of exterior elimination.
    A = M[:,9:]
    assert A.rank()==1 and A.row_join(D).rank()-A.rank()==3
    assert eval_matrix(U[:9],3).rank()==9
    print('Five lines: ten designated nodes, q=6, cubic residual rank=4, cubic rank=10; '
          'nine designated nodes, residual rank=3, cubic rank=9.')


def grid():
    U = [(x,y) for y in range(3) for x in range(4)]
    S = U + [(7,23)]
    carriers = marked_carriers(S)
    assert len(carriers)==3 and all(line[0]==0 for line,_ in carriers)
    M,D = relation_matrix(S,carriers)
    E3,E4,E5 = (eval_matrix(S,d) for d in (3,4,5))
    assert D.rank()==1 and M.rank()==3
    weights = Matrix([[1,-2,1]])
    # Horizontal carriers were encountered in increasing y order.
    assert [line[1] for line,_ in carriers] == [0,1,2]
    w = weights*M
    assert all(w[0,i]!=0 for i in range(12)) and w[0,12]==0
    assert (w*E4).is_zero_matrix and not (w*E5).is_zero_matrix
    assert (M*E3).rank()==1 and (M*E4).rank()==2
    print('Three-by-four grid: two independent supported cubic relations, '
          'one quartic relation, and the latter detects degree five.')


if __name__ == '__main__':
    star()
    grid()
