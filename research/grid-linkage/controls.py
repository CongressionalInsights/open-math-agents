"""Exact coordinates. Tuples on each carrier are ordered A, C, B."""
from collections import Counter
from itertools import product
from math import gcd


def cusp(t):
    return t, t**3


def cubic_panel(m=16):
    return {(i,j): (cusp(m+i), cusp(2*m+j), cusp(-3*m-i-j))
            for i,j in product(range(m), repeat=2)}


def conflict_panel():
    pins = [(0,0), (1,2), (3,-1)]
    start = (4,7)
    edges = []
    for i, pin in enumerate(pins):
        previous = pins[i-1]
        mid = tuple(2*b-a for a,b in zip(start,pin))
        end = tuple(3*b-2*a for a,b in zip(mid,previous))
        edges.extend(((start,mid,pin),(end,mid,previous)))
        start = end
    weights = (1,-1,1,-1,1,-1)
    boundary = Counter()
    for edge,w in zip(edges,weights):
        for role,point,sign in zip("ACB",edge,(1,1,-1)):
            boundary[role,point] += w*sign
    assert {p:v for p,v in boundary.items() if v} == {('A',(4,7)):1, ('A',(51,38)):-1}
    return edges


def line(p,q):
    a,b = q[1]-p[1], p[0]-q[0]
    c = -a*p[0]-b*p[1]
    d = gcd(gcd(a,b),c) * (1 if (a,b)>(0,0) else -1)
    return a//d,b//d,c//d


def orient(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def window(panel,i,j):
    # Two permutations give the three disjoint rows and the three disjoint columns.
    return tuple(panel[i+a,j+b] for a,b in ((0,1),(1,2),(2,0),(0,2),(1,0),(2,1)))


def marks(edges):
    return frozenset(p for e in edges for p in e)
