"""Relocate an actual subset of the lambda=2 table using integer coordinates."""
from collections import defaultdict
from itertools import product, combinations
from math import gcd
import json


def digit_value(vector, base):
    return sum(value * base**i for i, value in enumerate(vector))


def cross(p, q):
    return (p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0])


def projective_line(p, q):
    v = cross(p,q)
    sign = 1 if next(x for x in v if x) > 0 else -1
    d = gcd(*v)
    return tuple(sign*(x//d) for x in v)


def squared_length(vector):
    return sum(x*x for x in vector)


def fixture(d=4, length=3):
    base = 24*length
    m = base**d
    tau0 = 4*1000*m+2
    digits = list(product(range(length),repeat=d))
    by_gram = defaultdict(list)
    for row,col in product(digits,repeat=2):
        dot = sum(r*u for r,u in zip(row,col))
        by_gram[squared_length(row),squared_length(col),dot].append((row,col))
    gram, selected = max(by_gram.items(),key=lambda item:len(item[1]))
    assert len(selected)*(d*(length-1)**2+1)**3 >= length**(2*d)
    points = {}
    records = []
    for row,col in selected:
        r, u = digit_value(row,base), digit_value(col,base)
        assert 0 <= r < m and 0 <= u < m
        first = tuple(6*(i+j) for i,j in zip(row,col))
        second = tuple(12*i+11*j for i,j in zip(row,col))
        assert max(*first,*second) < base
        assert digit_value(first,base) == 6*r+6*u
        assert digit_value(second,base) == 12*r+11*u
        tau = tau0+2*r
        names = (("pivot",tau),("input",u),("first",6*u+3*tau),("second",11*u+6*tau))
        lifted = [(-1,*(-6*i for i in row)),(0,*(5*i for i in col)),
                  (5,*(5*i for i in first)),(10,*(5*i for i in second))]
        for name, vector in zip(names,lifted):
            assert points.setdefault(name,vector)==vector
        records.append(names)
    assert len(set(points.values())) == len(points)
    for role in ("pivot","input","first","second"):
        assert len({squared_length(z[1:]) for (kind,_),z in points.items() if role==kind})==1
    projection_base = 2*(121*length)**2+2
    projected = {name:(digit_value(z,projection_base),
                       digit_value(z,projection_base**(d+1)),1) for name,z in points.items()}
    assert len(set(projected.values())) == len(points)
    marked_lines = defaultdict(set)
    for p,q in combinations(projected.values(),2):
        marked_lines[projective_line(p,q)].update((p,q))
    cap = max(map(len,marked_lines.values()))
    assert cap==4
    carriers = set()
    for names in records:
        pts = {projected[name] for name in names}
        line = projective_line(projected[names[0]],projected[names[1]])
        assert pts==marked_lines[line] and len(pts)==4
        carriers.add(line)
    assert len(carriers)==len(selected)
    return dict(dimension=d,digit_alphabet=length,base=base,original_m=m,
                gram=gram,retained_marks=len(points),named_four_point_lines=len(carriers),
                original_candidate_pairs=len(digits)**2,cap=cap)


if __name__=="__main__":
    print(json.dumps(fixture(),indent=2))
