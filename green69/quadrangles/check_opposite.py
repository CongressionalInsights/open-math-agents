"""A dense rational control with two fixed opposite side marks."""
from collections import Counter
from itertools import combinations, product
from math import gcd


def point(t):
    return t, t**3, 1


def cross(p, q):
    a,b,c = p
    x,y,z = q
    v = b*z-c*y, c*x-a*z, a*y-b*x
    k = gcd(*v)
    assert k
    if next(s for s in v if s) < 0:
        k = -k
    return tuple(s//k for s in v)


def on(line, p):
    return sum(a*b for a,b in zip(line, p)) == 0


def main(m=8):
    ix = list(range(1, m+1))
    vertices = [[10*m+i for i in ix], [30*m-i for i in ix],
                [100*m+i for i in ix], [300*m-i for i in ix]]
    parts = [set(v) for v in vertices]
    parts += [{-a-b for a,b in product(vertices[i],vertices[j])}
              for i,j in combinations(range(4),2)]
    marks = set.union(*parts)
    assert sum(map(len,parts)) == len(marks) == 16*m-6
    lines = Counter(cross(point(a),point(b)) for a,b in combinations(sorted(marks),2))
    assert max(lines.values()) == 3  # pair count on a three-mark line
    cells = []
    for a,b,c,d in product(*vertices):
        third = [-s-t for s,t in combinations((a,b,c,d),2)]
        assert len({a,b,c,d,*third}) == 10
        for (s,t),u in zip(combinations((a,b,c,d),2),third):
            assert on(cross(point(s),point(t)),point(u))
        if a+b == 40*m and c+d == 400*m:
            cells.append((a,c,(-a-c,-a-d,-b-c,-b-d)))
    assert len(cells) == m*m
    v,w,o = map(point,(-40*m,-400*m,440*m))
    assert on(cross(v,w),o)
    for _,_,(ac,ad,bc,bd) in cells:
        assert cross(cross(point(ac),point(bd)),cross(point(ad),point(bc))) == o
    counts = [Counter(row[i] for _,_,row in cells) for i in range(4)]
    assert all(max(c.values()) == m for c in counts)
    assert all(len({a for a,_,row in cells if row[i]==k}) ==
               len({c for _,c,row in cells if row[i]==k}) == n
               for i,table in enumerate(counts) for k,n in table.items())
    print(f"{len(marks)} rational marks; cap 3; {m**4} designated clean frames.")
    print(f"{len(cells)} cells with the same two opposite marks; all share the third "
          f"intersection on their cubic. All four cross slots are matching colorings.")


if __name__ == "__main__":
    main()
