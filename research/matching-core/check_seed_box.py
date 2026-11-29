"""Exhaust all secants and all two-mark chord closures in the 81-mark integer box."""
from collections import Counter
from itertools import combinations, product


def main():
    r, m = 3, 1
    b = 6*m + 5
    marks = {tag*b**r + sum(v*b**i for i,v in enumerate(x)): (tag,x)
             for tag in (1,3,-4) for x in product(range(-m,m+1),repeat=r)}
    assert len(marks) == 3*(2*m+1)**r
    lines = set()
    for t, u in combinations(marks,2):
        v = -t-u
        if v in marks and v not in (t,u):
            e = tuple(sorted((t,u,v)))
            assert len({marks[i][0] for i in e}) == 3
            assert all(sum(marks[i][1][j] for i in e) == 0 for j in range(r))
            assert (u-t)*(v**3-t**3) == (v-t)*(u**3-t**3)
            lines.add(e)
    assert len(lines) == (3*m*m+3*m+1)**r
    deg = Counter(i for e in lines for i in e)
    assert min(deg.values()) == (m+1)**r
    for x,y in combinations(marks,2):
        reached = {x,y}
        while True:
            new = {-t-u for t,u in combinations(reached,2)} & marks.keys() - reached
            if not new:
                break
            reached.update(new)
        assert max(Counter(marks[i][0] for i in reached).values()) <= (2*m+1)**2
    print(f'{len(marks)} integer marks, {len(lines)} exact-three lines, minimum degree '
          f'{min(deg.values())}, all two-seed closures checked.')


if __name__ == '__main__':
    main()
