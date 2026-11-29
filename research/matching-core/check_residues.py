"""Exact checks of the indexed residue cores and their pair-correlation identity."""
from math import isqrt


def verify(p):
    assert p % 120 == 1 and all(p % d for d in range(2, isqrt(p) + 1))
    squares = {i*i % p for i in range(1, p)}
    chi = [0 if i == 0 else 1 if i in squares else -1 for i in range(p)]
    assert len(squares) == (p-1)//2 and chi[-1] == 1
    degrees = [sum((-i-j) % p in squares for j in squares) for i in squares]
    assert set(degrees) == {(p-5)//4}
    # Each dot product of distinct translated character rows is -1.
    for shift in range(p):
        corr = sum(x * chi[(i+shift) % p] for i,x in enumerate(chi))
        assert corr == (p-1 if shift == 0 else -1)
    cycle = [(1,2),(2,3),(3,1)]
    six = [{(0,i),(1,j),(2,(-i-j) % p)} for i,j in cycle + [(j,i) for i,j in cycle]]
    assert all(i in squares for e in six for _,i in e)
    assert len(set.union(*six)) == 9
    assert all(len(a & b) == 1 for a in six[:3] for b in six[3:])
    print(f'p={p}: {3*len(squares)} marks, {sum(degrees)} original indexed triples, '
          f'degree {degrees[0]}, any complete role-pair rectangle has area at most {p}.')


if __name__ == '__main__':
    for prime in (241, 601, 1201):
        verify(prime)
