"""Count agreements on the shared original marks. Check constructive carry bounds."""
from itertools import product
from fractions import Fraction
from math import floor


def panels(m):
    n = 8*m-5
    # The same index key in these arrays is the same actual marked point.
    A = [[(0,i) for i in range(m)], [(1,i) for i in range(m)]]
    A[1][0],A[1][1],A[1][3] = A[0][0],A[0][1],A[0][2]
    def count(cyclic):
        # Encode the three integral coordinates with a radix that prevents
        # carries and preserves all sums and distinctions used in this check.
        radix = 10*m
        la = {k:i for i,k in enumerate(A[0])}
        for i,k in enumerate(A[1]):
            if k not in la:
                la[k] = (-i)%n if cyclic else 2+(i-3)*radix
        bs = [[2*m+j if cyclic else j+radix**2 for j in range(m)],
              [6*m-j if cyclic else j*radix+2*radix**2 for j in range(m)]]
        cs = [[2*m+s if cyclic else s+radix**2 for s in range(2*m-1)],
              [6*m-s if cyclic else 2+(s-3)*radix+2*radix**2 for s in range(2*m-1)]]
        if not cyclic:
            cs[1][:2] = [2*radix**2,1+2*radix**2]
        assert len(set(la.values())) == 2*m-3
        for values in (bs,cs):
            assert len(set(values[0]+values[1])) == len(values[0]+values[1])
        def match(panel,i,j):
            residual = la[A[panel][i]]+bs[panel][j]-cs[panel][i+j]
            return residual % n == 0 if cyclic else residual == 0
        return sum(match(p,i,j) for p,i,j in product(range(2),range(m),range(m)))
    cyclic, integer = count(True),count(False)
    assert cyclic == 2*m*m-2*m and integer == cyclic+2
    print(f'{m} by {m}: {cyclic} cyclic matches and {integer} integer matches on {2*m*m} cells.')


def hash_check():
    for n in (3,5,13):
        for numerator, a, b in product(range(19),range(-8,9),range(-8,9)):
            theta = Fraction(numerator,19)
            def bucket(x):
                return floor(n*((theta*x)%1))
            assert (bucket(a)+bucket(b)-bucket(a+b))%n in (0,n-1)


if __name__=='__main__':
    for size in (4,12,64):
        panels(size)
    hash_check()
