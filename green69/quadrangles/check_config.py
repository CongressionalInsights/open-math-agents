"""Exact marked quadrangles on opposite sides of the concurrence criterion."""
from itertools import combinations
from sympy import Matrix, Rational

PAIRS = tuple(combinations(range(4), 2))


def through(p, q):
    return tuple(Matrix(p).cross(Matrix(q)))


def point(t):
    return (t, t**3, 1)


def evaluation(p, d):
    x,y,z = p
    return [x**i*y**j*z**(d-i-j) for i in range(d+1) for j in range(d-i+1)]


def check(marks, expected):
    extras = marks[4:]
    for (i,j), p in zip(PAIRS,extras):
        assert Matrix([marks[i],marks[j],p]).det() == 0
    lines = [through(extras[i], extras[5-i]) for i in range(3)]
    concur = Matrix(lines).det() == 0
    assert concur == expected
    assert all(Matrix(P).rank() == 3 for P in combinations(marks,4))
    def rank(points, d):
        return Matrix([evaluation(p,d) for p in points]).rank()
    assert all(rank(P,2)==6 for P in combinations(marks,7))
    assert all(rank(P,3)==9 for P in combinations(marks,9))
    assert rank(marks,3)==(9 if expected else 10)
    if expected:
        q = point(85)
        assert all(Matrix([L]).dot(Matrix(q))==0 for L in lines)
        assert q not in marks
    print("concurrent:",concur,"cubic evaluation rank:",rank(marks,3))


if __name__ == '__main__':
    t = [1,4,16,64]
    base = [point(x) for x in t]
    extras = [point(-t[i]-t[j]) for i,j in PAIRS]
    check(base+extras, True)
    middle = tuple(Rational(a+b,2) for a,b in zip(base[0],base[1]))
    check(base+[middle]+extras[1:], False)
