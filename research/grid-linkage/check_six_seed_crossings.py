"""One rational specialization certifying the possible six-seed incidence identities."""
from itertools import combinations
from math import gcd


def cross(p, q):
    a, b, c = p
    x, y, z = q
    v = (b*z-c*y, c*x-a*z, a*y-b*x)
    d = gcd(*v)
    assert d
    if next(w for w in v if w) < 0:
        d = -d
    return tuple(w//d for w in v)


def check():
    seed = [(1,2,1), (3,17,1), (11,5,1), (19,37,1), (59,13,1), (41,83,1)]
    secants = {pair: cross(seed[pair[0]], seed[pair[1]]) for pair in combinations(range(6), 2)}
    assert len(set(secants.values())) == 15
    generators = {}
    for e, f in combinations(secants, 2):
        if set(e).isdisjoint(f):
            p = cross(secants[e], secants[f])
            assert p not in generators and p[2] != 0
            generators[p] = {secants[e], secants[f]}
    assert len(generators) == 45
    for p, lines in generators.items():
        assert lines == {l for l in secants.values() if sum(a*b for a,b in zip(l,p)) == 0}
    checked = forced = 0
    for p, q, r in combinations(generators, 3):
        l = cross(p, q)
        collinear = sum(a*b for a,b in zip(l,r)) == 0
        assert collinear == bool(generators[p] & generators[q] & generators[r])
        checked += 1
        forced += int(collinear)
    print(f'15 secants, 45 finite proper crossings, {checked} triples. '
          f'All {forced} collinear triples share a defining secant.')


if __name__ == '__main__':
    check()
