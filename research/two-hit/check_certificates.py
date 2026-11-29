"""Check integer witnesses, actual real lines, and projected-cut arithmetic."""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
from random import Random

from check_dense_windows import cross, primitive

from check_rank import carrier
from incidence_labels import collision_certificate, role_labels


def boundary(triples, witness):
    result = Counter()
    for edge, weight in witness.items():
        for role, (mark, sign) in enumerate(zip(triples[edge], (1, 1, -1))):
            result[role, mark] += sign * weight
    return {key: value for key, value in result.items() if value}


def faithful(triples):
    return all(len(labels) == len(set(labels.values())) for labels in role_labels(triples))


def path_fixture(size, panel=False, fourth=False):
    def cusp(t):
        return (t, t**3)
    anchor = cusp(10*size)
    base = [(cusp(10*size+i), cusp(30*size+j), cusp(-40*size-i-j))
            for i,j in product(range(size),repeat=2)] if panel else []
    points = {p for e in base for p in e} | {anchor}
    lines = Counter(carrier(p,q) for p,q in combinations(points, 2))

    def append(p):
        for q in points:
            lines[carrier(p,q)] += 1
        points.add(p)

    def available(p, allowed=None):
        return p not in points and all((u,v,w) == allowed or u*p[0]+v*p[1]+w != 0
                                       for u,v,w in lines)

    def on_line(u,v):
        line = carrier(u,v)
        k = 2
        while True:
            z = (u[0]+k*(v[0]-u[0]),u[1]+k*(v[1]-u[1]))
            if available(z,line):
                append(z)
                return z
            k += 1

    pins = []
    t = 0
    while len(pins) != size:
        p = (t, t*t+1)
        if available(p):
            pins.append(p)
            append(p)
        t += 1
    path, start = [], anchor
    for i,p in enumerate(pins):
        q = pins[i-1]
        middle = on_line(start,p)
        end = on_line(middle,q)
        path.extend([(start,middle,p),(end,middle,q)])
        start = end
    if fourth:
        for a,b,_ in path:
            on_line(a,b)
    triples = base+path
    actual = {line for line,count in lines.items() if count >= 3}
    assert actual == {carrier(a,b) for a,b,_ in triples}
    assert len(actual) == len(triples)
    assert max(lines.values()) == comb(4 if fourth else 3, 2)
    assert all(lines[carrier(a,b)] == (6 if fourth else 3) for a,b,_ in path)
    cert = collision_certificate(triples,0,anchor,start)
    assert cert is not None
    assert boundary(triples,cert) == {(0,anchor):1,(0,start):-1}
    assert all(cert[len(base)+i] == (-1)**i for i in range(2*size))
    assert not faithful(triples)
    for i in range(len(path)):
        assert faithful(base + path[:i]+path[i+1:])
    print(f'{len(points)} integer marks, {len(triples)} distinct carriers, cap '
          f'{4 if fourth else 3}, mandatory witness support {len(path)}. '
          'Every single path-edge deletion restores separation.')


def large_coefficients(t):
    rng = Random(77481)
    pins = [(i, i*i, 1) for i in range(t+4)]
    o, r, s, *chain = pins
    # Even colors minus odd colors give p0-o and p[i+1]+o-2*p[i].
    words = [[chain[0],s,r,o,s,r]] + [
        [chain[i+1],chain[i],o,chain[i]] for i in range(t)]
    triples = []
    points = set(pins)
    targets = set()
    for word in words:
        for _ in range(50):
            lines = []
            for x,y,_ in word:
                slope = rng.randrange(100,10**7)
                lines.append(primitive((slope,-1,y-slope*x)))
            if len(set(lines)) != len(lines):
                continue
            corners = [primitive(cross(lines[i-1],line)) for i,line in enumerate(lines)]
            if (any(p[2]==0 for p in corners) or len(set(corners)) != len(corners)
                    or set(corners) & points):
                continue
            all_points = points | set(corners)
            counts = Counter(primitive(cross(a,b)) for a,b in combinations(all_points,2))
            rich = {line for line,count in counts.items() if count >= 3}
            if max(counts.values()) == 3 and rich == targets | set(lines):
                break
        else:
            raise AssertionError('Could not realize a clean polygon')
        for i,c in enumerate(word):
            a,b = corners[i], corners[(i+1)%len(word)]
            triples.append((a,b,c) if i%2==0 else (b,a,c))
        points,targets = all_points,rich
    witness = collision_certificate(triples,2,chain[-1],o)
    assert witness is not None and len(witness)==4*t+6
    assert boundary(triples,witness) == {(2,chain[-1]):1,(2,o):-1}
    expected = [2**t]*6 + [2**(t-i-1) for i in range(t) for _ in range(4)]
    assert [abs(witness[i]) for i in range(len(triples))] == expected
    assert len(points)==5*t+10 and len(targets)==len(triples)
    print(f'{len(points)} rational marks, {len(triples)} exact-three lines, '
          f'unique target witness has maximum coefficient {2**t}.')


def cut_test():
    # Exhaust all boxes and faults of a finite cyclic Latin fragment. Compare
    # E^5/(abc)^3 by integer cross multiplication, including tied maximizers.
    n = 4
    triples = [(a,b,(a+b)%n) for a,b in product(range(n),repeat=2) if (a,b) not in {(0,0),(1,3),(3,2)}]
    subsets = [frozenset(i for i in range(n) if bits >> i & 1) for bits in range(1, 2**n)]
    best_num, best_den = 0, 1
    boxes = []
    for sides in product(subsets,repeat=3):
        edges = [e for e in triples if all(x in side for x,side in zip(e,sides))]
        num, den = len(edges)**5, (len(sides[0])*len(sides[1])*len(sides[2]))**3
        order = num*best_den - best_num*den
        if order > 0:
            boxes, best_num, best_den = [], num, den
        if order >= 0:
            boxes.append((sides, edges))
    tested = 0
    for sides, edges in boxes:
        for i,j in combinations(range(3),2):
            vertices = [(k,x) for k in (i,j) for x in sides[k]]
            for bits in range(1,2**len(vertices)-1):
                cut = {v for ix,v in enumerate(vertices) if bits >> ix & 1}
                a,b = len(sides[i]),len(sides[j])
                weight_num = b*sum(k==i for k,_ in cut)+a*sum(k==j for k,_ in cut)
                if weight_num > a*b:
                    continue
                crossing = [e for e in edges if ((i,e[i]) in cut) != ((j,e[j]) in cut)]
                assert 20*a*b*len(crossing) >= len(edges)*weight_num
                for k in range(3):
                    for x in sides[k]:
                        if (k,x) not in cut:
                            assert sum(e[k]==x for e in crossing) <= len(cut)
                tested += 1
    print(f'{tested} projected cuts passed expansion and single-mark loss checks.')


if __name__ == '__main__':
    for m in (3,7,13,23):
        path_fixture(m)
    path_fixture(10,panel=True)
    path_fixture(11,fourth=True)
    cyclic = [(i,j,(i+j)%5) for i,j in product(range(5),repeat=2)]
    assert collision_certificate(cyclic,0,0,1) is None
    for t in (1,5,12):
        large_coefficients(t)
    cut_test()
    n, t = 1024, 49152
    assert 4 * (n**3 + 1)**(6*n) * n**t < factorial(t)
    print(f'Exact abstract counting bound: at least {n*n//2} triples, '
          f'every additively separable subfamily has fewer than {t}.')
