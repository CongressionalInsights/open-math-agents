"""Certify two-round reconstructions within three residue classes on the real cusp."""
from functools import lru_cache


def check():
    m, H = 11, 8
    M, width = (m**4-1)//2, m//2
    colors = [{0,1,2,5}, {3,4,6,7}]
    for c in colors:
        assert {(x+y)%H for x in c for y in c} == set(range(H))
    bands = {i*m**j+s for i in range(-width,width+1) for j in range(4)
             for s in range(-24*H,24*H+1)}
    assert max(map(abs,bands)) <= M
    seeds = [{x for x in bands if x%H in c} for c in colors]
    assert seeds[0].isdisjoint(seeds[1])

    def pairs(a,b,shift,c,target):
        # Seek two unordered pairs summing to a+b+shift with both labels of color c.
        residue = next(r for r in colors[c] if (a+b+shift-r)%H in colors[c])
        found = []
        for i in range(-5,6):
            h = (residue-a)%H + i*H
            x,y = a+h, b+shift-h
            pair = tuple(sorted((x,y)))
            if len({x,y,target}) == 3 and pair not in found:
                found.append(pair)
                if len(found) == 2:
                    return found
        raise AssertionError('missing distinct secants')

    @lru_cache(None)
    def first(a,b,target,j,c):
        ab = pairs(a,b,-j-target-a-b,c,target)
        for x,y in ab:
            assert x in seeds[c] and y in seeds[c] and x+y+target == -j
        assert -M <= target <= M

    for j in [-1,0,1]:
        for t in range(-M,M+1):
            rem, digits = t, []
            for k in range(4):
                v = (rem+width)%m-width
                digits.append(v*m**k)
                rem = (rem-v)//m
            assert rem == 0 and sum(digits) == t
            a,b,c,d = digits
            for pool in [0,1]:
                base1, base2 = -a-b, -j-c-d
                # Keep the association with the two halves after unordered deduplication.
                residue = next(r for r in colors[pool] if (base1+base2-r)%H in colors[pool])
                lines = set()
                for i in range(-5,6):
                    h = (residue-base1)%H+i*H
                    u,v = base1+h,base2-h
                    if len({u,v,t}) != 3:
                        continue
                    first(a,b,u,j,pool)
                    first(c,d,v,j,pool)
                    assert u%H in colors[pool] and v%H in colors[pool] and t+u+v == -j
                    lines.add(tuple(sorted((u,v))))
                    if len(lines) == 2:
                        break
                assert len(lines) == 2
    mixed = sum(2*M+1-abs(x) for x in range(-M,M+1))
    print(f'{3*(2*M+1)} real cusp marks, disjoint pools of {3*len(seeds[0])} and '
          f'{3*len(seeds[1])}; every label recovered by both in two rounds. '
          f'{mixed} original mixed triple lines.')


if __name__ == '__main__':
    check()
