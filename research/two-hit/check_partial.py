"""Verify missing-cell accounting with overlapping left and right group windows."""
from collections import Counter, defaultdict


def windows(group, multiply, powers, missing, require_threshold):
    t = 10
    m = len(group)
    if require_threshold:
        assert 8000*len(missing) <= m*m
    clean = {(g,h) for g in group for h in group}
    for x,y in missing:
        for i in range(t):
            for j in range(t):
                clean.discard((multiply(x,powers(-i)),multiply(powers(-j),y)))
    assert len(clean) >= m*m-t*t*len(missing)
    neighbors = defaultdict(set)
    for g,h in clean:
        neighbors[0,g].add((1,h))
        neighbors[1,h].add((0,g))
    rest=set(neighbors)
    largest=set()
    while rest:
        start=rest.pop()
        seen={start}
        todo=[start]
        while todo:
            nxt=neighbors[todo.pop()] & rest
            rest.difference_update(nxt)
            seen.update(nxt)
            todo.extend(nxt)
        component={(g,h) for side,g in seen if side==0 for _,h in neighbors[side,g]}
        if len(component)>len(largest):
            largest=component
    assert len(largest)*m*m >= len(clean)**2
    counted={(g,multiply(powers(1),h)) for g,h in largest}
    assert len(counted)==len(largest) and not (missing & counted)
    for g,h in list(sorted(clean))[::max(1,len(clean)//20)]:
        third={multiply(multiply(g,powers(k)),h) for k in range(2*t-1)}
        assert len(third)==2*t-1
        for i in range(t):
            for j in range(t):
                a,b=multiply(g,powers(i)),multiply(powers(j),h)
                assert (a,b) not in missing
                assert multiply(a,b)==multiply(multiply(g,powers(i+j)),h)
    return len(clean),len(counted)


def main():
    m=127
    clean,counted=windows(range(m),lambda x,y:(x+y)%m,lambda a:a%m,
                          {(1,4),(54,71)},True)
    assert clean==counted==15929
    print(f'Order-127 cyclic table with two omitted original cells: {clean} clean windows, '
          f'{counted} distinct certified interior triples.')
    # D_46 is a combinatorial source test only. Its inclusion here does not posit a cap-four realization.
    order=23
    group=[(x,b) for x in range(order) for b in (0,1)]
    def multiply(a,b):
        return ((a[0]+(-1)**a[1]*b[0])%order,(a[1]+b[1])%2)
    assert multiply((1,0),(0,1)) != multiply((0,1),(1,0))
    windows(group,multiply,lambda a:(a%order,0),{((0,1),(3,1))},False)
    # One erroneous value in an otherwise additive cyclic map.
    f=[(3*x+(x==19))%m for x in range(m)]
    failed=sum((f[x]+f[y]-f[(x+y)%m])%m!=0 for x in range(m) for y in range(m))
    assert 6*failed<m*m
    phi=[]
    for x in range(m):
        modes=Counter((f[(x+y)%m]-f[y])%m for y in range(m))
        value,size=modes.most_common(1)[0]
        assert m*(m-size)<=2*failed
        phi.append(value)
    assert phi==[3*x%m for x in range(m)]
    print(f'Noncommutative window identities checked; {failed} failed addition tests recover '
          'the original order-127 homomorphism exactly.')


if __name__=='__main__':
    main()
