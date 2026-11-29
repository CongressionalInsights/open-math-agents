"""Count original-index walks and pinned agreement in the two-direction shell."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt
from random import Random


def primitive(v):
    factor = gcd(*v)
    if next(x for x in v if x) < 0:
        factor = -factor
    return tuple(x//factor for x in v)


def cross(p, q):
    a, b, c = p
    x, y, z = q
    return primitive((b*z-c*y, c*x-a*z, a*y-b*x))


def ordered_triples(pair_counts):
    total = 0
    for pairs in pair_counts.values():
        k = (1+isqrt(1+8*pairs))//2
        assert comb(k, 2) == pairs
        total += 6*comb(k, 3)
    return total


def configuration():
    rng = Random(101)
    forms = [[rng.randrange(1 << 48, 1 << 50) for _ in range(5)] for _ in range(2)]

    def project(p, tag):
        return tuple(sum(a*b for a, b in zip(row, p))+t for row, t in zip(forms, tag))

    sphere = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    points, carriers, source = set(), [], {}
    for i in range(2):
        for b in product(range(2), repeat=2):
            if b[i]:
                continue
            for p, q in permutations(sphere, 2):
                for tag in product(range(3), repeat=2):
                    edge = []
                    for t in (0, 1, i+2, i+3):
                        base = b[:i]+(t,)+b[i+1:]+tuple(a+t*(z-a) for a, z in zip(p, q))
                        edge.append(project(base, tag))
                    source[len(carriers)] = edge[0]
                    carriers.append(edge)
                    points.update(edge)
    return points, carriers, source


def main():
    points, carriers, source = configuration()
    assert len(points) == 540 and len(carriers) == 216
    # The four ideal marks are the two axial and two diagonal directions.
    lines = Counter(cross((*p, 1), (*q, 1)) for p, q in combinations(sorted(points), 2))
    special = lambda a, b: a*b == 0 or abs(a) == abs(b)
    assert max(lines.values()) == 6
    assert max(k for (a, b, _), k in lines.items() if special(a, b)) == 3
    original = {cross((*e[0], 1), (*e[1], 1)) for e in carriers}
    assert original == {line for line, k in lines.items() if k == 6}

    rows, columns, indices = defaultdict(list), defaultdict(list), defaultdict(list)
    for p in points:
        columns[p[0]].append(p)
        rows[p[1]].append(p)
    for e, p in source.items():
        indices[p].append(e)
    assert all(len(fiber) == 3 for fiber in [*rows.values(), *columns.values()])
    walks = [(e, u, g) for e, p in source.items() for u in rows[p[1]] if u != p
             for y in columns[u[0]] if y != u for g in indices[y]]
    assert len(walks) == 4*sum(len(ids)**2 for ids in indices.values()) == 2592

    z = source[0]
    assert len(indices[z]) == 4
    points_off = [(x-z[0], y-z[1]) for x, y in points if x != z[0] and y != z[1]]
    projectivities, inverse_lines = Counter(), Counter()
    for (x, y), (u, v) in combinations(points_off, 2):
        if x != u and y != v:
            projectivities[cross((x*y, y, -x), (u*v, v, -u))] += 1
            inverse_lines[cross((y, x, x*y), (v, u, u*v))] += 1
    agreement = ordered_triples(projectivities)
    assert agreement == ordered_triples(inverse_lines) == 24
    triples = [line for line, k in inverse_lines.items() if k >= 3]
    assert len(triples) == 4 and all(line[2] == 0 for line in triples)
    print(f"540 finite marks, 216 original carriers, {len(walks)} original-index walks.")
    print(f"Pinned mark on four source carriers: {len(points_off)} eligible marks, "
          f"{agreement} ordered agreeing triples (two exact counts).")


if __name__ == "__main__":
    main()
