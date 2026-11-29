"""Check a projected grid for local pinning and separation of its affine spacings."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from check_product_anchors import carrier, verify_witness


def target_coordinate_pins(points):
    # A nonzero minor modulo a prime also has nonzero integer determinant.
    prime = 10007
    by_line = {}
    for i, j in combinations(range(len(points)), 2):
        line = carrier(points[i], points[j])
        by_line.setdefault(line, set()).update((i, j))
    carriers = [sorted(ids) for ids in by_line.values() if len(ids) == 4]
    assert len(carriers) == 520
    # Test the chart change on every ordered triple on a four-point carrier.
    denominators = [1 + 17 * x + 31 * y for x, y in points]
    assert all(denominators)
    ratios = set()
    for line in carriers:
        for i, j, k in permutations(line, 3):
            axis = 0 if points[i][0] != points[j][0] else 1
            ratio = Fraction(points[k][axis] - points[i][axis], points[j][axis] - points[i][axis])
            ratios.add(ratio * Fraction(denominators[j], denominators[k]))
    assert len(ratios) == 24 * len(carriers)
    print(f"The projective chart gives {len(ratios)} distinct affine ratios on the four-point lines.")
    pivots = {}
    for i, j, k, last in carriers:
        for third in (k, last):
            row = {}
            for a, b, c in ((i, j, third), (j, third, i), (third, i, j)):
                row[2 * a] = (points[b][1] - points[c][1]) % prime
                row[2 * a + 1] = (points[c][0] - points[b][0]) % prime
            row = {col: value for col, value in row.items() if value}
            while row:
                col = min(row)
                scale = row[col]
                if col not in pivots:
                    inv = pow(scale, -1, prime)
                    pivots[col] = {column: (value * inv) % prime for column, value in row.items()}
                    break
                for column, value in pivots[col].items():
                    new_value = (row.get(column, 0) - scale * value) % prime
                    if new_value:
                        row[column] = new_value
                    else:
                        row.pop(column, None)
    free = set(range(2 * len(points))) - pivots.keys()
    assert len(pivots) == 493 and len(free) == 19
    # Appending the coordinate rows for all nonpivot columns gives full rank.
    return {j // 2 for j in free}


def main():
    rng = Random(101)
    axes = [(rng.randrange(10**12), rng.randrange(10**12)) for _ in range(14)]

    def point(weights):
        return tuple(sum(w * axes[i][j] for i, w in weights) for j in (0, 1))

    labels = list(product(range(4), repeat=2))
    middle = {}
    targets = {}
    for pair in range(2):
        for u, v in labels:
            middle[pair, 0, u, v] = point([(0, 2 * u), (1, 2 * v), (4 + pair, 1)])
            middle[pair, 1, u, v] = point([(2, 2 * u), (3, 2 * v), (4 + pair, -1)])
    for a, b in labels:
        for c, d in labels:
            p = point([(0, a), (1, b), (2, c), (3, d)])
            targets[a, b, c, d] = p
            verify_witness(p, [middle[0, 0, a, b], middle[0, 1, c, d],
                               middle[1, 0, a, b], middle[1, 1, c, d]])

    point_pins = target_coordinate_pins(list(targets.values()))
    keys = list(targets)
    anchor_pins = set()
    for i in point_pins:
        a, b, c, d = keys[i]
        for pair in range(2):
            anchor_pins.update((middle[pair, 0, a, b], middle[pair, 1, c, d]))
    assert len(point_pins) == 13 and len(anchor_pins) == 20
    print(f"Jacobian rank at least 493/512 over the rationals. "
          f"Pinning {len(point_pins)} target positions via {len(anchor_pins)} anchors kills the target kernel.")

    # Each constraint records an anchor, a known target, and its partner anchor.
    witnesses = {v: [] for v in middle.values()}
    for pair in range(2):
        for (a, b, c, d), p in targets.items():
            left, right = middle[pair, 0, a, b], middle[pair, 1, c, d]
            witnesses[left].append((right, p))
            witnesses[right].append((left, p))
    assert len(witnesses) == 64 and len(set(targets.values())) == 256
    known = {middle[pair, 0, 0, v] for pair in range(2) for v in (0, 1)}
    assert len(known) == 4 and len(known | anchor_pins) == 24
    print(f"Combined certificate uses {len(known | anchor_pins)} middle anchors.")
    sizes = [len(known)]
    for _ in range(2):
        added = set()
        for a, incidences in witnesses.items():
            if a in known:
                continue
            lines = {carrier(b, p) for b, p in incidences if b in known}
            assert all(u * a[0] + v * a[1] + w == 0 for u, v, w in lines)
            if len(lines) >= 2:
                added.add(a)
        known.update(added)
        sizes.append(len(known))
    assert sizes == [4, 36, 64]
    print("With all 256 targets fixed, the number of recovered middle anchors is 4, 36, 64.")


if __name__ == "__main__":
    main()
