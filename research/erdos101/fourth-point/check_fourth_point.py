"""Exact finite checks for the cubic graph. Run with Python 3."""

from fractions import Fraction
from itertools import combinations, product


def line(a, b):
    slope = (b**3 - a**3) / (b - a)
    return slope, a**3 - slope * a


def passes(carrier, point):
    slope, intercept = carrier
    u, v = point
    return slope * u + intercept == v


def on_correspondence(a, b, point):
    u, v = point
    return (u - a) * (u - b) * (u + a + b) == u**3 - v


def check_sample(values):
    sample = list(map(Fraction, values))
    triples = set()
    for a, b, c in combinations(sample, 3):
        carrier = line(a, b)
        collinear = passes(carrier, (c, c**3))
        assert collinear == (a + b + c == 0)
        if collinear:
            triples.add(carrier)

    # Use points where several marked triple lines really acquire a fourth point.
    centers = set()
    for (m, s), (k, t) in combinations(sorted(triples), 2):
        if m != k:
            u = (t - s) / (m - k)
            v = m * u + s
            if v != u**3:
                centers.add((u, v))
    assert centers

    x, y = sample[::3], sample[1::3]
    shifts = list(product(x, y))
    grid = list(product({a - b for a in x for b in x},
                        {a - b for a in y for b in y}))
    for p in sorted(centers)[:8]:
        observed = {carrier for carrier in triples if passes(carrier, p)}
        predicted = set()
        for a, b in combinations(sample, 2):
            carrier = line(a, b)
            assert passes(carrier, p) == on_correspondence(a, b, p)
            if on_correspondence(a, b, p) and -a-b in sample and -a-b not in (a, b):
                predicted.add(carrier)
        assert len(observed) >= 2 and predicted == observed

        pairs = [(a, b) for a, b in shifts if a != b and passes(line(a, b), p)]
        incidences = sum(on_correspondence(z + s, w + t, p)
                         for z, w in grid for s, t in shifts)
        assert incidences >= len(shifts) * len(pairs)
    return len(sample), len(triples), len(centers)


if __name__ == "__main__":
    samples = [range(-8, 9),
               [Fraction(i, 3) for i in range(-7, 8)] + [Fraction(1, 5), Fraction(-1, 5)]]
    for sample in samples:
        size, carriers, centers = check_sample(sample)
        print(f"{size} cubic points, {carriers} triple lines, {centers} off-cubic intersections")
    lam = Fraction(2, 39)
    assert 2 - lam / 2 == Fraction(5, 3) + 6 * lam == Fraction(77, 39)
    assert 1 + 9 * lam == Fraction(57, 39)
