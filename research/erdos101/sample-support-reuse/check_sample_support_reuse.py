"""Exact checks for mixed triple samples and coupled squares with shared marks."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import json
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "overlap-cycles"))
from check_overlap_cycles import (PRIME, adj, affine, cross, cubic_kernel, cubic_row,
                                  cycle, det, dot, key, matvec, mm, secants)

LEFT = [(F(6), F(11))] * 4
RIGHT = [(F(2), F(11, 5))] * 4


def reduce_matrix(matrix):
    return tuple(tuple(x % PRIME for x in row) for row in matrix)


def commutator(a, b):
    # Projective representatives, so the adjugate represents the inverse.
    return reduce_matrix(mm(mm(a, b), mm(adj(a), adj(b))))


class RowBasis:
    """Independent rows over the prime field, indexed by their first nonzero entry."""
    def __init__(self):
        self.pivots = {}

    def add(self, values):
        row = [a % PRIME for a in values]
        for index, old in sorted(self.pivots.items()):
            if row[index]:
                factor = row[index]
                row = [(a - factor*b) % PRIME for a, b in zip(row, old)]
        index = next((i for i, value in enumerate(row) if value), None)
        if index is not None:
            inv = pow(row[index], -1, PRIME)
            self.pivots[index] = [(a*inv) % PRIME for a in row]

    def rank(self):
        return len(self.pivots)


def universal_words(columns):
    left_marks, first, h1, ratios1 = cycle(columns[:4], LEFT)
    u, v = left_marks[4:6]
    _, second, h2, ratios2 = cycle([v, u, columns[4], columns[5]], RIGHT)
    assert h1 == h2 == 1 and len(set(ratios1)) == len(set(ratios2)) == 1
    first, second = [reduce_matrix(w) for w in first], [reduce_matrix(w) for w in second]
    for i, w in enumerate(first):
        yield ("left", i), w
    for j, w in enumerate(second):
        yield ("right", j), w
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            yield ("commutator", i, j), commutator(a, b)


def separation_certificate():
    # For each word the 64 coefficients are x_i y_j for two fixed lifts.
    rng = Random(589327)
    bases = defaultdict(RowBasis)
    finished = {}
    for probe in range(1, 61):
        columns = [(rng.randint(-90, 90), rng.randint(-90, 90), 1) for _ in range(8)]
        for name, word in universal_words(columns):
            assert det(word) % PRIME
            if name in finished:
                continue
            images = [matvec(word, col) for col in columns]
            entries = [cross(image, col) for image in images for col in columns]
            for row in zip(*entries):
                bases[name].add(row)
            if bases[name].rank() == 64:
                finished[name] = probe
        if len(finished) == 80:
            break
    assert len(finished) == 80
    groups = {}
    for kind in ("left", "right", "commutator"):
        names = [key for key in bases if key[0] == kind]
        groups[kind] = dict(words=len(names), minimum_rank=min(bases[key].rank() for key in names),
                            last_probe_needed=max(finished[key] for key in names))
    return dict(prime=PRIME, affine_columns=8, seed=589327, coefficient_columns=64, groups=groups)


def colored_product(size=3):
    # Two configurations have the same station heights. Their free
    # coordinates add after one rational affine projection of their product.
    rng = Random(803547)
    a, b, v, u = [[tuple(5*rng.randrange(-2000000, 2000000) for _ in range(2))
                      for _ in range(size)] for _ in range(4)]
    edges = {}
    for i, j, k, l in product(range(size), repeat=4):
        left = [a[i], b[j], affine(a[i], b[j], 6), affine(a[i], b[j], 11)]
        right = [affine(v[k], u[l], F(11, 5)), affine(v[k], u[l], 2), u[l], v[k]]
        marks = []
        for height, xy, zw in zip((-1, 0, 5, 10), left, right):
            p = (height*10**10+xy[0]+zw[0], xy[1]+zw[1], 1)
            assert all(F(t).denominator == 1 for t in p)
            marks.append(tuple(map(int, p)))
        assert marks[1][0] < 2*10**10 < marks[2][0]
        assert affine(marks[0], marks[1], 6) == marks[2]
        assert affine(marks[0], marks[1], 11) == marks[3]
        edges[i, j, k, l] = tuple(marks)
    return edges


def true_sample_counts(edges):
    points = sorted({p for edge in edges.values() for p in edge[:3]})
    index = {p: i for i, p in enumerate(points)}
    triples = {tuple(index[p] for p in edge[:3]) for edge in edges.values()}
    lines = secants(points)
    assert {frozenset(t) for t in triples} == {frozenset(t) for t in lines.values() if len(t) >= 3}
    incidence = defaultdict(set)
    for line in triples:
        for pivot in line:
            incidence[pivot].add(line)
    rows = [cubic_row(p) for p in points]
    reduced = [tuple(a % PRIME for a in row) for row in rows]
    hits, counts = {}, Counter()
    for base in sorted(triples):
        for p, q in permutations(base, 2):
            for first, second in combinations(sorted(incidence[p] - {base}), 2):
                for third in incidence[q] - {base}:
                    seed = sorted(set(base + first + second + third))
                    if len(seed) != 9:
                        continue
                    rank, label = cubic_kernel([reduced[i] for i in seed])
                    assert rank == 9
                    if label not in hits:
                        possible = {i for i, row in enumerate(reduced) if dot(label, row) % PRIME == 0}
                        if len(possible) > 9:
                            rank, exact = cubic_kernel([rows[i] for i in seed], modular=False)
                            assert rank == 9 and all(dot(exact, rows[i]) == 0 for i in possible)
                        hits[label] = possible
                    assert set(seed) <= hits[label]
                    counts[label] += 1
    by_samples, by_cubics = Counter(), Counter()
    for label, count in counts.items():
        support = len(hits[label])
        by_samples[support] += count
        by_cubics[support] += 1
    return dict(points=len(points), triples=len(triples), maximum_collinear=3,
                clean_samples=sum(counts.values()), distinct_cubics=len(counts),
                samples_by_support=dict(sorted(by_samples.items())),
                distinct_cubics_by_support=dict(sorted(by_cubics.items())))


def shared_conic_samples():
    # Six prescribed parabola points supply two chords through p and one
    # through q. Distinct horizontal baselines give distinct cubic fits.
    parameters = [(1, 4, 9, 12, 6, 19), (3, 10, 2, 18, 8, 21),
                  (7, 16, 11, 15, 1, 23), (2, 13, 4, 20, 5, 17)]
    curves, seeds, marks = [], [], set()
    for j, row in enumerate(parameters):
        pts = [(s, s*s, 1) for s in row]
        p = key(cross(cross(pts[0], pts[1]), cross(pts[2], pts[3])))
        assert p[2]
        base = (0, p[2], -p[1])
        q = key(cross(base, cross(pts[4], pts[5])))
        r = key((F(501+123*j), F(p[1], p[2]), 1))
        seed = [p, q, r] + pts
        assert len(set(map(key, seed))) == 9
        assert all(dot(base, v) != 0 for v in pts)
        rank, form = cubic_kernel([cubic_row(v) for v in seed], modular=False)
        assert rank == 9
        curves.append((base, form))
        seeds.append(set(map(key, seed)))
        marks.update(map(key, seed))
    assert len({f for _, f in curves}) == len(parameters)
    on_conic = {v for v in marks if v[0]**2 == v[1]*v[2]}
    supports = []
    for seed, (base, form) in zip(seeds, curves):
        support = {v for v in marks if dot(form, cubic_row(v)) == 0}
        baseline = {v for v in marks if dot(base, v) == 0}
        assert support == on_conic | baseline and seed <= support and len(baseline - on_conic) == 3
        supports.append(len(support))
    return dict(marks=len(marks), global_cap=max(map(len, secants(sorted(marks)).values())),
                shared_conic_marks=len(on_conic), distinct_line_components=len(curves),
                exact_supports=supports)


def check_images(word, points, lookup):
    """Check that the projective transformation misses all original marks."""
    (a, b, c), (d, e, f), (g, h, i) = word
    assert det(word) % PRIME
    for x, y in points:
        z = (g*x+h*y+i) % PRIME
        if z:
            scale = pow(z, -1, PRIME)
            assert ((a*x+b*y+c)*scale % PRIME, (d*x+e*y+f)*scale % PRIME) not in lookup
        # At z=0 invertibility gives a nonzero point at infinity.


def product_checks(edges, size=3):
    points = sorted({p for edge in edges.values() for p in edge})
    index = {p: i for i, p in enumerate(points)}
    expected = {frozenset(index[p] for p in edge) for edge in edges.values()}
    observed = {frozenset(t) for t in secants(points).values() if len(t) >= 3}
    assert observed == expected and len(expected) == size**4
    degrees = Counter(p for edge in edges.values() for p in edge)
    assert len(degrees) == 4*size**3 and set(degrees.values()) == {size}
    # Certify every tested word on every coupled pair against all
    # marked outputs. Reduction distinguishes all points; a modular miss is exact.
    lookup = {(x % PRIME, y % PRIME) for x, y, _ in points}
    assert len(lookup) == len(points)
    modular_points = sorted(lookup)
    total_pairs = individual_inputs = commutator_inputs = 0
    choices = range(size)
    for (i, j, k, l), root in edges.items():
        a, b, u, v = root
        left, right = [], []
        for ii, jj in product(choices, repeat=2):
            if ii != i and jj != j:
                others = [edges[ii,j,k,l], edges[ii,jj,k,l], edges[i,jj,k,l]]
                marks, words, h, _ = cycle([a, b, others[0][0], others[1][1]], LEFT)
                assert h == 1 and set(marks) == set(root).union(*others) and len(set(marks)) == 12
                left.append((set(marks), [reduce_matrix(w) for w in words]))
        for kk, ll in product(choices, repeat=2):
            if kk != k and ll != l:
                others = [edges[i,j,kk,l], edges[i,j,kk,ll], edges[i,j,k,ll]]
                marks, words, h, _ = cycle([v, u, others[0][3], others[1][2]], RIGHT)
                assert h == 1 and set(marks) == set(root).union(*others) and len(set(marks)) == 12
                right.append((set(marks), [reduce_matrix(w) for w in words]))
        assert len(left) == len(right) == (size-1)**2
        for _, words in left + right:
            for word in words:
                check_images(word, modular_points, lookup)
                individual_inputs += len(points)
        for (s, first), (t, second) in product(left, right):
            assert s & t == set(root)
            for a_word, b_word in product(first, second):
                check_images(commutator(a_word, b_word), modular_points, lookup)
                commutator_inputs += len(points)
            total_pairs += 1
    return dict(marks=len(points), complete_lines=len(edges), maximum_collinear=4,
                degree_every_mark=size, squares_per_bank_per_line=(size-1)**2,
                clean_rooted_pairs=total_pairs, individual_word_inputs=individual_inputs,
                commutator_inputs=commutator_inputs,
                marked_transfers=0)


if __name__ == "__main__":
    edges = colored_product()
    print(json.dumps(dict(separation=separation_certificate(), reused_product=product_checks(edges),
                          green_samples=true_sample_counts(edges), shared_conic=shared_conic_samples()), sort_keys=True, indent=2))
