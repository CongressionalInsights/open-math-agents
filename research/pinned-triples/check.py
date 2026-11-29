"""Exact incidence and interpolation checks for three pinned-pencil fixtures."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "green69/quadrangles"), str(ROOT / "erdos101/shared-connectors")]
from check_overlap import configuration as overlap, cubic_rank
from check_grid import grid
from check_shell_walks import configuration as shell


def rim(triples, x):
    left = {b for a, b, _ in triples if a == x}
    right = {c for a, _, c in triples if a == x}
    edges = [(a, b, c) for a, b, c in triples if b in left and c in right]
    assert len(edges) == len({(b, c) for _, b, c in edges})
    return edges


def overlaps():
    base, labeled = grid(Q(2), Q(5))
    triples = [(e, c, d) for _, (c, d, e) in labeled]
    good = [len(rim(triples, e)) for e in base[8:]]
    assert good == [16]*4
    assert cubic_rank(base) == 9
    marks, lines, left, right, a, b, ab = overlap()
    opposite = {(c, d) for _, c, d in triples}
    spokes = []
    for side in sorted(lines, key=lambda t: sorted(t)):
        if a in side:
            others = side - {a}
            core = others.intersection(left + right)
            if core:
                z, = core
                private, = others - {z}
                pair = (z, private) if z in left else (private, z)
            else:
                pair = (b, ab)
            spokes.append(pair)
            triples.append((a, *pair))
        elif b in side:
            z, = (side - {b}).intersection(left + right)
            private, = side - {b, z}
            triples.append((b, z, private) if z in left else (b, private, z))
        elif not any(set(t) == side for t in triples):
            triples.append(tuple(sorted(side)))
    assert len(triples) == len(lines) == 33
    rim_edges = {(u,v) for _,u,v in rim(triples, a)}
    shared = set(rim(triples, a)) & set(rim(triples, b))
    assert opposite <= rim_edges and {(u,v) for _,u,v in shared} == opposite
    # Use four anchor spokes and only test core endpoints outside the anchors.
    hist = Counter()
    tested = agreed = 0
    for anchor in combinations(spokes, 4):
        anchor_pts = {a, *(z for pair in anchor for z in pair)}
        rank = cubic_rank(anchor_pts)
        hist[rank] += 1
        for u, v in opposite:
            if u in anchor_pts or v in anchor_pts:
                continue
            tested += 1
            agreed += cubic_rank([*anchor_pts,u,v]) < 10
    assert len(marks) == 31 and cubic_rank([*base,a]) == 10
    assert hist == {9: 126} and (tested, agreed) == (560, 0) and len(rim_edges) == 25
    print("12-mark cosets: all four chosen pins retain 16 original edges; cubic rank 9.")
    print(f"31-mark overlap: off-cubic pin has {len(spokes)} spokes, {len(rim_edges)} "
          f"original rim edges including all {len(opposite)} grid edges.")
    print(f"Both off-cubic pins share exactly {len(shared)} original rim edges.")
    print(f"Four-spoke anchor ranks {dict(sorted(hist.items()))}; "
          f"{agreed}/{tested} disjoint base-pair tests extend to a cubic.")


def quintic():
    point = lambda t: (t,t**5,1)
    poles = range(1,9)
    def rank(indices):
        return cubic_rank([point(0),*(point(s*i) for i in indices for s in (-1,1))])
    assert all(rank(I) == 9 for I in combinations(poles,5))
    assert all(rank(I) == 10 for I in combinations(poles,6))
    print("17 quintic marks: all 56 five-spoke tests succeed, all 28 six-spoke tests fail.")


def charts():
    points, lines, _ = shell()
    def gap_and_ratio(edge, m):
        p, q, c, d = edge
        # The original affine parameters for the shell are 0,1,i+2,i+3.
        t = Q(c[0]-p[0], q[0]-p[0])
        z = Q(d[0]-p[0], q[0]-p[0])
        den = lambda x: 1 + m*x[0] + m*m*x[1]
        u, v = t*den(q)/den(c), z*den(q)/den(d)
        return v-u,(v-u)/(v*(1-u))
    counts = []
    for m in (0,1,2,3):
        assert all(1+m*p[0]+m*m*p[1] for p in points)
        data = [gap_and_ratio(e,m) for e in lines]
        gaps = Counter(d for d,_ in data)
        counts.append((len(gaps),max(gaps.values())))
        assert {r for _,r in data} == {Q(-1,3),Q(-1,8)}
    assert counts == [(1,216), (120,3), (168,2), (216,1)]
    print(f"540-mark shell, 216 original lines: (distinct signed gaps, largest class) {counts}.")


if __name__ == "__main__":
    overlaps()
    quintic()
    charts()
