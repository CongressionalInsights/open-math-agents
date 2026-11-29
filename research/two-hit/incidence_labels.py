"""Compute the universal abelian labels of a finite family of typed triples.

Within a role, two return values are equal precisely when every abelian
labelling satisfying a+b=c identifies those two input marks. No reduction
modulo a prime or passage to the rational span is involved.
"""


def subtract_multiple(row, pivot, factor):
    if factor == 0:
        return
    for col, val in pivot.items():
        remainder = row.get(col, 0) - factor * val
        if remainder:
            row[col] = remainder
        else:
            row.pop(col, None)


def _presentation(triples, track_edges=False):
    triples = list(triples)
    columns = {}
    for triple in triples:
        if len(triple) != 3:
            raise ValueError('Expected triples with one mark in each role')
        for side, mark in enumerate(triple):
            columns.setdefault((side, mark), len(columns))
    pivots = {}
    for edge, triple in enumerate(triples):
        row = {columns[side, mark]: sign
               for side, (mark, sign) in enumerate(zip(triple, (1, 1, -1)))}
        if track_edges:
            row[len(columns) + edge] = 1
        while row:
            col = min(row)
            if col >= len(columns):
                break  # An integral dependency with zero vertex boundary.
            if row[col] < 0:
                row = {j: -v for j, v in row.items()}
            if col not in pivots:
                pivots[col] = row
                break
            pivot = pivots[col]
            # One Euclidean step. Swapping a smaller positive leading term
            # into the basis preserves the integer span of basis plus row.
            if row[col] < pivot[col]:
                pivots[col], row = row, pivot
                pivot = pivots[col]
            subtract_multiple(row, pivot, row[col] // pivot[col])

    return columns, pivots


def _reduce(row, ordered_pivots):
    for col, pivot in ordered_pivots:
        subtract_multiple(row, pivot, row.get(col, 0) // pivot[col])


def role_labels(triples):
    """Return a dictionary of canonical quotient labels for each of three roles."""
    columns, pivots = _presentation(triples)
    ordered = sorted(pivots.items())
    labels = [{}, {}, {}]
    for (side, mark), index in columns.items():
        row = {index: 1}
        _reduce(row, ordered)
        labels[side][mark] = tuple(sorted(row.items()))
    return labels


def collision_certificate(triples, side, x, y):
    """Return integer edge coefficients with boundary x-y, or None if separated.

    The keys are zero-based positions in the original iterable. Both requested
    marks must occur in the specified role. The witness need not be shortest.
    """
    columns, pivots = _presentation(triples, track_edges=True)
    src, dst = columns[side, x], columns[side, y]
    if src == dst:
        return {}
    row = {src: 1, dst: -1}
    _reduce(row, sorted(pivots.items()))
    if any(col < len(columns) for col in row):
        return None
    return {col - len(columns): -value for col, value in row.items()}
