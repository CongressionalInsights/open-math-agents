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


def role_labels(triples):
    """Return a dictionary of canonical quotient labels for each of three roles."""
    columns = {}
    pivots = {}
    for triple in triples:
        if len(triple) != 3:
            raise ValueError('Expected triples with one mark in each role')
        row = {columns.setdefault((side, mark), len(columns)): sign
               for side, (mark, sign) in enumerate(zip(triple, (1, 1, -1)))}
        while row:
            col = min(row)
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

    ordered = sorted(pivots)
    labels = [{}, {}, {}]
    for (side, mark), index in columns.items():
        row = {index: 1}
        for col in ordered:
            pivot = pivots[col]
            subtract_multiple(row, pivot, row.get(col, 0) // pivot[col])
        labels[side][mark] = tuple(sorted(row.items()))
    return labels
