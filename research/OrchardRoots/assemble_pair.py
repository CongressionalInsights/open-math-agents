"""Assemble a one-file proof of the aligned-joins step in Green R1.H2.R1.
Run like assemble.py, with the same pinned project and geometry prerequisites.
"""
from contextlib import redirect_stdout
from pathlib import Path
import hashlib
import io
import runpy

# Reuse the geometry development through the proof for dense cubes.
src = Path(__file__).resolve().parent
body = io.StringIO()
with redirect_stdout(body):
    lib = runpy.run_path(str(src / 'assemble.py'))
emit, lines, repo = lib['emit'], lib['lines'], lib['repo']
first = body.getvalue().split('lemma energy_le_cubes')[0]
first = first.replace('import OMAReductions.R_Green69_green_69_R5',
                      'import OMAReductions.R_Green69_green_69_R1_H2_R1')
first = first.replace('# High Reidemeister energy forces a cubic','''# A cubic from aligned joins in a dense family of collinear triples

For fixed k and positive density, k+3 distinct aligned joins per
record suffice. The last theorem is Cross.aligned_solution.

The argument uses the theorem for dense cubes proved below.
First, the endpoint argument of that proof applies to both ends of
a chosen slot, retaining the same positive-density set of records.
A coloring gives disjoint roles. For each ordered pair of pivots, a
bounded-degree equation now holds on the transition pairs. Only O(n)
distinct irreducible sections can contain a linear number of points
of the coordinate grid. We use the rank blocks of @ubuwaits and a
dimension proof of the plane intersection bound. Cauchy-Schwarz gives
a positive multiple of n^5 actual labeled cubes, so the first theorem
applies. See Cross.guided_cubes, Cross.aligned_sparse and Cross.table_cubic.

The ordered grid, sign tests, substitution and component cover in the
later part of the file are excerpted from the proof by @ubuwaits of
Erdos101.erdos_101.R1.H1.R1.H2, blob
4c4f871a8cc012548d4d9b13e3dfe289ae720dcf in open-math-agents.

## High Reidemeister energy forces a cubic''')
first = first.replace('See Web.cubes_sparse and Web.high_cubic.', 'See Web.cubes_sparse.')
print(first.split('-- Physical\n')[0])
emit((src/'Physical.lean').read_text())
print('-- Velocities\n'+first.split('-- Velocities\n')[1])
print('end\nend OrchardRoots.Web\n')

data = (repo/'proofs/Erdos101.erdos_101.R1.H1.R1.H2.lean').read_bytes()
assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest() == '4c4f871a8cc012548d4d9b13e3dfe289ae720dcf'
ext = data.decode()
print('-- Ordered grids and polynomial branches by @ubuwaits')
emit(lines(ext,15,195)+'\nend Erdos101Parabola\nend')
emit(lines(ext,600,1157)+'\nend Erdos101SecantCoordinates\nend')
emit(lines(ext,1876,1925)+'\nend Erdos101SecantComponents')

for mod in """
PlaneRank PlaneBezout LinkCurve CurveBoxes RichSections LinkMass LinkSections
SmallSupport LinkEnergy TwoGuides TwoCurves ColorRoles MirrorJoins SingleSlot
AlignedCubic AlignedSolution
""".split():
    print('-- '+mod)
    emit((src/(mod+'.lean')).read_text())

print('theorem OMA.solution : OMA.R_Green69_green_69_R1_H2_R1.H2 := by\n  exact OrchardRoots.Cross.aligned_solution')
