"""Build Green69.green_69.R5.H3 from the pinned geometry library and OrchardRoots sources.
Run with the path to the formal-conjectures checkout. The single Lean file goes to stdout.
"""
import hashlib
from pathlib import Path
import re
import sys

src = Path(__file__).resolve().parent
fc = Path(sys.argv[1]).resolve()
repo = src.parents[1] if src.name == 'OrchardRoots' else src / 'public'
modules = """
Products Homothety AffineGrowth Overlap RichMaps MapIncidences DualCuts SecantBound SecantTypes ParallelCopies TriangleLists SharedDirections DirectionBound MarkedLifts Spatial
Infinitesimal AvoidCurve MovingJoins JoinTests SpanSelection Prepared Linearization DegreeOne RayQuadrics FactorPattern Margin RowRatio DenseRows DenseRatio TwoRatios Separate AlignedCapture
Cube Transfer Family Physical
Velocities TranslateCubic Abel JoinSpeed LineChart TangentWeb Constants CubicWitness Guide EscapePair CornerCover ScalarEscape FaceMotion SquareCover CoverCount Diagrams CubicFaces SparseDrawn Oblique RegularFace Regularize Rotations CollectFace LocalRatio Payload ConicTests ChoosePivots PivotResponse FramedRows Endpoint AnchorTable RichBases HighCubic
""".split()

def part(s, a, b):
    return s[s.index(a):s.index(b, s.index(a)+1)]

def lines(s, i, j):
    return '\n'.join(s.splitlines()[i-1:j])

def emit(s):
    s = s.replace('/-!', '/-')
    s = re.sub(r'^(?:import |#print |@\[category ).*$', '', s, flags=re.M)
    s = '\n'.join(line.rstrip() for line in s.splitlines())
    print(re.sub(r'\n{3,}', '\n\n', s.strip()))
    print()

print('import OMAReductions.R_Green69_green_69_R5\nimport Mathlib\n')
emit('''/-!
# High Reidemeister energy forces a cubic

For each fixed line cap k > 0 and δ > 0, a partial Latin table of
collinear triples in three disjoint parts of n real points with at
least δ n^5 cubes forces a cubic through at least c(k,δ) n points
for all sufficiently large n. See Web.cubes_sparse and Web.high_cubic.
In particular the two lower moments, the quartic and the separate
table density hypotheses in Green R5.H3 are unnecessary.

Road map, reading from the end of the file.

* The off-diagonal energy is bounded by the number of diagrams. In
  ANY dense subfamily, there are many actual base records sharing
  k+2 transfers and individually supporting many original diagrams.
* In the resulting table of concurrent joins, Web.endpoint captures
  a prescribed first endpoint on many records by a regular curve of
  bounded degree. The proof uses infinitesimal motions, quadratics,
  and a spatial direction bound. It also treats the alternative
  where many pivots themselves lie on a curve, by choosing common
  columns that distinguish every quadratic on each retained row.
* Lifting back to the original diagrams and permuting axes lets us
  apply this result successively to all eight roles on one face.
* For fixed pivots, except at boundedly many coordinates, a tangent
  motion goes around the closed face. For fixed reference labels,
  pass to a generic pair on the central join. Transport of tangent
  speeds yields the inverse Abel identity below. Its coefficients
  descend to the base field, giving an actual cubic. Finite covers
  and the line cap control all exceptions.

The R5 problem and its energy normalization are due to @julianibarz.
The incidence input below is @JaviSoto's proof of Erdős 1069, blob
606a2c0ed2a59094ed2bfb4352240faf650407e7 in open-math-agents,
with its conclusion written out. The regularization uses the
partial derivative degree bound from @julianibarz's Erdős 101 R1.H2.
The other sections are from CongressionalInsights, OrchardRoots.
The small geometric API below is excerpted from the pinned Formal
Conjectures files ErdosProblems/211 and ErdosProblems/1069.
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/''')
a = (fc/'FormalConjectures/ErdosProblems/211.lean').read_text()
b = (fc/'FormalConjectures/ErdosProblems/1069.lean').read_text()
emit(lines(a,38,45)+'\n\n'+lines(a,89,145)+'\n\nend Erdos211')
emit('section\n'+lines(b,35,50)+'\n\ndef RichBound : Prop :=\n'+
     lines(b,63,65).removesuffix(' := by')+'\n\nend Erdos1069\nend')
st = (repo/'proofs/Erdos1069.erdos_1069.lean').read_bytes()
assert hashlib.sha1(f'blob {len(st)}\0'.encode()+st).hexdigest()=='606a2c0ed2a59094ed2bfb4352240faf650407e7'
emit(st.decode().replace('type_of% @Erdos1069.erdos_1069','Erdos1069.RichBound')
      .replace('theorem OMA.solution :','theorem OMA.SzTrotterSolution :'))

def keep(m, s):
    if m in ('Homothety','AffineGrowth'):
        return s.replace('@[ext] structure Homot','structure Homot').replace(
            'namespace Homot\n', '''namespace Homot

lemma ext {V : Type*} {g h : Homot V} (s : g.scale = h.scale)
    (o : g.offset = h.offset) : g = h := by
  cases g
  cases h
  simp only at s o
  subst_vars
  rfl

''').replace(' ext <;> simp',' apply Homot.ext <;> simp')
    if m == 'Spatial':
        return s.split('theorem direction_little_o')[0] + part(s,'/-- Apply the estimate','/-- One assigned') + 'end OrchardRoots.Spatial'
    if m == 'Cube':
        return s.split('lemma cubes_le_moves')[0]+part(s,'def witnesses','theorem energy_le_moves')+'end LatinTable\nend\nend OrchardRoots'
    if m == 'Transfer':
        return s.split('/-- A maximal collection')[0].replace('A second selection makes all the families disjoint on the level of actual carriers.\n','')+'end Transfer\nend\nend OrchardRoots'
    if m == 'Family':
        return part(s,'namespace OrchardRoots.Energy','lemma Aligned.injective')+part(s,'lemma Aligned.distinct','lemma Aligned.marks')+'end\nend OrchardRoots.Energy'
    if m == 'Physical':
        return 'namespace OrchardRoots.Motion\nopen Green69\nnoncomputable section\n\n'+part(s,'lemma capped_of_green','variable {A : Finset P}')+'end\nend OrchardRoots.Motion'
    if m == 'DenseRows':
        return s.split('lemma remove_stuck')[0]+'end\nend OrchardRoots.Motion'
    if m == 'DenseRatio':
        return s.split('lemma one_row')[0]+part(s,'def rowCost','lemma many_rows')+'end\nend OrchardRoots.Motion'
    if m == 'AlignedCapture':
        return 'namespace OrchardRoots.Motion\n\n'+part(s,'lemma reciprocal_budget','def Capture')+'end OrchardRoots.Motion'
    return s

for mod in modules:
    print('-- '+mod)
    emit(keep(mod, (src/(mod+'.lean')).read_text()))
print('theorem OMA.solution : OMA.R_Green69_green_69_R5.H3 := by\n  exact OrchardRoots.Web.r5_high')
