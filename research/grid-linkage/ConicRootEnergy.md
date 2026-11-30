# Second conic roots of the sides of rainbow triangles

Let \(N\) distinct real projective marks have at most four on a line. Each of \(M\) distinct selected lines contains exactly one marked point of a fixed nonsingular real conic \(C\) and three off-conic marks. An irreducible real conic supporting a positive-density family is nonsingular: an irreducible real quadratic that splits into conjugate lines has at most one real point, supporting only \(O(N)\) selected lines. Write \(a\) for the marked conic point and \(b\) for the other conic intersection, counted with multiplicity. The second point is real and may be the first point on a tangent.

**Second-root bound.** Write \(m_b\) for the number of selected lines with second root \(b\). Then, with an absolute constant,
\[
                  \sum_b m_b^2=O(N^{14/5}).
\]
In particular \(M\ge\delta N^2\) forces \(\Omega_\delta(N^{6/5})\) distinct second roots. Any prescribed \(O(N)\) conic points, even chosen after seeing the configuration, can be second roots of at most \(O(N^{19/10})\) selected lines. These are geometric intersections; no extra original mark is inferred. Tangents alone number at most the number of anchors.

## What removal gives, and what a single triangle allows

On the off-conic marks insert the three edges of each selected triple and give them its anchor's color. Distinct selected triangles share no edge, since two marks determine their carrier. At one anchor its triangles are vertex-disjoint, since an anchor and an off-conic vertex determine a unique line. Thus any graph triangle other than a selected triangle has three distinct colors: two equal-colored incident edges would already determine their entire original triangle. Deleting all triangles requires deleting at least \(M\) edges. At fixed \(M\ge\delta N^2\), the graph triangle removal lemma gives \(\Omega_\delta(N^3)\) triangles (pad the off-conic graph with isolated vertices to size \(N\)). Only \(M\) are the original triples. Each remaining triangle has three different sides of the original arrangement.

Normalize the conic projectively to the parabola. A chord with finite parameters \(a,b\) has equation \(y=(a+b)x-ab\). Choose any six distinct generic real parameters, pair them into three chords and mark the first root of each. The three pairwise intersections give the off-conic triangle. Add one private generic off-conic mark on each side. With three anchors and three triangle vertices, any other line has at most two anchors and at most one vertex; the private marks can avoid all unwanted secants. The construction works on a nonempty open set of parameter sextuples. In particular no additional polynomial equation in the six roots alone holds on every rainbow triangle. In one exact example the root pairs are \((0,3),(1,5),(2,8)\), the side intersections are \((5/3,5),(16/7,48/7),(11/4,23/2)\), and private marks are \((9,27),(10,55),(11,94)\). Direct pair enumeration on these nine marks gives precisely three four-point lines and no other line with three marks.

## The common projectivity for overlapping root incidences

Use the conic parametrization \([s:t]\mapsto[st:s^2:t^2]\). For every off-conic mark \(p=[X:Y:Z]\), all chords through it pair their roots by the same projectivity
\[
              I_p=\begin{pmatrix}X&-Y\\Z&-X\end{pmatrix}.
\]
The chord equation verifies the formula in an affine chart, and homogenization includes points at infinity and tangents. Its square is \((X^2-YZ)\,\mathrm{Id}\), a nonzero scalar. Distinct centers give distinct projectivities, since this is a projective linear identification of the center plane with the trace-zero matrix plane.

Fix two different off-conic marks \(p,q\). Whenever two of their incidences use the same second root, \(I_p(a)=I_q(a')=b\), their first roots satisfy
\[
                       a'=g(a),\qquad g=I_q I_p.
\]
For fixed ordered \(p,q,a\), there is at most one such match, since \(b\) and \(a'\) are determined. Crucially, each nonidentity \(g\) has at most four representations by ordered original centers. Indeed \(g I_p\) must be proportional to the trace-zero matrix \(I_q\). Writing \(g=\left(\begin{smallmatrix}u&v\\w&z\end{smallmatrix}\right)\), this requires
\[
                       (u-z)X-wY+vZ=0.
\]
The equation cuts out a genuine projective line unless \(g\) is scalar. At most four original marks lie on that line, and \(g,p\) determine \(q\). The identity occurs only for equal centers. This is where the cap on the *original off-conic marks* affects the estimate. [Checked matrix identities](ConicRootEnergy.lean)

## Counting the matches

Let \(A\) be the anchor parameters. For a fixed \(b\), the \(m_b\) carriers give \(h_b=3m_b\) incidences with distinct off-conic centers: two different lines through \(b\) cannot also share an off-conic mark. Ordered matches of different centers therefore number \(\sum_b h_b(h_b-1)\). Map each match to the incidence \(((a,a'),g)\) in \(A\times A\) and the graph of \(g\). Its multiplicity is at most four by the preceding argument.

There are at most \(N^2\) different nonidentity transformations and at most \(N^2\) grid points. Use a real parameter chart finite on \(A\), and split Möbius graphs at poles into at most two simple arcs. Two different transformations agree at at most two arguments. Three distinct grid points belong to at most one graph, because a projectivity is uniquely determined by three distinct arguments and their images. Repeated input or output among distinct grid points makes a triple impossible. These are precisely the bounded intersections and three degrees of freedom required by the Pach–Sharir incidence theorem. For \(P\) points and \(L\) such arcs its bound is \(O(P^{3/5}L^{4/5}+P+L)\). Substituting gives \(O(N^{14/5})\) matches. Adding the diagonal contribution \(\sum_b h_b=3M=O(N^2)\) proves the claimed second moment. The only incidence theorem used in this step is Pach and Sharir, *On the Number of Incidences Between Points and Curves*, Combinatorics, Probability and Computing 7 (1998), 121–127.

By Cauchy–Schwarz any pool of \(H\) second roots serves at most \(O(H^{1/2}N^{7/5})\) selected lines. Each line supplies three shadow edges, each in at most \(N\) graph triangles. Thus at fixed quadratic density, any \(O(N)\)-point pool touches at most \(O(N^{29/10})=o(N^3)\) rainbow triangles on even one side. More generally the very lines occurring as sides of rainbow triangles must have \(\Omega_\delta(N^{6/5})\) different second roots, since removal gives quadratically many distinct participating lines and the bound applies to every subfamily.

The proof gives a constraint on shared roots across triangles without demanding an identity on one triangle. A continuum of unmarked second roots is available. The estimate therefore yields neither a contradiction to fixed density nor a second marked point on a common curve. Those remain the missing conclusions for the conjectures.

The triangle-removal step, incidence estimate, and consequences are written proofs. The Lean file checks the chord equation, the homogeneous involution square, and when the trace condition defines a genuine line. [Kernel and axiom receipt](conic-root-verification.json)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/conic-root-replay.json ConicRootEnergy
cmp conic-root-verification.json /tmp/conic-root-replay.json
~~~
