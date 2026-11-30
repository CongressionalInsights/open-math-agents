# A dense tripartite system can avoid every six-line cubic exchange

**Answer.** Positive quadratic density in a linear tripartite triple system does not force even one pair of edge-disjoint three-edge matchings with identical nine endpoints. This follows from the explicit grid-free construction of Gishboliner and Shapira. It blocks an inference from the density of the chosen three roles alone. Their construction makes no claim to be a real conic-anchored configuration. [Gishboliner–Shapira, Theorem 1 and Lemma 2.2](https://www.math.tau.ac.il/~asafico/grid.pdf)

## Identifying the exact exchange

Call the two matchings rows and columns. Every row has three vertices, all covered by the columns. A row meets each column at most once by linearity, since the two matchings have no common edge. It must therefore meet each of the three columns exactly once. All nine intersection vertices are distinct. Conversely, the rows and columns of the three-by-three grid are exactly such matchings. Six edges supported on at most nine vertices need not have this shape.

For real four-lines with one conic anchor, independently coloring each off-conic mark in two colors retains, in expectation, three quarters of the lines with both colors among their three remaining marks. Keep one representative of each color on each retained line. This gives a linear tripartite triple system. If the exchange occurs, the six distinct original carriers supply the nine-point cubic identity even though the discarded fourth marks are not used. Repeated, overlapping exchanges were needed in the earlier 28-line proof. [Six-line cubic proof](ConicAffinePatch.md)

## Explicit control with a density calculation

Over an odd prime field of size \(p\), take three separately tagged sets \(X=\mathbb F_p^*, Y=Z=\mathbb F_p\). Order the nonzero elements arbitrarily. For each unordered pair of distinct nonzero elements orient it as \(x<a\) and use the edge
\[
                         (x,\ x+a,\ xa).
\]
There are \(n=3p-1\) vertices and \((p-1)(p-2)/2=(1/18-o(1))n^2\) edges. The first label and either other label recover \(a\). The last two labels are the sum and product of the pair, so determine its unordered roots, and the chosen order recovers the edge uniquely. This proves linearity. The paper also gives a stronger density constant; the displayed version suffices.

For clarity, in a candidate grid the role labels on its nine cells form a Latin square of order three: every row and every column has one of each. After reordering rows and columns, indexing cyclically and, if needed, transposing the grid, one matching is \((p_i,q_i,r_i)\) and the other is \((p_{i+1},q_{i+2},r_i)\), with \(p_i\in X,q_i\in Y,r_i\in Z\). Indeed index the second matching by its shared third-role label; the permutations assigning its first and second labels both have no fixed points and must be the two different 3-cycles, by linearity. The edge relation \(z=x(y-x)\) gives
\[
                  p_i(q_i-p_i)=p_{i+1}(q_{i+2}-p_{i+1}).
\]
Multiply the equations by \(p_{i+2}\) and sum. The \(q\)-terms cancel, leaving \((p_1-p_2)(p_2-p_3)(p_3-p_1)=0\). This contradicts the three distinct first labels. This weighted-cancellation argument is from the paper. [Checked field identity](GridTradeControl.lean) · [Kernel and axiom receipt](grid-trade-verification.json)

One can even give each edge a fourth label while keeping linearity and quadratic density. In the graph of intersecting edges, the maximum degree is at most \(3p\), since each vertex of the triple system has degree at most \(p\). A greedy coloring uses at most \(3p+1\) colors. Add a new vertex for each color, and attach that color vertex to every edge of its class. Intersecting old edges have different colors; disjoint old edges can acquire at most one common vertex. Deleting the fourth role recovers the specified grid-free thinning. Other choices of retained roles are a separate question.

## A concrete real restriction on the construction's law

Suppose three **real scalar** label sets \(X,Y,Z\) have size at most \(m\). The number \(E\) of pairs with \(x(y-x)\in Z\) is \(O(m^{11/6})\). This distinguishes the polynomial law used above from a real model with the same law, irrespective of whether the auxiliary differences \(y-x\) form a small set.

Discard \(x=0\) at cost at most \(m\). Let \(d_y\) count valid first labels for \(y\), and denote their total by \(E'\). Then \(\sum_y d_y(d_y-1)\ge E'^2/m-E'\). For distinct nonzero \(x,x'\) counted together at the same \(y\), their outputs \((z,z')\in Z^2\) lie on the real line
\[
                   z'=kz+k(1-k)x^2,\qquad k=x'/x.
\]
Here \(k\ne0,1\). A slope and intercept recover at most two ordered pairs \((x,x')\). For either pair, \(z\) determines \(y\). Thus the count is at most twice the incidences between at most \(m^2\) distinct real points and \(m^2\) distinct real lines. Szemerédi–Trotter gives \(O(m^{8/3})\), proving the claim. In an arbitrary projective realization, concurrency of lines joining the two off-conic roles at a marked conic point is intrinsic. It does not supply real scalar coordinates satisfying \(z=x(y-x)\). This computation therefore excludes the direct real scalar model, while leaving arbitrary geometric re-embedding and the root conjectures open.

## Pinned Lean scope

A source search in the pinned formal-conjectures checkout at `9097e2f90e66`, its Mathlib tree, and the fork's research Lean files did not locate a reusable declaration for the six-line eight-implies-nine cubic exchange. The Cayley–Bacharach reference in `FormalConjectures/Paper/EisenbudGreenHarris.lean` accompanies different statements about Hilbert functions. This was a source-name and text check, not a proof of library-wide absence. The Lean receipt here is for the field cancellation only. The real incidence estimate and reduction to the published grid-free example are written arguments.
