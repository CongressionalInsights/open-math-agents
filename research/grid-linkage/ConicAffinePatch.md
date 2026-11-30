# A fixed forbidden patch in the three-layer affine wiring

In the finite-field model the carrier indexed by \((i,j)\) contains
\[
                A_i,\quad B_j,\quad C_{i+j},\quad D_{j+3i}.
\]
The \(A\)'s are anchor labels. **There is a fixed set of 28 carriers in this table that has no real straight-line realization with the anchors on a nonsingular conic, the other marks off it, and at most four marks on any line.** The obstruction already uses just the first three roles. It is algebraic; neither the order of the labels nor wraparound modulo a prime is used. As a consequence, even an arbitrary fixed positive fraction of the indexed table cannot be so realized for sufficiently large primes. General conic-anchored configurations are not assumed to have these additive labels.

## The six-line identity

For integers \(u,v\), use the six cells \((u+i,v+j)\) with \(0\le i,j\le2\) and \(i\ne j\). In the first triple take \(j=i+1\pmod3\) and in the second take \(j=i+2\pmod3\), using the representatives \(0,1,2\) locally. Both triples of lines cover the **same nine distinct marks**, namely
\[
 A_u,A_{u+1},A_{u+2};\quad B_v,B_{v+1},B_{v+2};\quad
 C_{u+v+1},C_{u+v+2},C_{u+v+3}.
\]
The six lines are distinct: the full blocks are prescribed distinct carriers; even merging two cells in these three roles alone would give at least five distinct marks. The three lines in one triple therefore intersect the three in the other in exactly the nine displayed marks.

Any homogeneous cubic through eight of these marks contains the ninth. Here is the elementary union-of-lines case of Cayley–Bacharach. Regard one triple as rows, and let \(G\) be the product of the three column equations. Two rows have all three intersections known. The given cubic \(H\) restricts to a scalar multiple of \(G\) on each of them, since the restricted binary cubics vanish at the same three distinct points (the scalar may be zero). Where the two rows meet, \(G\ne0\) by distinctness of the nine intersections. Thus the scalars coincide. Subtract this multiple of \(G\) from \(H\). The difference is divisible by both full row equations. Its remaining linear factor must vanish at the two known intersections of the third row, hence on that entire row, unless the difference is already zero. This proves the assertion including reducible cubics.

## Ten overlapping applications

Start with a nonzero cubic through \(A_0,A_1,A_2,A_3,B_0,B_1,B_2,C_1,C_2\). Such a cubic exists because nine point evaluations impose at most nine homogeneous linear conditions on ten coefficients. The table specifies the patch by giving the lower corner of each six-cell set above. At every step exactly one of its nine marks is new.

| \((u,v)\) | Mark forced onto the same cubic |
|---|---|
| (0,0) | \(C_3\) |
| (1,0) | \(C_4\) |
| (0,1) | \(B_3\) |
| (1,1) | \(C_5\) |
| (2,0) | \(A_4\) |
| (0,2) | \(B_4\) |
| (2,1) | \(C_6\) |
| (3,0) | \(A_5\) |
| (2,2) | \(C_7\) |
| (4,0) | \(A_6\) |

The union uses 28 distinct cells. Seven distinct anchors now belong to both the cubic and the nonsingular conic. Bézout forces the conic to divide the cubic since \(7>3\cdot2\). The residual factor is a real line, which must already contain the five distinct off-conic seeds \(B_0,B_1,B_2,C_1,C_2\). This contradicts the cap. For primes \(p>19\) even the unused fourth-role indices in this patch all lie in the integer range \([1,19]\); the same finite fragment occurs without wraparound. The proof also applies abstractly over fields by passage to an algebraic closure under the corresponding nonsingularity and distinctness assumptions.

## Consequence for partial tables

Fix \(\delta>0\). By the multidimensional Szemerédi theorem (Furstenberg–Katznelson), there exists \(H=H(\delta)\) such that every subset of \(\{0,\ldots,H-1\}^2\) of density at least \(\delta/2\) contains a translate of a positive integer dilation of \(\{0,\ldots,6\}^2\). This applies to the cell indices, not the geometric coordinates. That square contains the whole patch.

Indeed a set of at least \(\delta p^2\) cells of the prime-field table contains \(\Omega_\delta(p^3)\) parameterized copies of the patch for sufficiently large \(p\). Choose a uniform translation and a uniform nonzero scalar for an \(H\)-square window modulo \(p\). Its expected density is at least \(\delta\), so at least a \(\delta/2\) fraction of windows have density at least \(\delta/2\). Each such window contains a patch by the preceding theorem; its total dilation is nonzero modulo \(p>H\). A given resulting translation and dilation arise from only \(O_H(1)\) windows, by choosing the inner square's origin and dilation in the finite \(H\)-window and solving for the outer translation and dilation. The row and column translations shift the sum-role labels by their sum; the common nonzero dilation preserves all required label incidences and distinctness within each role.

Consequently the maximum number of cells admitting the stated straight realization, even with coordinates chosen afresh for the subfamily, is \(o(p^2)\). This is a density obstruction for the specific affine-indexed model. The earlier result that the anchor–center incidence graph alone can be complete with no four-corner match still holds. For the root questions the missing step is to find a comparable repeated pattern in an arbitrary dense straight arrangement, without postulating an additive indexing of its centers. [Finite-field model](ConicAnchorBoxes.md)

## Checked coordinate form of the cubic exchange

The pinned Lean kernel checks three declarations over an arbitrary field. In `binary_three_roots` the input is a homogeneous binary cubic \(m v^3+buv^2+cu^2v+du^3\). Vanishing at three distinct positions \([1:r_i]\) gives the identity \(m\prod_i(v-r_i u)\) at **all** homogeneous representatives, including \([0:1]\); the zero cubic is allowed. In `glue_rows`, take the first two row equations to be \(x=0\) and \(y=0\). For cubics \(H,G\) vanishing at the three given positions on each row, with \(G(0,0,1)\ne0\), the theorem explicitly factors \(H-cG=xyL\) with \(L\) linear and \(c=H(0,0,1)/G(0,0,1)\). The same coefficient at the row intersection supplies the scalar on both rows. Finally, `ninth_point` proves the missing evaluation for \(H\): at two known points of the third row the factors \(x,y\) are nonzero, so \(L\) vanishes there and therefore at any linear combination of their representatives. The comparison cubic must vanish at that last point; the theorem proves vanishing of the other cubic there. [Checked statements and proofs](CubicExchange.lean) · [Kernel and axiom receipt](cubic-exchange-verification.json)

## Actual columns and the real row chart

The checked theorem `CubicGridColumns.row_chart` constructs a real linear equivalence for any two independent row covectors \(l,m\). Its first two coordinates are their evaluations. The third row of its matrix is their cross product; its determinant is the nonzero squared norm of that cross product. Thus the two row equations become \(x=0\) and \(y=0\).

In those coordinates `columns_ninth` takes the three actual column equations. For a column \(a=(A,B,C)\) the two axis intersections have representatives \((C,0,-A)\) and \((0,C,-B)\). Projective distinctness is tested by a nonzero two-by-two minor. Distinctness of these two intersections forces \(C\ne0\), and distinctness along each row gives three different finite root parameters. The theorem constructs the cubic \(G\) by multiplying the three column forms, proves its evaluation identity, and derives both row restrictions and \(G(0,0,1)\ne0\). Given two known third-row representatives \(p,q\) on columns one and two, and a linear combination on column three, it invokes the checked `CubicExchange.ninth_point`. The only evaluations of the input cubic assumed are its eight known zeros. [Checked real chart, explicit product and ninth-point theorem](CubicGridColumns.lean) · [Pinned replay of both modules](cubic-grid-columns-verification.json)

## Arbitrary real projective lines

The Lean theorem `CubicProjectiveGrid.projective_ninth` takes three row equations and three column equations as nonzero real linear forms on three-dimensional space, plus nine homogeneous point representatives. It assumes the row and column incidences, distinct row–column kernels, and pairwise projective distinctness of the points (linear independence of each pair of representatives). For any homogeneous ternary cubic, eight zero evaluations imply the ninth. There is no assumption about coordinates already being normalized, a comparison cubic, or the span coefficients of the last point. [Statement and proof](CubicProjectiveGrid.lean) · [Pinned kernel and axiom receipt](cubic-projective-grid-verification.json)

The pullback substitutes three linear forms into the ten cubic monomials. Its evaluation theorem works for any real linear map, including a singular one; the grid proof applies it to the inverse row chart. In that chart, each column equation is reconstructed with coefficient of the third coordinate equal to one from its first two intersection points. Those representatives span the original column kernel, so the transformed third intersection satisfies the reconstructed equation. Projective distinctness survives the chart and nonzero rescaling. The same span theorem, applied to the third row, supplies the linear combination required by `columns_ninth`. Homogeneity transfers the zero evaluations between representatives. The argument also covers concurrent row lines or concurrent column lines when the nine intersections are distinct.

## The residual line in conic coordinates

For the conic \(X^2=YZ\), seven distinct parameter roots force the restriction of the cubic to vanish as a polynomial. Six finite roots suffice when the seventh root is at infinity. The resulting coefficient identities give \(H=(X^2-YZ)(aX+bY+cZ)\), where \(a,b,c\) are the coefficients of \(X^3,X^2Y,X^2Z\) in \(H\). Lean checks this identity and its consequence that every off-conic zero satisfies \(aX+bY+cZ=0\). For a nonzero cubic these three coefficients cannot all vanish, so the equation defines a line. [Seven-root lemma](ConicSevenRoots.lean) · [Factorization](ConicFactor.lean) · [Kernel replay and axiom check](conic-factor-verification.json)

For an arbitrary nonsingular real conic with symmetric pairing \(B\), Lean constructs a linear change of coordinates taking the first anchor to the infinite parameter and proves that the other six have distinct finite parameters. In the original coordinates the cubic then has the form \(H(v)=B(v,v)L(v)\) for a linear functional \(L\). The end-to-end patch theorem constructs a nonzero cubic through the nine seeds, propagates its zeros and applies the line cap to the five off-conic seeds. [Coordinate change and factor](ConicChart.lean) · [Complete finite patch theorem](ConicPatch.lean) · [Kernel replay](conic-patch-verification.json)

A separate written argument proves extraction for triples admitting injective real additive labels and gives a fixed-density abstract incidence system missing even seven cells of the patch. Extraction for arbitrary real straight-line configurations remains open here. [Density theorem and obstruction](AdditivePatchDensity.md)
