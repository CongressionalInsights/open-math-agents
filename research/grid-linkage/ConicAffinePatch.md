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

The geometry and the density deduction are written proofs. The ten finite steps and the union of 28 cells were checked by exact label-set computation. Neither theorem is submitted as a Lean proof of a registered slot.
