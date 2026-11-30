# Linking grids on the original carriers

A proper grid consists of six **specified** triple lines. Its three rows and three columns meet in nine distinct designated marks, and each line uses the three indicated marks. A drawing can have extra intersections or ambient marks. They enter a grid only when they belong to the specified triples. The ambient set has N marks and line cap k.

![Exact-coordinate comparison of the two controls](original-carriers.png)

[Vector PDF](original-carriers.pdf) · [Coordinates](controls.py) · [Rendering program](render.py) · [Exact checks](check_linkage.py)

## A sufficient linkage using only marked overlaps

**Three-grid test.** Take three proper grids with distinct nine-mark sets. Suppose every pair shares at least seven marks. If a mark belongs to two grids and is absent from the third, a unique real cubic equation up to scale vanishes on all three grids. More generally, replace seven shared marks by a rank test for each pair: the four row-product and column-product coefficient vectors have rank three. One distinguishing mark still suffices. The cubic can be reducible. Within a chain of certified triples of grids, successive triples sharing a *pair of distinct grid pencils* certify the same cubic. Sharing just one grid leaves a pencil of possibilities.

Here and below cubic forms are homogeneous ternary cubics, a ten-dimensional real vector space. Write R and C for the products of the three row lines and the three column lines of a proper grid. They have no common line component. Their common zeros are exactly the nine grid marks, also over the complex numbers. The full space of cubics vanishing at these marks is the two-dimensional vector space U=span(R,C), or a projective line called the grid's pencil.

For an elementary proof, restrict any vanishing cubic F to each row. Its restriction there is a scalar multiple of C, because both vanish at the same three distinct points of the projective line and C is nonzero on that line as a polynomial. Any pair of row lines has an intersection where C does not vanish, since the nine grid marks are distinct. Evaluation there shows that the scalars agree. Subtracting that multiple of C leaves a multiple of R. Eight grid marks already impose eight independent conditions: put the missing mark in the final row and use the first two rows to write F−aC=r₁r₂L. The two retained marks of the final row force L to be a multiple of its equation. In particular every seven of the nine impose seven independent conditions.

Two distinct pencils sharing seven marks therefore lie in a vector space of dimension three and meet in dimension one. For the general coefficient test this conclusion is simply the dimension formula. Let U,V be the pencils sharing a distinguishing mark p, and W the third. Evaluation at p kills U+V and is nonzero on W because p is outside W's nine base marks. Its kernel inside W has dimension one. Both intersections W∩U and W∩V are nonzero subspaces of this kernel, hence the very same line of cubic forms. Edge-sharing propagation follows because U∩V already identifies the form up to scale. This proof uses independent conditions, with no assumption that nine common intersections distinguish two irreducible cubics. [Lean rank and separator lemmas](PencilLinks.lean)

![A mark separator and a nonconcurrent three-grid example](grid-linkage.png)

[Vector PDF](grid-linkage.pdf) · [Rendering program](render_linkage.py)

**Positive control.** In the m=16 complete cuspidal panel, use each consecutive 3-by-3 table window and its six off-diagonal cells. Starts range over a 14-by-14 integer lattice. Join horizontal, vertical and slope −1 neighbors across the unit squares. Each triangular face has seven marks in every pair of its three grids and just six common to all three. The 338 triangles are connected by shared edges. Exact enumeration gives 196 distinct pencils, 533 overlap edges and 254 different original triple lines with 61 distinct marks in their union. All three designated marks on each of those lines lie on the unique common cubic y=x³. Solving for the intersection of the first two neighboring pencils recovers x³−y up to scale. Direct evaluation also certifies the remaining two corner lines. The same window pattern works for m≥4. It uses distinct original carriers as witnesses, with no repeated counting of shared lines.

**Negative controls and checked visual predictions.**

- The first diagram uses the role order A,C,B for the equation label(A)+label(C)=label(B). For the cusp P(t)=(t,t³), the secant from P(29) to P(31) gives oriented determinants −199980 and +127980 at P(−70) and P(−50). The plot uses affine coordinates. The viewer rays are guides, and the top panel draws just the 256 designated original lines.
- The 54-line fixture consists of nine explicitly translated copies of six designated real carriers. Coordinates in each tile subtract the displayed translation. The coefficients (+1,−1,+1,−1,+1,−1) on each copy give the exact integer boundary e_start−e_end; all other coefficients cancel. Supports and terminal pairs are disjoint across copies. One deletion in each copy gives an injectively labelled remainder, as checked in the integer quotient. Thus nine deletions are necessary and sufficient. There are **zero proper grids among its designated lines**. A grid is connected through its designated marks, and the six lines of any one copy have ten distinct marks. Their cubic evaluation matrix has rank ten, excluding even a reducible cubic through all ten.
- For an example where pairwise links disagree, put P(t)=t³−49t. The levels −120,0,120 have integer roots {−8,3,5}, {−7,0,7}, {−5,−3,8}, respectively. Take as grid marks the products of root sets for level pairs (−120,−120), (0,120), (120,0). The horizontal and vertical carriers are distinct across grids. Color the cell with row and column indices i,j by i+j modulo three. All 18 designated lines have one mark of each role. The 27-mark set has cap four. The pencils lie in span(P(x),P(y),1), homogenizing each term to degree three. Every pair has rank three and hence a unique common form; the three such forms are independent. Each is a smooth cubic over the complex numbers: its affine singularity ideal contains 1 in the exact rational Gröbner basis, and its nonzero pure x³ and y³ coefficients exclude a singularity at infinity. All 27 evaluations together have rank ten. Thus even pairwise *irreducible* common cubics do not settle the three-grid question.
- Translating a single proper cuspidal grid by (1009,10007) gives a pair whose four pencil generators have rank four. No nonzero cubic contains both complete grids. This is a separate translated test, not extra lines in the original cubic panel.

## A fixed-density obstruction to propagation by shared marks

For every fixed integer r>4, there are real cap-three examples with positive density, with essentially all selected carriers in proper grids, in which **every connected component for overlap in six or more marks covers only O(N^(8/r)) distinct original lines**. In particular the seven-mark separator construction cannot force a quadratic component. For r=12 any attempt to cover a positive fraction of the lines by taking one separate group per overlap component needs Ω(N^(4/3)) groups. This exceeds the earlier sufficient cover exponent 46/37. All the actual pencils in this example nevertheless contain the *same irreducible cubic*, so equal cubics across components must be recognized algebraically or geometrically.

Use three copies of D={−m,…,m}^r, q=2m+1 and all triples with x+y+z=0. With radix b=6m+5, encode a vector by its integer positional sum and add b^r, 3b^r, −4b^r according to its role. Send the resulting parameter t to (t,t³). The three parameters of any collinear triple must sum to zero. Successive reduction modulo b gives zero in each coordinate and then zero tag sum, requiring one of each role. The construction has N=3q^r marks and (3m²+3m+1)^r original lines, with density tending to (3/4)^r/9. Each mark has degree at least (m+1)^r. All but Oᵣ(N²/m) carriers are in proper grids: keep those with the first coordinate of each of x,y,z at distance at least four from the boundary. Use x+a e₁ and y+(b'−1)e₁ for the six distinct off-diagonal positions 0≤a,b'≤2; the sums stay in range, the two cyclic permutations give a grid and its (0,1) cell is the original carrier. The bound on the boundary layer follows by counting O(m) exceptional index pairs in coordinate one. [Original plane realization and nine-seed bound](https://github.com/CongressionalInsights/open-math-agents/blob/ee903006c4095a9b3cc24471d9766e70ba99f49b/research/matching-core/SeedClosure.md)

The nine vectors of *any* proper grid lie in the rational span of four of them. The first two rows and first two columns determine the remaining entries by the zero-sum equations of each row and column. When six marks are known, at most three are missing. Regard the missing cells as edges of the row–column bipartite graph. They form a forest because a cycle needs at least four edges. A leaf gives a line with just one missing mark, obtained as the negative sum of its other two; repeat. This proves that the rational span of the first grid contains every mark in its six-overlap component. In fact, the same directed propagation obstruction holds whenever the missing cells form a forest, even for some overlaps of just four marks. Checking all position subsets gives respectively 81, 117, 84 and 36 generating subsets at sizes 4,5,6 and 7. A rational subspace of dimension at most four meets D in at most q⁴ vectors, by injection into four of the coordinate positions (or fewer). Thus the component has at most q⁴ marks in each role, and at most q⁸ original carriers by first–second pair uniqueness. In the exact r=12 test, one grid spans the first four coordinate directions; translating its three role classes by e₅, e₆ and −e₅−e₆ gives a second grid outside its entire local component. Their four cubic generators nevertheless have rank three. [Lean four-seed bound](PencilLinks.lean) · [Lean finite peeling step](GridCore.lean)

## Detecting the cubic across different overlap components

A positive density of algebraic links between original grid pencils **does** suffice. Select M distinct grid pencils and give each a *different* original representative carrier from its grid. Join two whenever their four generators have rank three. If their average degree is d, then some cubic contains all the designated marks of at least
$$
                 d^3/M^2-N-3
$$
different representative carriers. Thus M=Ω(N²) and a positive fraction of linked pairs force a single geometrically irreducible cubic supporting Ω(N²) distinct original triples for fixed cap and large N. [Proof and converse](PencilDensity.md)

For **Green 69**, this is sufficient for the requested linear mark count. A cover by a subcritical number of certified irreducible cubics is also sufficient by the previous cover estimate. For **Erdős 101**, the target is instead an upper bound o(N²) for all four-point lines with no five collinear. The three-mark linkage result supplies neither unconditional cubic support for three chosen marks on those lines nor the required unconditional fourth-mark bound. The upstream chart remains a staged child.

The open step is to force enough rank-three links on quadratically many *distinct representative original lines*, or otherwise produce the required global cover from bare density. The high-dimensional example rules out counting small marked overlaps as a general way to do this. The asymptotic theorems and geometric pencil arguments here are paper proofs. Lean verifies the indicated linear-algebra and finite-grid lemmas, and the coordinate experiments use exact arithmetic.

## Testing two marks on each original line

For Green 69, a family of anchor pairs can capture a positive fraction of all marks even when the third mark on each tested line is left unchecked. The proof gives an explicit loss per anchor pair. The Pascal example realizes the conic case with two pencils sharing no cubic. [Two-mark theorem and controls](PairFibers.md) · [Lean verification and upstream target map](Verification.md)

## Three skew anchors

A triple in a common projective three-space gives a nonzero sextic through the transversal marks. Its two rulings account for at most 180 times the number of marks in distinct original grid lines. [Proof, cubic-capture criterion and exact Pappus control](SkewRuling.md)

## Combining sextic witnesses

At cap four, a sublinear number of sextics supports only a subquadratic number of complete original four-mark lines. For Green 69 the unresolved contribution comes from triples on three distinct conics with many possible completions of the same conic pair. Shared anchor pencils give a separate compression theorem. [Proofs and counting obstruction](LocusCompression.md)

## Starting with the original four-mark lines

Fixed quadratic density forces repeated marked rectangles even after removing the lines that use two points on a rich curve. A real cap-four construction reaches the nearly quadratic scale with every four-line in a proper grid and no external double visibility. [Proof, sharp-scale obstruction and conic pinning](CarrierWitness.md)

The other two marks of the same four-point lines can both be reconstructed from occupied cells with a shared first pivot and rich companion joins. A real planar construction tests synchronization of the second pivot. The same note gives a conditional cubic-capture bound for two fixed cubic pencils with one shared projective value. [Proofs and controls](OccupiedCells.md)

Starting directly from either root's density hypothesis, a quadratic subfamily is generated in constant depth by $O(N^{1/3+\varepsilon})$ original marks. This uses a second-moment estimate for trees of actual rich lines. The split-pivot test also gives real degree-preserving padding and a positive-density abstract obstruction with linear-sized lists. [Small generating sets](WitnessTrees.md) · [Split-pivot tests](SplitPivotTest.md)

A real cap-four family with nearly quadratic line count achieves the optimal two-round seed exponent $1/4$ and has no positive fraction of marks on a bounded-degree curve. At fixed density, a quadratic family must force nonidentity polynomial relations on its seed coordinates; generic seeds give a power saving. [Construction and checked coordinates](TwoRoundLayers.md) · [Generic bound and exact one-round restriction](SeedDependence.md)

Disjoint original seed pools can recover the same positive-minimum-degree core and each other's seeds. Their exact point agreements can survive the loss of a nearly quadratic family of target lines. Testing the joins of the original mates gives a quantitative rank bound at the actual coordinates and many separate carrier tests with the same pins. [Disjoint recovery and rank](DisjointPools.md) · [Real deformation and sharp seed size](RedundantLayers.md)

For Green 69, disjoint optimal-size pools can recover every mark at fixed positive density while an independent translation of the three parameter classes destroys two-thirds of the original triple lines. [Fixed-density construction](CubicPools.md)

## Motions of the full original-line system

A dense bounded-cap family retains almost all its lines in a subfamily where the number of failed linearized incidences, counted by line, controls the fewest point velocities needed for correction. A single connecting line shows why the choice of subfamily matters. Exact Jacobians distinguish intact and translated cubic classes. A small augmentation makes cross-ratios detect every nonprojective flex while extending every old incidence motion. [Repair bound and obstruction](MotionRepair.md) · [Full matrices, periods and augmentation](FullLineMotions.md)

## Beyond infinitesimal repair on an expanding block

Fixed density yields a large block with both cut expansion and point-edit repair. At nearly quadratic growth there are expanding cap-three and cap-four examples where *every* bounded-degree equation beyond collinearity misses all but a vanishing fraction of the original carrier tuples. This holds with charts chosen after seeing the data and with short constructions inside the repaired block. [Whole-carrier cuts](ExpandingBlocks.md) · [Construction and algebraic proof](ExpandingCharts.md)

## Two independent witnesses for the same original mark

Density supplies two separately anchored witnesses on the same original carrier. Their private parameters allow the last point to move. Imposing two projective calibrations using different observed mates serves at most twice the three-halves power of the mark count. A separate point–line duality argument characterizes finite-valued rules of sublinear degree that predict original marks on quadratically many carriers. [Witness extraction and compatibility bound](IndependentWitnesses.md) · [Dual incidence theorem and Green 69 formulation](CarrierSelectors.md)

## Local Taylor forms and a generic pole

At a rich dual vertex the first nonzero Taylor form gives exactly the incident marked positions. The raw normalized trace has linear dual degree, even after global cancellation. A different rational fit at a single generic pole forces a common degree-\(j\) plane curve through all assigned marks once its number of fitted lines exceeds the explicit degree budget. This includes a two-mark test on the same original four-line. [Exact jet degree](LocalTaylorForms.md) · [Resultant and incidence theorem](GenericPoleTrace.md)

## Paired realizations of the same incidences

A polynomial graph through assigned marks cancels all required poles. On every dense subfamily of an explicit cubic configuration, the numerator for this denominator still requires degree proportional to the mark count. For two realizations of a line arrangement, four shared labels per carrier instead force a low-degree algebraic correspondence to be projective above an explicit count. Three shared labels allow a quadratic map at fixed positive density. A nonprojective rational transfer of sublinear degree on quadratically many triples would imply Green's cubic conclusion for that configuration. [Denominator and subfamily test](DenominatorTrial.md) · [Paired-line proof and sharp example](PairedCarriers.md)

## Sweep order at two rich crossings

Three reciprocal comparisons between two pencils of straight wires cannot form a cycle after explicit sweep-order sign corrections. Six genuine fourfold crossings on sixteen wires exhibit this distinction: exactly the same incidence list admits a different allowable sweep order that straight lines cannot realize. Abstract sequences with no fivefold vertex and quadratically many fourfold reversals can violate the rule on quadratically many small templates. A second dense construction fails even with free event order: dual Pappus forces a fifth original wire at an occupied fourfold vertex. Positive density in a straight arrangement supplies many pairs of pencils with at least one comparison on true fourfold crossings. A probabilistic construction shows that positive density and pair uniqueness by themselves cannot force all three original joining wires. [Order theorem, construction and density count](SweepOrder.md) · [Exact check](check_sweep_order.py)
