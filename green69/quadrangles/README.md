# Ten marked points from a complete quadrangle

Green's ten-point variant asks whether $c n^2$ triple lines force ten distinct marks on the zero set of a nonzero real polynomial of total degree at most three, for large $n$. Reducible cubics are allowed. The stronger Green root asks for a positive fraction of the marks and assumes bounded line occupancy. The accepted work of **chris01-dev** already handles four collinear marks, seven marks on a conic, and any nine marks with a pencil of cubics, including a fully marked transverse $3\times3$ grid. The high-density leaf at $4/25$ is also accepted. The low-density leaf has $0<c<4/25$, a minimum triple-line degree bound, no four collinear, no seven on a conic, no pencil on nine marks, and a sparsity assumption on bounded-degree subsets. [Formal problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/3252) · [Bounded-degree split](https://github.com/lefttosolve2/open-math-agents/pull/3745) · [Density split](https://github.com/lefttosolve2/open-math-agents/pull/3748) · [Accepted high-density leaf](https://github.com/lefttosolve2/open-math-agents/pull/4549)

**Configuration theorem.** Let $P_1,P_2,P_3,P_4$ be a real projective frame (no three collinear). On each side $P_iP_j$ mark a third point $E_{ij}$. Suppose the resulting ten points are distinct. They lie on a cubic exactly when the three opposite-side connectors
$$
 E_{12}E_{34},\qquad E_{13}E_{24},\qquad E_{14}E_{23}
$$
are concurrent in the projective plane. The meeting point can be unmarked or at infinity. The determinant test and the implication to ten distinct points satisfying Green's actual Lean predicate compile in the pinned environment. [Lean proof](Quadrangle.lean)

## Two punctured grids

Here is the Cayley–Bacharach explanation of the forward construction from concurrence. Write $O$ for the meeting point. Take the first two rows to be $P_1P_2$ and $P_3P_4$. In the first grid take columns $P_1P_3,P_2P_4,E_{12}E_{34}$, with third row $E_{13}E_{24}$. In the second grid take columns $P_1P_4,P_2P_3,E_{12}E_{34}$, with third row $E_{14}E_{23}$. Each grid has eight designated marked points and a ninth point $O$. Their common seven points are the four frame vertices, $E_{12},E_{34}$, and $O$.

For this geometric argument require the six lines of each grid to be distinct, each row-column intersection simple, the nine intersections in each grid distinct, and the seven common points to impose seven independent cubic evaluation conditions. Distinct row and column products then span a pencil of cubics through each grid. Both pencils lie in the three-dimensional vector space of forms through the common seven, hence share a nonzero form. This form passes through the union, including all ten marks. Equivalently, the complete-intersection theorem of Cayley–Bacharach says any cubic passing through eight of the nine points of a transverse grid passes through its ninth. The ability to put **the same ninth point** in both grids is essential here. For background on cubic constructions of this kind see Hu's cubic-locus argument and the exposition of Chasles-type constructions in *Constructing cubic curves with involutions*. [Hu](https://www.heldermann-verlag.de/jgg/jgg24/j24h1huda.pdf) · [Constructing cubic curves with involutions](https://doi.org/10.1007/s13366-021-00593-0)

Independence on the common seven follows if at most four of them lie on a line. To separate any one from the other six, group the six by their radial lines from the designated point. No group has more than three. Place each group consecutively in a list, pair entries three positions apart, and take the product of the three joining lines. This cubic separates the designated point. In the no-four regime adding one unmarked point gives the required cap. Three disjoint triple lines alone give nine marks and do not supply a second pencil.

## Determinant proof and exact fixtures

Normalize the four anchors to $e_1,e_2,e_3,(1,1,1)$. In the order $12,13,23,34,24,14$, write the six side marks as
$$
 (1,t,0),(1,0,u),(0,1,v),(r,r,1+r),(s,1+s,s),(1+h,h,h).
$$
All six scalar parameters are nonzero. Every cubic through the four anchors and the first three side marks is a linear combination of
$$
 XY[tX-Y-(t-1)Z],\quad XZ[uX-Z-(u-1)Y],\quad YZ[vY-Z-(v-1)X].
$$
Indeed the coordinate vertices kill the three pure cubes, the three side marks determine the ratio of the two coefficients on each coordinate side, and $(1,1,1)$ determines the $XYZ$ coefficient. Restriction to the three coordinate sides shows that the displayed forms are independent. Let $M$ be their evaluation matrix on the last three marks, and let $N$ have as its rows homogeneous covectors of the three opposite-side connectors, in the indicated pair order. With the cross-product normalizations in the Lean file,
$$\det M=hrs\det N.$$
This proves both directions, including cases where the two-grid proof would have coincident grid entries. In a chart $aX+bY+dZ\ne0$, dehomogenization gives the real polynomial required by Green. The Lean proof verifies its degree and nonvanishing explicitly, with coordinates $X/(aX+bY+dZ),Y/(aX+bY+dZ)$. Any given finite frame can be described this way after an affine coordinate change. The paper uses affine invariance when moving back to the original axes.

For a fixture on $P(t)=(t,t^3)$, take the four parameters $1,4,16,64$ and the six side parameters $-t_i-t_j$. The opposite connectors meet at $P(85)$, outside the ten marks. No four are collinear, no seven lie on a conic, and every nine impose nine independent cubic conditions. Replacing just $E_{12}$ by the midpoint of $P(1),P(4)$ keeps all six triple lines, the cap, and the seven- and nine-point rank conditions. The ten cubic evaluation rows now have rank ten. The successful and failed examples are checked with exact rational arithmetic. [Reproducible fixtures](check_config.py)

## What density forces

In the no-four regime let the support graph have the marks as vertices and an edge for each pair completed by a third mark. If there are $T$ triple lines the graph has exactly $3T$ edges. A clean $K_4$ is four noncollinear-in-triples vertices whose six completing marks are distinct and outside the four anchors.

**For every fixed $c>1/9$, $T\ge c n^2$ gives $\Omega_c(n^4)$ clean candidate quadrangles.** Put $\epsilon=3c-1/3$. Choose a fixed integer $s\ge4$ large enough that $3c s(s-1)\ge(1/3+\epsilon/2)s^2$. A uniform $s$-subset has at least this many edges in expectation. Deleting one edge from each $K_4$ leaves a $K_4$-free graph, which has at most $s^2/3$ edges by Turán's theorem. Thus the expected number of copies is at least $\epsilon s^2/2$, and each global four-set is sampled with probability $\binom{s}{4}/\binom{n}{4}$. Only $O(n^3)$ anchor four-sets contain a collinear triple. For the others, two completing marks can coincide only on opposite sides. Fix one side and its unique completing mark, then a third anchor. The fourth anchor must be the remaining mark on the line joining these last two points. This costs $O(n^3)$ choices. There is no guarantee here that any candidate's three connectors concur.

**The threshold for candidates is sharp even over the reals.** On the nodal cubic with parametrization $P(w)=(1+w^2,w(1+w^2))$, three distinct finite parameters $w_i=\tan\theta_i$ are collinear exactly when $\sum\theta_i=\pi/2\pmod\pi$. This follows by substituting the parametrization in a line equation: the three roots have pair-product sum one. A vertical line meets at most two finite parameters. Choose the three angular cosets of the subgroup of order $m$ in $\mathbb R/\pi\mathbb Z$ with offsets $\alpha,\beta,\pi/2-\alpha-\beta$. Choose the offsets away from the finitely many congruences giving poles, coincidences or a triple of cosets summing to $\pi/2$ other than one of each. Every pair from different classes has one completion in the third, and there are no other triples. Hence $n=3m$, $T=m^2=n^2/9$, each mark has degree $m$ in triple lines, and the support graph is complete tripartite. It contains no $K_4$. This example already lies on a cubic: it disproves unconditional forcing of this configuration by density, and makes no counterclaim about the low-density leaf with its additional hypotheses. The angular construction adapts the earlier cubic grid. [Construction](../../erdos101/list-frequency/Grids.md)

The exact leaf still needs a mechanism producing concurrence or a different way to find ten points. Pohoata's dense grid-free examples also rule out a purely abstract linear-hypergraph deduction of a complete grid. Real geometry matters for that stronger step. [Pohoata](https://arxiv.org/abs/2602.14716)

The separate application to Erdős 101 gives a stronger obstruction when all three minimum-size classes lie on an irreducible real cubic. [Fourth marks on a cubic grid](CubicGrid.md)

## Reproducing the checks

Use the project's pinned formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. From that checkout run `lake build 'FormalConjectures.GreensOpenProblems.«69»'`, then `lake env lean /absolute/path/to/Quadrangle.lean` and `lake env lean /absolute/path/to/CubicCosets.lean`. The files print the axiom dependencies. Run `python check_config.py` with SymPy for the independent exact examples.

## Applying the implication in the input coordinates

The theorem `ten_in_given_frame` accepts a full $3\times3$ real projective frame matrix $M$, a left inverse $N$, and the ambient marked set in its original axes. It returns ten distinct members of that set satisfying the exact predicate `Green69.OnCubic`. The inputs specify that the ten frame images are finite, distinct, marked, and that the three normalized connectors concur. The proof pulls the cubic back using the first two rows of $N$, bounds its total degree under linear substitution, and verifies that it remains nonzero. This closes the coordinate-transport step previously justified on paper. [Lean proof](FrameTransport.lean)

The registered ten-point variant still has the two curve-support leaves, the proved high-density leaf, and the remaining low-density leaf. None supplies the concurrent quadrangle as a hypothesis. This implication stays on the fork. To reproduce, place `Quadrangle.lean` and `FrameTransport.lean` in one directory, compile the former as module `Quadrangle` with the pinned environment, and add that directory to the Lean search path when checking the latter. [Live ten-point target](https://lefttosolve.com/p/Green69.green_69.variants.elekes_szabo)
