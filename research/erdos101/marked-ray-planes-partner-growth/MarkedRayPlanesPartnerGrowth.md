# Which grids see a third point, and how many four-point lines can share partners?

**Green #69.** A positive density of collinear triples can coexist with a specified family of linearly many grids that sees only $O(n)$ successful grid–point pairs out of order $n^2$ candidates. Both endpoints of every primary pair belong to the same rich cubic. The family sits inside a dense table of actual collinear triples, and its primary pairs all have linear degree there. The calculation also gives an inverse result. Frequent hits force a positive fraction of the grids' original mate points onto a cubic that can be written down from a line in three-dimensional parameter space. The original problem still asks whether some cubic always captures a positive fraction of the marks. [Original Green discussion](https://lefttosolve.com/p/Green69.green_69) · [Preceding specified-line test](../grid-incidences-reciprocal-partners/GridIncidencesReciprocalPartners.md#1-a-cubic-determined-by-two-observed-incidences)

**Erdős #101.** For every $r,s$ there is a rational configuration in which $r$ four-point lines share $s$ partners. Every one of the twelve tests succeeds in each direction on every pairing, and the resulting points on each line are all distinct. The construction has only linearly many four-point lines in its number of marks. Positive quadratic density would impose a different scale of reuse. A growing set of partners would work across $n^{2-o(1)}$ genuine bases, including a rectangle of bases that reuse the very same connector lines and their marked points. [Original Erdős discussion](https://www.erdosproblems.com/forum/thread/101) · [Preceding reciprocal pair theorem](../grid-incidences-reciprocal-partners/GridIncidencesReciprocalPartners.md#2-a-pair-of-genuine-carriers-that-witness-each-other)

## 1. An observed pair determines a plane

Use the real projective coordinates of the preceding grid construction, with $A=[1:0:0]$, $B=[0:1:0]$, $A'=[0:1:1]$, $B'=[1:0:1]$ and $O=[0:0:1]$. The $m$ grids share these five marks and have distinct oriented third pairs $(Z,Z')$ in a matching. For each grid, $U=BZ'\cap B'Z$ and $V=AZ'\cap A'Z$ are original marks. Its two split cubics are $F=x(z-ay)(x-z+by)$ and $G=y(z-cx)(y-z+dx)$. The four nonconstant line parameters are $a=z'/y'$, $c=z'/x'$, $b=(z-x)/y$, $d=(z-y)/x$ at $Z=[x:y:z]$, $Z'=[x':y':z']$. Assume proper nine-point grids and line cap $K$. [Grid coordinates](../pinned-grids-carrier-spectra/PinnedGridsCarrierSpectra.md#1-the-five-fixed-marks-and-their-two-surfaces-of-split-cubics)

For an original point $P$ outside the nine marks, its unique member of the pencil passes through a third original mark $W\in A'P$ precisely when $F(P)G(W)=G(P)F(W)$, with $W\ne A',P$. Put
$$
       (c,v,h)=(c,ab,-abc+ac-a+bc).
$$
These three numbers describe the grid for the present test. In the chart $x=1$, write the points on a line through $A'$ as $P=[1:t:t+u]$, $W=[1:w:w+u]$. Discard $u=0,1$, the line $x=0$, and the rays through any original mark on $y=0$. This costs $O(K^2)$ possible targets per grid. Also discard the line $A'Z$ for that grid, costing at most $K$. The remaining pairs have $tw\ne0$. Substitution into the previous ray equation gives exactly
$$
 (-tw-u(1-u))c+utw\,v+tw\,h+(1-u)(t+u)(w+u)=0.                 \tag{1}
$$
Indeed its left side is $w[c(1-t-u)+vtu+ht]-(w+u)(c-t-u)(1-u)$. The preceding factorization removes only nonzero factors under the stated exclusions. [Factorization at an observed third point](../grid-incidences-reciprocal-partners/GridIncidencesReciprocalPartners.md#1-a-cubic-determined-by-two-observed-incidences)

Distinct unordered observed pairs give distinct planes in $(c,v,h)$. Divide (1) by $tw$ so the coefficient of $h$ is one. The coefficient of $v$ gives $u$. The coefficient of $c$ then gives $tw$, since $u(1-u)\ne0$. The constant term gives $t+w$. The sum and product recover the unordered pair of roots. This injectivity uses the actual line through $A'$ as well as both marks.

Let $N$ be the number of these planes, so $N\le (K-2)n/2$, by counting pairs on the lines through $A'$. Write $J$ for the largest number of grid parameters on any one line, counting multiplicity, and $I$ for their incidences with the $N$ planes. The number of successful ordered grid–target pairs is at most $2I+O(K^2m)$. An elementary three-point count gives
$$
                   I\le 2JN+4^{1/3}mN^{2/3}.                   \tag{2}
$$
A plane carrying $k>2J$ indices contains at least $k(k-J)^2\ge k^3/4$ ordered triples of noncollinear parameter points. After choosing the first point, discard its copies. After the second, discard the line they span. Such a triple determines its unique plane. Summing $k^3/4$ over these planes gives at most $m^3$, and Hölder bounds their contribution to $I$. The other planes contribute at most $2JN$.

In particular, if $m\asymp n$ and there are $\alpha mn$ hits for fixed $\alpha>0$, one line carries $\Omega_{\alpha,K}(m)$ anchors. A line with $c$ constant has at most $K$ anchors because the distinct $Z'$ on the ray $z'=cx'$ are original marks. Thus the rich line can be written $v=pc+q$, $h=rc+s$. Substitution gives
$$
             (c-1)a^2-[pc^2+(q+r)c+s]a+c(pc+q)=0.
$$
Every original mate $Z'=[x:y:z]$ on that parameter line therefore lies on the explicit cubic
$$
 xz(z-x)-[pz^2+(q+r)xz+sx^2]y+(pz+qx)y^2=0.                 \tag{3}
$$
The polynomial takes value $2$ at $[1:0:2]$. Thus (2) identifies concentration among the anchors themselves and recovers a curve through their mates.

## 2. A dense table with a specified family that has few hits

Write $C(t)=[t:t^3:1]$. Three distinct finite parameters give collinear marks exactly when their sum is zero, by the Vandermonde determinant. Take all integer parameters $|t|\le 200M+10$ for a large integer $M$. A positive fraction of all ordered pairs have a third mark on their line. For example, distinct positive parameters at most $100M$ have the negative of their sum in the set. Each individual cusp mark also lies on $\Omega(M)$ such lines, by varying the other parameter in the interval while keeping the negative sum inside it.

Take the fixed marks $A,A',B,B',O$ at parameters $1,2,4,5,-6$ and the mate $O'$ at $-5$. For $t=10j$ with $M\le j<2M$, put $Z=C(t)$, $Z'=C(t+2)$, add $U=BZ'\cap B'Z$ and $V=AZ'\cap A'Z$, and pair them with $U'=C(-4-t)$ and $V'=C(-1-t)$. This gives all three actual mixed triples of every defining record. For example, $A',Z,V$ and $A,Z',V$ are collinear by construction, and $A,Z,V'$ are collinear by their parameter sum. The specified line $A'Z$ even has the additional cusp mark $C(-2-t)$.

The two intersecting lines defining $U$ have disjoint cusp triples with parameter sets $\{4,t+2,-6-t\}$ and $\{5,t,-5-t\}$. Thus $U$ lies off the cusp. The same reasoning applies to $V$. The $U$ marks are distinct because the rays $BC(t+2)$ are distinct at positive $t$, and the $V$ marks are distinct for the same reason at $A$. A coincidence $U(t)=V(t)$ would force $U=Z'$, contrary to the disjoint triples. Across different parameters each $U$ can equal at most one $V$ and conversely. Deleting neighbors greedily in this graph of maximum degree two retains at least $M/3$ indices with all these marks distinct. The cusp endpoints of all the pairs are distinct by their intervals and residues.

For exact line-cap and incidence bounds, a projective change taking the fixed marks into the coordinates of Section 1 sends $C(t)$ to
$$
 \Phi(t)=[160(t-4)(t-2)(t+6):77(t-1)(t-5)(t+6):132(t-1)(t-4)(t+5)].
$$
Each coordinate is a linear combination of $1,t,t^3$. The images of $A,B,O$ are the coordinate vertices, giving an invertible change of coordinates. Use the displayed unscaled polynomials for $\Phi$. The homogeneous coordinates of $U(t)$ and $V(t)$ obtained by crossing their two line vectors have degree at most six. Neither image is contained in a line. At $t=10,20,30$ their respective three-row determinants are $535,744\bmod 1009$, using $A,B,A',B'$ as the unit representatives specified in Section 1 and the cross products in their defining order. Every line therefore contains at most six $U$ marks and six $V$ marks. Together with the cusp the cap is at most $15$, uniformly in $M$. A rational affine chart can contain the whole finite configuration.

The four homogeneous coordinates $[1:c:v:h]$ are polynomials of degree at most nine after multiplying by $X Y y$, where $(x,y,z)=\Phi(t)$ and $(X,Y,Z)=\Phi(t+2)$. In order these polynomials are
$$
 XYy,\quad ZYy,\quad Z(z-x)X,\quad -Z^2(z-x)+Z^2y-ZXy+Z(z-x)Y.
$$
At $t=10,20,30,40$ their four-row determinant is $804\bmod 1009$. Hence **every plane** contains at most nine of these grid parameters, even before thinning. Equation (1) now bounds the total hits by $18N+O(K^2m)=O(n)$ for the entire original marked set. Both $m$ and $n$ are of order $M$.

The chosen family also fits into a single dense table of three disjoint oriented matchings. Denote $(C(x),C(x+e))$ by $[x,e]$. For each retained $t$ and each $x=10j+1$, $3M\le j<4M$, add the record
$$
                [x,2],\quad [-2-t-x,2],\quad [t,2].
$$
All three mixed triples are collinear by their parameter sums. This supplies $\Omega(M^2)$ genuine records, with $M$ such completions per chosen third pair. To give both fixed pairs linear degree in further cusp records, add
$$
  [1,1],\ [y,1],\ [-2-y,1] \qquad (y=10j,\ 10M\le j<11M),
$$
$$
  [x,1],\ [4,1],\ [-5-x,1] \qquad (x=10j,\ 14M\le j<15M).
$$
The parameter intervals separate the pools of oriented pairs. Inside each interval the common step and the residue modulo ten separate the two endpoints. The mixed lines are distinct. Within an added block each cusp triple recovers the primed role and the parameters by interval and residue. The fixed-pair blocks use different intervals. A line of a defining grid record is determined by its fixed cusp mark and its moving cusp mark, or is one of the three fixed lines. These cannot coincide with any other block's mixed line, since the third cusp point of a secant is uniquely determined by the other two. Any two primary pairs within a record determine the third, by the displayed sums or by its defining grid. The common third-role neighbors of the fixed $A$ and $B$ pairs are exactly the retained $[t,2]$ and the original $[{-6},1]$. This gives the asserted link inside the dense table.

The example has a cubic carrying a linear number of points. It rules out demanding frequent hits in a **prescribed** link on the basis of triple density, link size, table density and the degrees of all its primary pairs. Selecting a favorable link across blocks remains open. In this example the shift changes from $1$ to $2$ between the fixed and moving primaries. With shift $1$ on all three, the two alternative points are the ordinary third points on the same cusp. The original upstream proposals separately isolate cubic capture on a uniform-degree core and high- or low-Reidemeister-energy cases. They treat the capture implications as hypotheses. Our construction tests a choice of link within the geometry they are intended to study. [Upstream uniform-degree reduction, PR 179123](https://github.com/lefttosolve2/open-math-agents/pull/179123) · [Upstream energy reduction, PR 179494](https://github.com/lefttosolve2/open-math-agents/pull/179494) · [Green and Tao on few ordinary lines](https://arxiv.org/abs/1208.4714)

## 3. All reciprocal tests on arbitrary finite banks

Use four disjoint roles and call a line with exactly one original point of each role a carrier. Given carriers $E=(p_0,p_1,p_2,p_3)$ and $F=(q_0,q_1,q_2,q_3)$, choose a base pair $i,j$ on $E$ and a middle role $k$ outside that pair. The lines $p_iq_k,p_jq_k$ must be carriers. Join the role-$j$ point on the first to the role-$i$ point on the second. This chord meets $E$ at the measured point. There are twelve choices on each carrier. [Projective gain identity for this measurement](../pinned-grids-carrier-spectra/PinnedGridsCarrierSpectra.md#5-the-twelve-tests-as-intersections-on-an-actual-carrier)

For every $r,s\ge1$, choose $r$ base and $s$ partner lines in the rational projective plane. Place four rational role marks on each, projectively equivalent in the labeled order to $0,1,2,3$ on a line. Choose each new line through no old mark and its four marks off the finitely many old secants. This leaves exactly the designated triples within the bank lines. For each base–partner pair designate the twelve joining lines $p_iq_k$ for $i\ne k$. All are distinct, and each initially contains exactly its designated endpoints.

Complete each connector to a four-point line with the same labeled cross-ratio $4/3$. Relative to its two fixed endpoint vectors $P,Q$ with roles $i,k$, take the point of each remaining role $h$ to be
$$
        [P+\lambda_{ik}\,(h-i)/(k-h)\,Q].
$$
Use a fresh nonzero rational parameter for every physical connector. The coordinate $(h-i)/(k-h)$ takes the two endpoint roles to zero and infinity. Scaling it preserves the labeled cross-ratio. Each added mark can move along its carrier. It can avoid every prior secant except that carrier and every other designated connector. Two new marks on one connector span that very line. Induction thus gives an open set of parameters with no unintended collinear triples. Equivalently, each excluded coincidence is a proper polynomial condition after denominators are cleared.

Every requested measurement varies nontrivially with either of the two parameters it uses. Hold one mate fixed on the second connector and vary the other on the first. Projection from the fixed mate to the base line is a projectivity because the mate lies on neither the first connector nor the base. On a fixed base, distinct tests use different unordered pairs of connector variables. This also holds when partners change and when the two banks exchange roles. So equality of any two measurements on the same line is a proper condition, by varying a parameter used by just one of them. Any finite forbidden lists prescribed on the banks before filling the connectors can be avoided as well. Finitely many proper polynomial conditions can be avoided simultaneously over the infinite field $\mathbb Q$.

There are exactly $4(r+s)+24rs$ original marks and $r+s+12rs$ four-point lines. Every other secant is ordinary. All $12s$ measurements on each base are distinct, as are all $12r$ on each partner. Thus even the full set of tests in both directions is realizable at every finite bank size. The number of four-point lines in this construction is less than half its number of marks. A positive-density obstruction must use additional incidence restrictions or compare reuse with the ambient number of marks.

## 4. What positive density forces as the banks grow

Fix $\eta>0$ and suppose there are $N\ge\eta n^2$ genuine, four-role carriers on $n$ original marks with cap four. A random four-coloring extracts such a family from any putative positive-density example, after adjusting $\eta$. Fix one role order $i,j,k,l$. Take $L=\lfloor\exp(a(\log n)^{1/5})\rfloor$, with $a>0$ small enough that the preceding base-specific theorem applies to lists of size $2L$. A reciprocal pairing uses $q_k$ on base $p_i,p_j$ and $p_i$ on partner base $q_k,q_l$. The following consequences hold for sufficiently large $n$ and arbitrary initial lists of up to $L$ forbidden points per test. [Previous pair count for independent lists](../grid-incidences-reciprocal-partners/GridIncidencesReciprocalPartners.md#2-a-pair-of-genuine-carriers-that-witness-each-other) · [Upstream bounded-list argument by ubuwaits and yves-pires](https://github.com/CongressionalInsights/open-math-agents/blob/c8d93a62bf017efb3d752f525203db51697daf10/proofs/Erdos101.erdos_101.R2.H2.lean)

1. Some $s=\lfloor\kappa_\eta\log L\rfloor$ disjoint partners work for at least $NL^{-1/4}$ common bases. Every base sees $s$ distinct measured points outside its lists. One can retain at least $\lfloor\sqrt L\rfloor$ mutually disjoint bases that also give pairwise distinct reciprocal points on **every** partner.
2. Among the same $NL^{-1/4}$ or more common bases, for each fixed $0<\epsilon<1$ there is a rectangle with $\Omega_{\eta,\epsilon}((\log n)^{4/5})$ different role-$i$ marks and at least $n^{1-\epsilon}$ different role-$j$ marks. Every pair from the two sets is the base of a genuine carrier working for all $s$ partners. For fixed $p_i$ and partner $F$, all those $p_j$ choices use the **same** carrier $p_iq_k$ and its same two other original marks. They also give the same reciprocal measured point on $F$. Here sharing an endpoint is part of the conclusion.
3. If only the base-side measurements must be distinct from one partner to the next, one can take $s=\lfloor c_{\eta,\epsilon}\log n\rfloor$ disjoint partners and still have at least $n^{2-\epsilon}$ common genuine bases. Every pairing still passes both tests.

To prove these statements, enlarge every list by the $L$ most frequent additional values, counted by distinct middle marks. Any surviving value is then measured by at most $n/(L+1)$ middle marks. Each mark is on at most $n$ carriers, so the number of partner carriers producing any one surviving value at a fixed base, or in the opposite direction at a fixed partner, is at most $U=n^2/(L+1)$. The previous reciprocal pair theorem gives at least $dN^2$ successful ordered pairs of genuinely disjoint carriers for the enlarged lists, with fixed $0<d=d_\eta\le1/2$.

At least $dN/2$ bases have at least $dN/2$ partners. After choosing $j$ partners at such a base, at most $j(U+4n+1)$ are forbidden by repeated measurements, intersecting marked sets or repeated carriers. For $s=O(\log n)$ this is at most $dN/4$ for all $j<s$ when $n$ is large. Counting ordered tuples and dividing by $N^s$ gives one tuple with a common family of at least
$$
                     M_0=(d/2)(d/4)^sN
$$
bases. Every one sees different measurements across the tuple. Choosing $\kappa_\eta$ small gives $M_0\ge NL^{-1/4}$. A maximal family of disjoint bases with distinct reciprocal values on each partner covers this common family by sets of size at most $sU+4n+1$, one per chosen base. Its size is at least $M_0/(sU+4n+1)\ge\sqrt L$ for all large $n$. Taking $s=\lfloor c_{\eta,\epsilon}\log n\rfloor$ in the tuple count directly proves statement 3.

For statement 2 view each common base as its unique pair $(p_i,p_j)$. Pad each side of this bipartite graph to $n$ vertices and write $\mu$ for its edge density, so $\mu\ge\eta L^{-1/4}$. At least $\mu n/2$ vertices on the $j$ side have degree at least $\mu n/2$. For $h\le\mu n/4$, a uniform $h$-tuple of distinct left vertices lies in the neighborhood of each such vertex with probability at least $(\mu/4)^h$. Take $h=\lfloor c_{\eta,\epsilon}\log n/\log L\rfloor$ with the constant sufficiently small. The expected number of common right vertices is at least $(\mu n/2)(\mu/4)^h\ge n^{1-\epsilon}$. The rectangle follows. The common connector and the reciprocal equality follow from the definition of the tests at the original marks.

The rational construction allows large banks by introducing new mates for each connector. The density theorem extracts nearly quadratically many common bases from only $n$ marks and forces repeated use of the same mates across entire rows and columns. An upper bound excluding this simultaneous reuse, or a construction attaining positive quadratic density, would advance the original Erdős question. The results here do not decide that question.

## 5. Checks

The exact checker counts all secants of a 197-mark Green example with 24,498 ordered rich pairs, cap four and eight grids. It finds 101 distinct regular observed planes, 16 plane incidences and eight regular ordered third-mark witnesses after the grid-dependent line exclusion. It also verifies a dense block sample with 97 records on 291 different physical lines. The four-line checker exhausts all secants of a 316-mark configuration with three bases, four partners, 151 four-point lines and 48,864 ordinary lines, and verifies all 288 directed chord identities. The plane determinants and all cross-ratios are computed exactly.

Lean kernel replay covers thirteen supporting declarations, including the plane equation, recovery of the unordered pair, the mate cubic, the cusp determinant and the finite selection bounds. The asymptotic arguments and rational existence construction are proved in the text. [Lean declarations](MarkedRayPlanesPartnerGrowth.lean) · [Exact checker](check_marked_ray_planes_partner_growth.py) · [Verification receipt](marked-ray-planes-partner-growth-verification.json)
