# Shared endpoints with increasingly many four-point shapes

The starting point is the lattice-shell construction of Solymosi and Stojaković and the fixed-shape tagged versions in notes #319654 and #319808. The change is to give **each direction of a binary cube its own shape and the same endpoint pool**. This permits exact classification of all the four-point lines before pruning. A separate product with three-valued coordinates introduces common marked pencils without adding too many lines of any shape. The slow-coordinate interpolation argument used for curve avoidance is from earlier fork work. [Solymosi and Stojaković](https://doi.org/10.1007/s00454-013-9526-9) · [Fixed-shape construction](../formal-r7/PrescribedShapes.md) · [Earlier projection bound](../../research/erdos101/curve-extraction/CurveAvoidance.md) · [Earlier closed-pencil construction](../../research/erdos101/closed-pencils/README.md)

## One distance graph in every direction

Take $k\to\infty$, $M=2^k$. In $\{0,\dots,M-1\}^k$ choose a squared norm $R$ with a fiber $U$ of size $u\ge M^k/(kM^2+1)$. Choose a positive squared distance $J$ realized by $e\ge u(u-1)/(kM^2)$ **ordered** pairs of $U$. Write $d_J(p)$ for the number of partners of $p$.

For every binary vertex $b\in\{0,1\}^k$, place every $(b,p)$ with $p\in U$. For a cube edge varying its $i$th coordinate from zero to one, $1\le i\le k$, and an ordered distance pair $(p,q)$, mark the affine interpolants at parameter values
$$
 0,\quad 1,\quad t_i=i+1,\quad t_i+1 .
$$
This means that only the $i$th cube coordinate varies and equals the parameter $s$; the last $k$ coordinates are $(1-s)p+s q$. Let $P_0$ be the union, with repeated points counted once. All fiber vectors at a given base position lie on a single sphere. At a binary position this is the sphere of squared radius $R$. At a nonbinary position the exceptional coordinate and its parameter are uniquely determined, and
$$
 \|(1-s)p+s q\|^2=R-s(1-s)J.
$$

Every line projecting to one base position meets its sphere in at most two points. On a line with nonconstant base projection, any varying coordinate is injective along the line. It therefore supplies at most four parameter values. If a line has four points and two different varying base coordinates, its four values in the two coordinates must be related by an affine bijection between $\{0,1,t_i,t_i+1\}$ and $\{0,1,t_j,t_j+1\}$. An increasing bijection matches the sorted lists in order, hence has slope one and intercept zero. A decreasing one matches them in reverse and has slope minus one, as one sees from the unit end gaps. Both force $t_i=t_j$, impossible. Thus a four-point line varies in just one base coordinate. The other base coordinates must be binary, because two nonbinary coordinates never occur together. The marks at parameters zero and one then determine $p,q\in U$. The squared norm at $t_i\notin\{0,1\}$ forces their squared distance to equal $J$.

Consequently the family just constructed is **exactly** the set of all four-point lines, with no five collinear. Its size is
$$
 L_0=k2^{k-1}e.
$$
Distinct ordered pairs or base edges give distinct carriers, recovered from the two binary endpoints. Each direction contributes $L_0/k$ lines. In the order $(0,1,t,t+1)$ the ratio of #68260 is $-1/(t^2-1)$. It lies strictly between $-1$ and zero; its reciprocal is at most $-1$, and its other four projective order values are positive. Thus different directions have different six-value orbits. Every mark $(b,p)$ at a binary position has exactly $d_J(p)$ incident carriers from **each** direction. This last statement is a common-endpoint assertion. [Lean shell identity, distance recovery and alphabet rigidity](PencilCoordinates.lean)

## A minimum-degree core with many shapes at the same marks

Writing $n_0=|P_0|$, there are at most $O(k2^k)$ base positions and at most $(CkM)^k$ possible last-coordinate vectors per position, for an absolute $C$. Their coordinates are integers of size $O(kM)$. Together with the shell lower bounds this gives
$$
 \log n_0=k^2\log 2+O(k\log k),\qquad
 \log L_0=2k^2\log 2+O(k\log k).
$$
Repeatedly delete any point with fewer than $L_0/(2n_0)$ *currently surviving* carriers, deleting its incident carriers. At most $L_0/2$ lines are lost. Call the resulting set $P$, with size $n_1$ and $L_1\ge L_0/2$ remaining carriers. They are exactly its four-point lines since deleting points cannot create one in a no-five set. Each direction still accounts for at most $L_0/k$ lines. Every remaining point has degree at least $L_0/(2n_0)$. The pair bound gives $n_1\ge\sqrt{L_1}$, so $\log n_1=k^2\log 2+O(k\log k)$.

Call a surviving binary mark poor if it now participates in fewer than $k/8$ directions. Its remaining degree is at most $(k/8)d_J(p)$, because pruning cannot increase a degree in a given direction. Sum this bound over the original binary marks. Their total original degree is $2L_0$, so at most $L_0/4$ surviving lines have any poor binary endpoint. At least $L_0/4$ lines still have **both** binary endpoints incident to at least $k/8$ distinct shape orbits. This remains true for every copy below.

## Saturated pencils and four-rich anchor sides

Put $P\times\{0,1,2\}^k$ in affine space, then take its projective completion. At infinity in the **new tag directions** adjoin the projective points represented by
$$
 e_i\quad(1\le i\le k),\qquad e_i+e_j,\ e_i-e_j\quad(1\le i<j\le k).
$$
There are $k^2$ such points. Every line at infinity contains at most four of them. On a two-dimensional vector span of these directions choose two original coordinate entries whose restriction has rank two. The projection of every nonzero representative on the span is nonzero and its entries are in $\{0,1,-1\}$. Up to scaling there are only four possible nonzero projective pairs. In particular every pair of coordinate anchors has exactly four ideal marks on its side. Any three coordinate anchors are linearly independent.

For finite lines avoiding the ideal marks, any varying tag permits at most three marks. With fixed tags the exact four-point lines are the $3^k L_1$ copied carriers. A finite line through an added ideal mark varies only in the tag coordinates. It has at most three finite marks and therefore still obeys no-five. Through each coordinate anchor there are exactly $3^{k-1} n_1$ three-mark fibers and through each diagonal anchor $3^{k-2}n_1$. For a diagonal direction the relevant $3\times3$ coordinate square has exactly one length-three diagonal of that slope. The other ideal-only rich lines number $O(k^4)$ by pair counting. All the noncopied four-point lines together number $O(k^2 3^k n_1+k^4)=o(3^k L_1/k)$. This bound applies even if all those lines have a single shape.

Each coordinate anchor links to every finite mark by a four-point line. Every copied carrier avoids all anchors. Hence the **same** $k$ anchors simultaneously link to all four marks of every copied carrier, and their pairwise sides are four-rich. Since $k\ge4$ eventually, one can use any four of them as the projective frame. This incidence system has no private degree-one witnesses. All finite marks inherit the core degree, and all added ideal marks have the degrees just counted.

## Projection, curve occupancy and the four canonical directions

Apply a generic real projective linear projection of this finite configuration to the plane. One can require simultaneously that all marked points have finite, distinct images and each independent homogeneous triple remains independent. Each exclusion is proper: an independent list of at most three source representatives can be sent to independent images. Distinct four-point lines therefore remain distinct and there are no new ones. On a line with two distinct images the map restricts to a projectivity, preserving its cross-ratios. A generic affine projection alone would leave the ideal anchors on the line at infinity; using a projective projection here is essential.

Add the following finite determinant conditions to the same projection. For each $1\le d\le k$, put $b_d=\binom{d+2}{2}$. For each affinely independent $b_d$-tuple of the finite source marks require its images to impose independent conditions on plane polynomials of degree at most $d$. For each such tuple the cleared evaluation determinant is a nonzero polynomial in the projection matrix entries, since an affine specialization can send that tuple to the unisolvent triangular interpolation grid for degree $d$. It need not satisfy the *other* exclusions in that specialization. The finite list of nonvanishing conditions can be met simultaneously, even over the rationals.

The preimage in the finite source of the marks on any degree-$d$ curve then has affine dimension at most $b_d-2$. Every source coordinate takes at most $q=CkM$ different values. Projection onto suitably chosen coordinate entries is injective on a flat of dimension $r$, giving at most $q^r$ source marks there. Including all ideal marks costs another $k^2$. This proves the uniform occupancy bound $q^{b_d-2}+k^2$. [Detailed interpolation argument](../../research/erdos101/curve-extraction/CurveAvoidance.md)

Finally take the product of this finite plane set $S$ with the square $\{0,1,2\}^2$, and send $(z,w)$ to $A z+w$ for a generic real invertible $2\times2$ matrix $A$. This last step supplies the four parallel directions required by #68260. To see explicitly that it preserves all noncollinear triples, write two differences as $(u,s),(v,t)$. Their image determinant is
$$
 \det(A)\det(u,v)+\det(Au,t)+\det(s,Av)+\det(s,t).
$$
If either outer determinant is nonzero, the polynomial is nonzero by its degree-two or constant part. Otherwise both pairs are dependent. If $u\ne0$, write $v=\lambda u$; the mixed term is $\det(Au,t-\lambda s)$. Its vanishing for all $A$ would force $t=\lambda s$, contrary to source independence. Interchange the differences if needed. If $u=v=0$, independence gives $\det(s,t)\ne0$. Distinctness also survives generically. Require each of the four linear functionals $x,y,x+y,y-x$ to separate the images $Az$ of distinct old points; each exclusion is a nonzero linear condition on $A$.

All four-point lines now lie entirely in individual square-tag copies since varying a square coordinate allows at most three points. Old rich lines in every copy are oblique for all four functionals. Each $3\times3$ square contributes a triple fiber for each functional; using the same central level relative to $Az$ for every square gives $|S|$ distinct levels per functional. Each of the nine sheets is an invertible affine copy of $S$, so the uniform curve occupancy bound is multiplied by at most nine.

The resulting $N=9(3^k n_1+k^2)$ marks have $9(3^k L_1+O(k^2 3^k n_1+k^4))$ four-point lines. Thus $k=\Theta(\sqrt{\log N})$, the count is at least $N^2\exp[-O(\sqrt{\log N}\log\log N)]$, and its density tends to zero (already $L_1\le n_1^2$ and there are $3^k$ copies). The maximum orbit share is $O(1/k)$. Fixing one square sheet preserves an asymptotic $1/9$ fraction of all carriers on which all $k$ coordinate anchors in that sheet work. Every point has degree at least $N\exp[-O(\sqrt{\log N}\log\log N)]$. The four frame-projection hypotheses hold at constant scale. The minimum-degree and carrier-density hypotheses hold at the stated subpower scale.

For fixed $d$ the complete curve bound is $9(q^{b_d-2}+k^2)=N^{o_d(1)}$. Hence $N^{1-\epsilon}$ bounded-degree curves contain $o(N)$ marks and meet $o(L)$ carriers **at a marked point**, since one mark lies on at most $(N-1)/3$ four-point lines and $L=N^{2-o(1)}$. Intersection at arbitrary unmarked points is immaterial here. This gives an obstruction with genuine pencil-fiber reuse, a common frame, and increasingly many cross-ratios. It does not reach $\delta N^2$ lines for a fixed $\delta>0$.
