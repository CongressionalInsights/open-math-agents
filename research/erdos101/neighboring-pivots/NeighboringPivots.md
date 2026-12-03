# Comparing fits at two neighboring pivots

Green #69 asks whether a fixed density of pairs admitting a third collinear mark, under a fixed line cap, forces a cubic through a positive fraction of the marks. Erdős #101 asks whether a real set with no five collinear has $o(n^2)$ four-point lines. Both questions remain open. Here a mark means an original point of the finite set. Projective coordinates allow us to use a marked line as the line at infinity. A homogeneous cubic dehomogenizes to a nonzero polynomial of degree at most three in the original affine chart. [Green #69](https://lefttosolve.com/p/Green69.green_69) · [Erdős #101](https://lefttosolve.com/p/Erdos101.erdos_101)

For Green, nine marks distributed over two neighboring pivots determine a unique cubic, including when a pivot is a flex or the cubic is reducible. This gives a way to certify agreement across pivots and convert even a sparse connected set of agreements into a lower bound on the number of marks on one cubic. For Erdős, the two independently fitted plane maps always have a commutator of order four. On the shared line its action has order two and depends on just one separation in suitable coordinates. Every admissible cross-ratio occurs with exactly the same line action. [Previous single-pivot interpolation](../corridor-interpolation/CorridorInterpolation.md)

## 1. A cubic through a baseline and three further spokes

Take three distinct marks $p,q,r$ on a baseline $B$. A spoke at a pivot records two other marked points on a line through that pivot. Take two spokes at $p$ and one at $q$, all off $B$ and on distinct lines. Call the resulting nine-mark sample **clean** if the six new marks are distinct, off the baseline, and each lies on only its own line among the three extra carriers. Intersections of the two $p$-carriers at $p$, or unmarked crossings of the carriers, pose no restriction.

**Nine-mark rigidity.** Every clean sample determines exactly one projective cubic up to scale. The same conclusion holds with $p,q$ exchanged. The assumptions involve only the marked incidences.

Send $B$ to infinity, choose $p,q$ as the horizontal and vertical directions, and take the first $p$-spoke and the $q$-spoke as the axes $y=0$ and $x=0$. Their endpoints are $(a,0),(b,0),(0,c),(0,d)$ with $abcd\ne0$. Choose $t=\alpha x+\beta y$ whose level lines have direction $r$. Both coefficients are nonzero. A cubic through the three directions has leading homogeneous cubic term $\lambda xy t$, allowing $\lambda=0$. Put
$$
 P(x)=\frac{(x-a)(x-b)}{ab},\qquad Q(y)=\frac{(y-c)(y-d)}{cd}.
$$
If $k=F(0,0)$, the roots on the axes determine the restrictions $kP(x), kQ(y)$, including when $k=0$. Subtracting these restrictions leaves a polynomial divisible by $xy$. Thus all cubics through the seven anchors have the unique coefficient representation
$$
 F(x,y)=k(P(x)+Q(y)-1)+xy(h+\lambda t).
$$
At the two new endpoints $(x_1,s),(x_2,s)$ the products $x_i s$ are nonzero and the two values of $t$ differ by $\alpha(x_1-x_2)\ne0$. If $k=0$, the two equations force $h=\lambda=0$. For $k=1$, they determine exactly one $h,\lambda$. This proves the assertion. A vertical extra spoke works by the same calculation with $\beta$.

**Abundance under Green's hypotheses.** Suppose at least $\delta n^2$ ordered pairs admit a third mark and every line has at most $K$ marks. Select one actual triple per qualifying line. There are at least $\rho n^2$ selected lines for $\rho=\delta/[K(K-1)]$. Delete vertices of current triple degree below $d=\rho n/2$ until all surviving vertices have degree at least $d$. Fewer than $nd$ lines are lost if any vertex is deleted. On each surviving baseline choose two of its three marks as the ordered pivots. At $p$ choose two more carriers in at least $\binom{\lceil d\rceil-1}{2}$ ways for sufficiently large $n$. At $q$ exclude the baseline and the carriers through a marked point other than $p$ on either chosen $p$-line. There are at most $2(K-1)$ such extra exclusions. This gives at least
$$
 \frac{\rho n^2}{2}\binom{\lceil d\rceil-1}{2}
           (\lceil d\rceil-1-2(K-1))
$$
clean samples when the factors are positive. In particular dense input supplies $\Omega_{K,\delta}(n^5)$ rigid samples. This counts samples with their carriers. Many may determine the same cubic.

## 2. Replacing one spoke and growing a certified cubic

Keep the seven anchors from the coordinate construction. To every further mark with $xy\ne0$ attach the point
$$
 (t,w)=\left(\alpha x+\beta y,\frac{1-P(x)-Q(y)}{xy}\right).
$$
An extra horizontal or vertical spoke gives two distinct first coordinates. Its normalized cubic is the ordinary affine line $w=h+\lambda t$ through the two lifted endpoints. Two replacements, including an exchange from a $p$-spoke to a $q$-spoke, give the same cubic exactly when the lifted endpoints lie on the same line. If both replacement endpoints are fresh, this certifies eleven original marks, even when they come from opposite pivots.

Outside at most two level lines of $t$, each lifted point has at most two preimages. Indeed intersect $\alpha x+\beta y=t_0$ with the conic $P(x)+Q(y)-1+w_0xy=0$. If the whole line is a component, its two axis intersections force $P(t_0/\alpha)=Q(t_0/\beta)=0$. There are at most two such values. The cap bounds the total number of marks on the exceptional lines by $2K$. Both exceptions can occur. For $P(x)=1-x^2/25$, $Q(y)=1-y^2/25$ and $t=x-y$, the levels $\pm5$ each have constant $w=2/25$ away from the axes. An ordinary fiber has the two preimages $(4,3),(-3,-4)$. Adding the horizontal pair $(\pm4,3)$ to this frame recovers the reducible homogeneous cubic $Z(X^2+Y^2-25Z^2)$.

**A quantitative agreement bound.** Give each marked pivot a finite list of candidate cubics through it and let $L>0$ be the total number of list entries, counting each form at most once per pivot. For an unordered pair of pivots on an observed triple, certify a pair of entries if both cubics pass on a common clean nine-mark sample with those pivots. Choose one such certificate per successful pivot pair. Write $E$ for the number of successful pairs. If $E>0$, some cubic contains at least
$$
 1+\left\lceil\frac{2E}{L}\right\rceil
$$
distinct marked pivots. In particular $E\ge\eta n^2$ with $L\le Dn$ yields at least $1+2\eta n/D$ marks. This criterion concerns distinct neighboring pivots and bounded lists, even when individual seed choices differ across the set.

To prove it, form a graph on the list entries with the chosen certificates as edges. Nine-mark rigidity identifies the two forms along each edge. A component of size $s$ therefore consists of distinct pivots of a single cubic. If the largest component has size $m$, then $2E\le\sum s(s-1)\le L(m-1)$. A particular component certifies all its $s$ marks using just the $s-1$ edges of any spanning tree. If its certificates use $b$ distinct baselines, the cubic also contains at least $(1+\sqrt{1+24b})/2$ marks, because each such baseline contributes three different unordered pairs and distinct lines share none of these pairs.

There is a sparse version with missing comparisons. Give each of $N$ pivots one candidate and preselect a graph of actual baseline pairs such that every vertex set $A$ of size at most $N/2$ has at least $h|A|$ edges to its complement, $h>0$. If at most $b$ edges lack a successful certificate and $2b<hN$, one cubic covers at least $N-b/h$ marks. Otherwise, if all successful components had size at most $N/2$, their boundaries would sum to at least $hN$ while counting at most $2b$ failed edges. The complement of the resulting component larger than $N/2$ has at most $b$ boundary edges, which proves the bound. A bounded-degree graph meeting the stated expansion condition needs only $O(N)$ comparisons. Green's hypotheses do not yet give the required agreements on such a graph, or the bounded lists with $E\ge\eta n^2$ above.

## 3. A shared four-point line and the commutator of its two pivot maps

Order a complete line $B$ as $p,q,u,v$, with $p,q$ left of a separator and $u,v$ right of it. Fit $A$ at $p$ using $B$ and an additional complete carrier through $p$ on which $p$ is the first left mark. On $B$ it fixes $p$ and sends $q\mapsto u\mapsto v$. Independently fit $D$ at $q$ using $B$ and an additional carrier through $q$ on which $q$ is the second left mark. On both of its carriers it fixes $q$ and sends the other left mark to the first right mark and the first right mark to the second. Each line restriction is determined by three images. The two restrictions at the same pivot extend uniquely to the plane by choosing linear representatives that agree on their shared pivot vector, then extending on a basis. The two auxiliary carriers at opposite pivots impose no relation on each other. [Two-carrier extension](../corridor-interpolation/CorridorInterpolation.md#2-two-complete-carriers-determine-a-map-and-a-third-tests-it)

**The gap on the baseline.** Write $J=ADA^{-1}D^{-1}$. Choose a baseline coordinate $z$ with $u=\infty,v=0$, and write $p=a,q=b$. The two restrictions are $A(z)=a(a-b)/(z-b)$ and $D(z)=b(b-a)/(z-a)$. Direct multiplication gives
$$
 J(z)=-\frac{(a-b)^2}{z}.
$$
Indeed, with $A_0=\left(\begin{smallmatrix}0&a(a-b)\\1&-b\end{smallmatrix}\right)$, $D_0=\left(\begin{smallmatrix}0&b(b-a)\\1&-a\end{smallmatrix}\right)$, the matrix $T=\left(\begin{smallmatrix}0&-(a-b)^2\\1&0\end{smallmatrix}\right)$ satisfies $T D_0 A_0=(a-b) A_0 D_0$. This reads off the unsigned separation of the left pair in the chosen coordinate. It loses their common translation. In fact for *every* $x>1$, take $a=1/(x-1)$ and $b=a+1$. The coordinate $(z-b)/(z-a)$ places $p,q,u,v$ at $\infty,0,1,x$, respectively, while the actual baseline map in the original $z$ coordinate is always $-1/z$.

In the chart $p=\infty,q=0,u=1,v=x>1$, put $d=(x-1)^2$. Linear representatives of $A,D$ are $\left(\begin{smallmatrix}x-1&1\\0&1\end{smallmatrix}\right)$ and $\left(\begin{smallmatrix}x&0\\x&1-x\end{smallmatrix}\right)$. Their matrix commutator is
$$
 M=\frac1d\begin{pmatrix}-x-d&x^2+d\\-1-d&x+d\end{pmatrix},\qquad M^2=-I.
$$
It exchanges $u,v$. It sends $p,q$ to the two distinct points $(x+d)/(1+d)$ and $(x^2+d)/(x+d)$, in that order strictly between $1$ and $x$. The three strict inequalities follow on clearing positive denominators from the positivity of $x-1,(x-1)^4,(x-1)^3$, respectively. Neither image can be an original mark at cap four.

**The plane action.** Regard $B$ as the line at infinity. Both maps are affine on its complement. Their linear parts are scalar multiples of the two displayed representatives, so the linear part of their commutator is exactly $M$. Write $J(y)=My+t$. Its unique real fixed point is $o=(I+M)t/2$, since $(I-M)(I+M)=2I$. Its square is the point reflection $J^2(y)=2o-y$. Hence $J$ has order four in the plane, its square fixes $B$ pointwise, and $J$ has no fixed point on $B$. The baseline is its only invariant real projective line. With origin $o$ its homogeneous matrix is $\operatorname{diag}(M,1)$, whose transpose has just one real eigendirection. Consequently different baselines give different plane commutators.

A hypothetical family of at least $\delta n^2$ complete balanced carriers already supplies $\Omega_\delta(n^4)$ instances of this identity. At most $\delta n^2/4$ baselines have a first pivot incident as first pivot to fewer than $\delta n/4$ lines, and the same bound holds for the second role. At least $\delta n^2/2$ baselines therefore allow $\delta n/4-1$ independent auxiliary choices at each end. This counts triples of carriers, allowing repetitions of the resulting maps on a given baseline.

## 4. Why the order-four constraint need not produce another marked transfer

Fix a baseline quadruple and use it as the line at infinity. For arbitrarily many auxiliaries at each left pivot there are capped real configurations in which every pair of choices gives a different center $o$ and none of the commutators sends any off-baseline mark to an off-baseline mark.

Here is the construction. Fix linear parts $S,T$ inducing the required $A,D$ on the baseline, with free nonzero scalar multipliers. Use multipliers for which neither linear part has eigenvalue $1$ and neither has eigenvalue $-1$ in its designated pivot direction. For translations $s_i,t_j$, the two affine maps are $y\mapsto Sy+s_i$, $y\mapsto Ty+t_j$. Their unique fixed points can be chosen freely. Through each fixed point use the affine line parallel to its pivot direction and mark three successive iterates of one generic point on that line. The pivot at infinity and those three iterates give the required complete carrier and determine the chosen map with the baseline.

With $M=STS^{-1}T^{-1}$ the commutator translation is
$$
 (I-STS^{-1})s_i+(S-M)t_j.
$$
Both coefficient matrices are invertible, since $S-M=S(I-TS^{-1}T^{-1})$. Generic choices therefore give distinct translations, hence distinct centers, for all ordered index pairs. Keep these translations fixed and vary the starting points along their auxiliary carriers. The image of any off-baseline input moves along direction $M(p)$ or $M(q)$, neither of which is $p$ or $q$. A proposed equality with another marked output is a proper algebraic condition, even for two iterates on the same auxiliary. A finite number of such conditions can be avoided simultaneously. Distinct auxiliary lines through one pivot direction and avoidance of unintended marks on them also hold generically. On any further line one can avoid even three finite points from three different auxiliaries by varying their starting points independently. The same argument with two auxiliaries avoids unintended triples through a baseline mark. The resulting plane set has cap four.

The ordered corridor requirements hold on a nonempty open part of these choices. In an original finite chart put the baseline marks in increasing horizontal coordinate, with a vertical separator between the middle two. Start on distinct rays through each left pivot with the other three positions having those same three companion horizontal coordinates. Choose the same three coordinates for each auxiliary with the same pivot role. In the chart complementary to the baseline the affine ratios along all these rays are the same for a fixed role. Indeed the coordinate with that pivot at infinity on such a ray is affine in $1/(X-X_{\rm pivot})$, where $X$ is the original horizontal coordinate. Slightly changing the last companion coordinate in each role varies its multiplier and avoids the finitely many forbidden eigenvalues. The fitted maps are then among the affine maps just used. Small independent changes of the centers and starting points preserve the strict order and separator. They can avoid all the proper algebraic exceptional conditions above. This example has arbitrarily many auxiliaries at two fixed pivots. Its number of specified four-point lines grows linearly in its number of marks.

Density without the global cap also allows any prescribed rational $x>1$. Use vertical stations at $0,1,s,t$ with rational $1<s<x/(x-1)$ and $t=s/[s-x(s-1)]>s$. Each carrier $Y=iX+j$, $|i|,|j|\le H$ integers, meets all four stations, with normalized baseline cross-ratio $x$. Their station marks number $\Theta_x(H)$ and the specified carriers number $(2H+1)^2$. A nonstation line meets each station at most once. Only the four station lines exceed cap four for large $H$. On interior choices of $i,j$ one can change the slope while keeping either left station intersection fixed. Thus the two-pivot comparison is available on a quadratic family there. To contradict a quadratic family *under* the cap still requires a global consequence such as additional marked transfers or repetitions with incompatible geometry.

## 5. Exact controls and verification

The positive Green controls use the rank-two digit box $t=i+35j$, $-4\le i,j\le4$, on $y=x^3$. A second box lies on $y=2x^3+10^{12}x$ and meets the first at the marked origin. These examples come from dense families. For general width $m$, use base $8m+3$. Three distinct parameters in one box give a collinear triple exactly when their two digit sums vanish. Choosing two digit vectors in $[-\lfloor m/2\rfloor,\lfloor m/2\rfloor]^2$ gives order $m^4$ triples after discarding repeated parameters and bounded permutations. In the two-box family a sufficiently large shear coefficient avoids mixed triples. For two points on one cubic and a point of nonzero parameter on the other, the collinearity determinant is linear in the shear with nonzero slope. The finitely many forbidden values can be avoided. A triple involving the common origin and one further point from each curve is covered by the same argument. Each single cubic has line cap three.

The checker shuffles the coordinates, enumerates actual triples and uses no curve labels during fitting. It proposes the first available clean sample for each oriented baseline pair and retains a candidate at a pivot if it supports at least nine genuine spokes there. One round offers retained candidates to neighbors on supported baselines and checks the same local threshold. Every retained form and every reported mark on it is checked over the rationals. Modular rank nine certifies exact uniqueness, and modular failure of a point test certifies rejection. Matching signatures are checked against the rational fit. The reference curve sets are used only afterwards to verify the two recovered lists of points.

| Actual configuration | Clean fits tested | Certified pivot pairs | Bound from list sizes | Marks certified by components |
|---|---:|---:|---:|---:|
| One box, 81 marks and 608 triples | 3,648 | 1,824 | 47 | 81 |
| Joined boxes, 161 marks and 1,216 triples | 7,296 | 3,648 | 47 | 81 and 81 |

The second graph has 162 pivot–form entries. The common flex is the only pivot with two entries after the offer round. There are 160 rejected comparisons between entries and 160 successful spanning-forest edges suffice to certify both components. On the same baseline at the joint, two seven-mark frames gave 953 agreements out of 2,073 independent replacements and zero out of 2,146, respectively. The checker evaluates every pair of disjoint extra spokes within each reported frame. These two frames were selected to exhibit the different outcomes. On a sparse 39-mark cap-three example, all sixteen clean extensions of one frame interpolate uniquely and all 64 cross-pivot replacements fail. Each of those fits contains exactly nine original marks.

The rational Erdős control has 52 marks and exactly seventeen lines containing at least three. All seventeen are complete four-point lines with two marks on each side of the same separator. On the central line the cross-ratio is $6/5$. The $8\times8$ auxiliary choices give 64 different centers and zero off-baseline marked transfers. The two unmarked baseline images are $31/26$ and $37/31$. A separate exact calculation holds the line action $z\mapsto-1/z$ fixed at six different rational cross-ratios.

The geometric, counting and genericity arguments have written proofs above. Twelve accompanying Lean declarations check the axis factorization, rigidity and lifted-line equations, the list-count inequality, the matrix products in both charts, the full cross-ratio range, the interior-image inequalities, and the affine square and fixed-point formulas. The verification receipt records the project toolchain, kernel replay, axiom audit and exact controls. [Lean source](NeighboringPivots.lean) · [Arithmetic checks](check_neighboring_pivots.py) · [Verification receipt](neighboring-pivots-verification.json)

~~~sh
python3 -B check_neighboring_pivots.py
python3 -B audit_support.py --replay-only /path/to/formal-conjectures /path/to/checker /tmp/neighboring-pivots.json NeighboringPivots
~~~
