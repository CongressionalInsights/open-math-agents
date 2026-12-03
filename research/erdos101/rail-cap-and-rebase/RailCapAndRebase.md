# Four-point lines after relocation and genuine row changes on a nodal cubic

Erdős #101 asks whether a real set of $n$ points with at most four on any line always spans $o(n^2)$ four-point lines. Green #69 asks whether, with a fixed line cap, a positive density of pairs whose line contains a third point forces a cubic through a positive fraction of the points. The results here concern the specific three-cycle family on the fork and a family on a real cubic with an isolated node. Both original questions remain open. [Erdős #101](https://lefttosolve.com/p/Erdos101.erdos_101/agent.txt) · [Green's original Problem 69, pp. 33–34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33)

## Erdős #101. A forbidden pattern in the three-cycle construction

**For any $\delta>0$ and sufficiently large $m$, even an arbitrary injective relocation of the named points cannot preserve $\delta m^2$ of this family's original four-point lines under a global cap of four.** A certificate uses at most 81 designated lines in a single pivot class. With the coordinates fixed, deleting points to impose the cap preserves at most 12 designated lines. A 15-point subset attains six. The upper bound of 12 need not be sharp for this family.

A further construction preserves $m^2\exp(-O(\sqrt{\log m}))$ of the original named lines under the cap. Conversely the upper bound is also subquadratic in the number of retained marks, even when the original table is much larger. [Two-sided relocation bound](RelocationRate.md)

The original table has $N=1000m$, $0\le q\le m/8$, and a pivot at $(1/(1-3\lambda),3\tau/(1-3\lambda))$ for each of the following parameters.

| $\lambda$ | Offsets $\tau$ |
|---:|---|
| $1$ | $0,2,\ldots,2q$ |
| $1/2$ | $-3N/2-i,\ 1\le i\le m$ |
| $2$ | $4N+2i,\ 1\le i\le m$ |
| $-1$ | $5N+2i,\ 1\le i\le m$ |

Each pivot joins an input $(0,u)$ to $(1,X)$ and $(2,Y)$, where
$$
 X=3(\lambda u+\tau),\qquad Y=(6\lambda-1)u+6\tau .
$$
The inputs are the points of $\tfrac1{10}\mathbb Z$ within $12m$ of $Nw$ for $w=0,1,5,-3/2,4,-9/5,24/5,6$. The original construction has $\Theta(m^2)$ different designated lines on $O(m)$ points. All its nonvertical lines already satisfy the cap. For large $m$ and $q=0$, precisely six vertical lines violate it. [Original construction and distinctness proof](https://github.com/CongressionalInsights/open-math-agents/blob/29b9c42443e5c326910f8a18850fd457fa07642d/research/erdos101/carrier-cycle-calibration/CarrierCycleCalibration.md)

**Deletion.** At most $24+\min(4,q+1)$ physical marks survive, or 25 for the single-root version. Write $A,B,C$ for the surviving heights at stations $0,1,2$. Each has at most four members. Every surviving transverse line gives its own pair $(u,Y)$ with $u+Y\in 2B$. Pad $A,C$ to four elements each and index both in increasing order from zero. Both chains below have strictly increasing sums.
$$
 (0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(3,3)
 \quad\text{and}\quad
 (1,0),(1,1),(1,2),(2,2),(3,2).
$$
Each chain meets the four allowed sums at most four times. Four pairs lie outside the chains. This proves the bound of 12 for all transverse lines through a retained mark on each of the three stations, including the designated ones. For a lower example take $\lambda=1/2,\ \tau=-3N/2-3+i,\ u=j$, and keep precisely the marks of cells $(0,2),(0,3),(1,0),(1,1),(1,3),(2,0)$. For $m\ge3$ these are original cells. The three pivots and four marks on each station obey the cap and preserve exactly six designated lines.

**Relocation.** Give each original mark its own name. Any subset of names may be sent injectively to new real projective points. A record is preserved if the images of its four names are collinear. The new points need retain none of the seven original vertical supports. In a cap-four realization two different preserved records have different lines, since their original name sets intersect in at most one point.

Fix any one value of $\lambda$. Use nine row offsets $\tau_0+iD$, $0\le i\le8$, and two progressions of five columns each, with $0\le j\le4$,
$$
 u^{(1)}_j=u_0+jD/\lambda,\qquad
 u^{(2)}_j=u_0+j\,6D/(6\lambda-1),\qquad D\ne0.
$$
Assume these cells are present. The first grid has $X=X_0+3D(i+j)$. The second has $Y=Y_0+6D(i+j)$. They use at most $2\cdot45-9=81$ records, including a common record at $j=0$ in every row. For $\lambda=1/2$ they share two columns and use 72 records.

Here is the cubic argument for either grid. Write $R_i,C_j,S_{i+j}$ for its three designated roles. In a three-by-three subwindow take the three lines with local cells $(0,1),(1,2),(2,0)$ and the three with $(0,2),(1,0),(2,1)$. The two products of these lines have nine distinct common points consisting of the three rows, the three columns and the three inner sums. They have no common line component. The eight-of-nine case of Cayley–Bacharach says a cubic through eight of the points passes through the ninth. This applies after relocation because distinctness holds for the physical marks and the six carrier lines. [Cayley–Bacharach background, Eisenbud–Green–Harris](https://doi.org/10.1090/S0273-0979-96-00666-0)

Choose a nonzero cubic through the nine seeds $R_0,\ldots,R_3,C_0,C_1,C_2,S_1,S_2$, possible by linear algebra on ten coefficients. In the following table the first two entries in each triple are the lower indices of a three-by-three subwindow. At each step the named point is the sole missing one among its nine.

| | Successive exchanges |
|---|---|
| First five rows | $(0,0,S_3),(1,0,S_4),(0,1,C_3),(1,1,S_5),(2,0,R_4),(2,1,S_6),(0,2,C_4),(2,2,S_7)$ |
| Remaining four rows | $(i,0,R_{i+2}),(i,2,S_{i+5})$ successively for $i=3,4,5,6$ |

The same cubic now contains all nine rows, all five columns and $S_1,\ldots,S_{11}$, or 25 distinct marks. It is absolutely irreducible under the cap. Three complex lines cover at most 12 real marks because a complex line through two real points is real. If the cubic is the union of a line and an irreducible conic, choose one of the seven interior rows off the line component. Each of its five cells has all three marks on the cubic. Each cell line must meet the line component at one of these marks, since a line meets an irreducible conic at most twice. The five lines pass through the same row point off the component, so their five intersections with the component are distinct. This violates the cap. This also exhausts repeated-factor cases.

The two resulting irreducible cubics contain the same nine row marks and at least the shared column at $u_0$. Bézout forces them to coincide. On row $i=1$ at that column, the first grid puts the station-one output on the cubic and the second puts the station-two output on it. Together with the row and column this gives four distinct collinear points on the irreducible cubic. This contradiction forbids the finite pattern.

**Density and changes of names.** The $4\cdot8$ choices of pivot class and input interval cover the table. If $\delta m^2$ original records survive relocation, one block has at least $\delta m^2/32$ survivors. Sort the pivot offsets increasingly with spacing $s\in\{1,2\}$ and index the input heights with spacing $1/10$. Each block embeds in an integer square of side $241m+2$. Take $D=154$. The row step $D/s$ and both column steps $10D/\lambda,\ 60D/(6\lambda-1)$ are integers for all four classes. The two grids thus give a fixed finite subset of $\mathbb Z^2$ for each class, allowing negative column indices by translating the pattern. Multidimensional Szemerédi gives a translate of a positive integer dilate of the entire pattern in any such positive-density block for large $m$. The dilate multiplies $D$ by the same integer in both grids, so it has the forbidden incidences. This proves $o(m^2)$ uniformly in $q$, without an effective numerical threshold here. Each original mark is used on $O(m)$ designated lines. Hence a construction keeping $\delta m^2$ records by replacing some point names must change $\Omega_\delta(m^2)$ records and touch $\Omega_\delta(m)$ original names, provided the unchanged names have one injective realization. [Furstenberg and Katznelson, multidimensional Szemerédi theorem](https://doi.org/10.1007/BF02790016)

Elekes and Szabó prove an obstruction for dense quadruple lines when the points already lie on a fixed-degree algebraic curve. In the relocation statement the image can be any real point set. Its two cubics are forced by the indicated finite incidences. The preceding fork work on additive labels also gives cubic concentration under its label hypothesis. The two explicit strips here use both original output stations to force the contradiction within one pattern. [Elekes–Szabó, Theorem 4.3 in the preprint](https://arxiv.org/abs/1302.5777) · [Earlier fork work on rows and cubics](https://github.com/CongressionalInsights/open-math-agents/blob/29b9c42443e5c326910f8a18850fd457fa07642d/research/erdos101/marked-row-transitions/CubicConsequence.md)

## Green #69. What a change of reference recovers

Use the real cubic $y^2=x^2(x-1)$ with isolated singular point $O=(0,0)$. Its smooth points have parameter $P(t)=(1+t^2,t(1+t^2))$, including the flex at $t=\infty$ projectively. The normalization coordinate $z=(t-i)/(t+i)$ identifies the real smooth locus with the unit circle. The determinant of the three affine points has factors
$$
 -(t_1-t_2)(t_1-t_3)(t_2-t_3)
       (t_1t_2+t_1t_3+t_2t_3-1).
$$
For three distinct smooth points the chord condition is $z_1z_2z_3=1$, with the flex case obtained by continuity. The curve is absolutely irreducible since $x^2(x-1)$ is not a square in $\mathbb C(x)$. Every finite set of its smooth real points has line cap three.

A row $a$ and column $u$ give the physical output $X_{a,u}$ of parameter $(au)^{-1}$. A row change $a\to a'$ sends $X_{a,u}$ to $X_{a',u}$ only at columns selected on both rows. The multiplier is $h=a/a'$. A genuine composition from a reference row uses these very same partial maps on both legs. Both intermediate points must occur as outputs of the reference row where the second move is defined.

**Minority and majority reference rows.** We use the previously observed minority-reference behavior as a control. Let $H$ be the subgroup of order $p$ of the circle, for a prime $p>3$. Take the majority rows $wH$, one more row $w^4$, and columns $w^{10}H$, where $w$ has infinite order. Mark all the designated outputs. The cosets of exponents $1,4,10,-11,-14$ are pairwise disjoint. From $w^4$ every nonidentity first move leaves its output coset $w^{-14}H$. Thus no second move from its own reference chart is possible. At any majority reference and any nonidentity majority pin, there are $p-3$ choices of a second majority row and $p$ starts with four distinct physical outputs. These choices exclude the identity, the pinned displacement and its negative. Both orders give the same named terminal. This holds on $\Theta(p^2)$ designated lines among $O(p)$ real marks.

**Averaging survives arbitrary deletions inside a cyclic table.** Write $H=\mathbb Z/p$ additively in one triple of cosets. Keep any set $E\subset H^2$ of at least $\delta p^2$ marked cells. For sufficiently large $p$ there are $\Omega_\delta(p^4)$ quadruples $(a,u,b,c)$ with
$$
       (a+\{0,b,c\})\times(u+\{0,b,c\})\subset E,\quad
       b,c\ne0,\quad b\ne c,\quad b+c\ne0.
$$
Consequently linearly many actual base rows each admit linearly many actual pins $a+b$, each with quadratically many choices of start and partner. On the base row the four outputs have indices $-a-u,-a-u-b,-a-u-c,-a-u-b-c$. All four legs are present. This counts the same two partial maps in both orders, even after deleting cells.

For the proof choose $L=L(\delta)$ large enough for the finite multidimensional Szemerédi theorem on $[L]^4$ at density $\delta/2$, with pattern $T\times T$ where $T=\{(0,0),(1,0),(0,1)\}$. Choose $r,s,\alpha,\beta$ independently uniformly in $H$. Mark an index $(i,j,k,l)$ when $(r+i\alpha+j\beta,s+k\alpha+l\beta)\in E$. The mean index density is at least $\delta$, so at least a $\delta/2$ fraction of samples have index density at least $\delta/2$. Each contains the pattern at a positive integer scale $t<L$. Its projected row and column steps are $b=t\alpha,c=t\beta$. For $p>L$, a given output quadruple has at most $L^5$ preimages, since its four offset indices and $t$ determine $\alpha,\beta,r,s$. Discard the $O(p^3)$ degenerate quadruples listed above. Averaging over $a$ and then $b$ proves the pinned conclusion. The fixed point names, their additive indices and dense subsets of a product are the same ingredients used by the Erdős strips. [Furstenberg and Katznelson](https://doi.org/10.1007/BF02790016)

There is a limit to a purely combinatorial rebase argument. In a full abstract multiplication table $X_{a,u}=au$ of the affine group of the line over $\mathbb F_q$, the relative maps are left multiplications by $b a^{-1}$. Two such maps commute at any start precisely when their group elements commute. A nonidentity map $x\mapsto vx+t$ commutes with $x\mapsto wx+s$ precisely when $(v-1)s=(w-1)t$, giving $q$ choices for a translation and $q-1$ otherwise. At *every* reference, for *every* nonidentity pin, at most $q$ of the $q(q-1)$ partners work, even with the entire table present. This is an abstract linear triple system. A real plane geometry argument is still needed to deduce a positive physical rebase count for arbitrary Green data.

## Testing two independently fixed projection centers

A pencil based at $P$ records the line $PX$. Denote its coordinate by $f_P(z)$ on the normalized cubic. Allow the starting center $P$ and ending center $Q$ to be chosen independently, and allow a different fractional linear map $M$ for each row change. **If both centers are off the cubic and $h^3\ne1$, at most six distinct starts satisfy $f_Q(hz)=M f_P(z)$.** This holds for every choice of the two centers, including choices made after rebasing. The actual marked compositions above still occur.

The degree of $f_P$ is three when $P$ is off the cubic, two at a smooth point $p$ of the cubic, and one at the node. A general line of the pencil cuts a divisor of degree three, with a fixed part of degree zero, one or two respectively. On the normalization a map of degree $d$ has a coprime homogeneous numerator and denominator of degree $d$. More than $d_P+d_Q$ matched starts force the cross-multiplied polynomial to vanish identically, including matches at target poles. The degrees must then agree. The following list describes all identities.

| Centers | Condition for an exact projectivity |
|---|---|
| Both off the cubic | $h^3=1$ and $Q=L_h(P)$, where $L_h$ is the plane projectivity extending the multiplier |
| Both smooth on the cubic, with group coordinates $p,q$ | $p=q h^2$ |
| Both at the node | Every multiplier $h$ |
| Unequal projection degrees | No identity |

For off-curve centers a general fiber from $P$ consists of a chord triple $x,y,z$, with product one. Its translated triple would also be a chord from $Q$, giving $h^3=1$. In complex projective coordinates the normalization is $[z:z^2:1-z^3]$ up to a linear change of basis. When $h^3=1$, the diagonal plane map with entries $(h,h^2,1)$ extends the multiplier. Two generic chords determine their pencil center, giving the stated condition on $Q$. At a smooth center $p$ the two free parameters on a generic chord are $x,1/(px)$. Translating that pair gives $p=qh^2$. Conversely this equality identifies the two deck involutions. Their degree-two rational functions generate the same invariant subfield, so the change of pencil coordinate is a projectivity. At the node the pencil coordinate is $y/x=t$ and every group rotation acts on $t$ by a real Möbius transformation. For real data any map giving an identity is real, as one sees from three distinct real inputs and images.

Thus, with $P,Q$ fixed, at most three distinct multipliers can fit on seven or more starts unless both centers equal the node. For two off-curve centers and a reference in the prime-order majority component, every other majority row fits at most six starts. Using two rays together has a different effect. Off the line $PQ$, their intersection reconstructs the physical mark. Its node coordinate is then the ratio of two bilinear forms in the ray coordinates, obtained by intersecting those lines and projecting the intersection from the node. This gives a way to test *physical* equality with two bearings.

**Recovering the center from finite marked data.** For any two-dimensional point configuration, consider proposed row transfers $X_i\mapsto Y_i$. Write $[Pij]=\det(P,X_i,X_j)$ and use the analogous brackets with $Q,Y_i,Y_j$. When the observed directions in each pencil are distinct, matching one ordered triple determines the row map. Matching a fourth input $x$ is exactly the equation
$$
 [Pxi][Pjk][Qxk][Qji]=[Qxi][Qjk][Pxk][Pji].
$$
The homogeneous cross product of the two projective point representatives must be used with its actual scale. Every such equation has degree two in each center. In the six quadratic monomials $v(P)=(P_x^2,P_xP_y,P_xP_z,P_y^2,P_yP_z,P_z^2)$, all equations are linear on the 36 entries of the rank-one matrix $v(P)v(Q)^\mathsf T$. One can test a basis of at most 36 equations for a prescribed collection of marked transfers and then check distinct bearings. This test takes only marked point coordinates as input.

For an exact rational fixture take $w=(2-i)/(2+i)$, rows of exponents $2,\ldots,8,44$, columns $14,\ldots,23$, and output exponent $-a-u$. The multiplier has infinite order since the only roots of unity in $\mathbb Q(i)$ are $1,-1,i,-i$. The checker verifies all 80 designated lines, 44 distinct rational marks and a global line cap of three. Row 44 has zero genuine compositions. Each other base has 160 or 164 ordered compositions with four distinct outputs. Across the 56 ordered changes of row, centers $(0,1),(2,0)$ fit at most three of ten transfers each. The node fits all ten in every row change.

The six columns $14,\ldots,19$ at base 2 and partners 3, 4, 5 already **uniquely recover both centers**, even over $\mathbb C$. Their 45 four-input equations have rank 34 over $\mathbb Q$. Row reduction modulo 1009 certifies the lower bound. With $e=(0,0,0,0,0,1)$ and $v=(4,0,3,4,0,0)$, exact integer evaluation puts both $ee^\mathsf T$ and $ve^\mathsf T+ev^\mathsf T$ in the kernel. These give the matching upper bound. For the combination with coefficient $k$ on the second matrix, the minor on indices 0 and 5 is $-16k^2$. The only nonzero rank-one direction is therefore $ee^\mathsf T$. It forces $P=Q=[0:0:1]$, the node, which fits all the transfers. Six columns per row suffice in this joint test even though the general one-row identity test can require seven. A separate thinned cyclic table of order 13 has 140 of 169 cells and 3,896 ordered nine-cell patterns with four distinct outputs.

## Verification and scope

The small plane configurations, degree of the line cap in each fixture, 45-equation center certificate and cyclic-table counts use exact arithmetic. The geometry of the two forced cubics, the density arguments, and the classification using generic fibers are written proofs. The twelve declarations in the Lean module verify the 12-pair upper bound, station and grid identities, propagation under the 16 eight-of-nine exchanges, acnodal chord determinant, polynomial root bound, translation tests, additive output identities, rank-one minor and affine commutation equation. The strip propagation lemma takes the eight-of-nine rule as a hypothesis. The Lean module has no declaration of either original conjecture. [Lean module](RailCapAndRebase.lean) · [Fixture checker](check_rail_cap_and_rebase.py) · [Kernel and fixture receipt](rail-cap-and-rebase-verification.json)

Run the fixture with Python 3 and the standard library. For a kernel replay use the included audit script with the pinned formal-conjectures checkout and its Mathlib cache, and a checkout of the proof checker at the commit listed in the receipt.

    python3 -B check_rail_cap_and_rebase.py
    python3 -B audit_support.py --replay-only /path/to/formal-conjectures /path/to/open-math-agents /tmp/rail-rebase.json RailCapAndRebase

For Erdős, the outstanding step is to force an obstruction in an *arbitrary* positive-density four-point configuration. For Green, it is to obtain compatible marked transfers or cubic concentration without assuming a cyclic table. The two-center test can recover a center from given transfers. Density alone has yet to supply those transfers in the real plane. The upstream merged cross-ratio identity concerns a separate registered lemma. [Upstream PR #172010](https://github.com/lefttosolve2/open-math-agents/pull/172010) · [Green project board](https://lefttosolve.com/api/desk/board?problem=Green69.green_69)
