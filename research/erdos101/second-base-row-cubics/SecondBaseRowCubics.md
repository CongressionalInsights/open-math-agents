# What two base points can see on a four-point line

Erdős #101 asks whether $n$ real points with at most four on a line span $o(n^2)$ four-point lines. Green #69 asks whether a fixed line cap $K$ and at least $\delta n^2$ ordered pairs spanning a third mark force a nonzero polynomial of degree at most three through $c(K,\delta)n$ original points. We work projectively. A finite real configuration always admits an affine chart containing every mark. [Erdős #101](https://www.erdosproblems.com/101) · [Green, Problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33)

Two fixed pencil involutions at distinct base points impose a quadratic equation on the **original four-point lines** when they choose different pairings. The known 79-point example simultaneously rules out inferring even a six-edge second-base fit from a ten-edge reversing first-base fit. For Green, a six-column matrix built from original triples either recovers a cubic at rank at most four or exhibits one projective involution of the plane on the whole row. The missing density implications are stated below.

## 1. A conic in the space of complete original lines

Let $A,B$ be distinct real points. A *pencil* at $A$ is the projective line of all lines through $A$. Fix nonidentity projective involutions $f,g$ on the pencils at $A,B$, respectively. Consider a line $\ell$ avoiding both bases, with four distinct original marks. At each base require its involution to exchange two disjoint pairs of these four marks as seen from that base. The two pairings may differ.

Send $AB$ to infinity. Choose affine coordinates $x,y$ whose level lines go through $A,B$, respectively. On $\ell$ the change of pencil coordinate is $k(x)=mx+c$ with $m\ne0$, extended to the point at infinity of $\ell$. If neither involution fixes the common ray $AB$, write
$$
 f(x)=a+\frac{u}{x-a}, \qquad g(y)=b+\frac{v}{y-b},\qquad uv\ne0 .
$$

| Pairings of the four marks | Necessary condition on the actual line $y=mx+c$ |
|---|---|
| Same at both bases | $c=b-ma$ and $m^2u=v$ |
| Different at the two bases | $(c+ma-b)^2=u m^2+v$ |

In the first case at most two original lines qualify. In the second case the equation is a nonsingular conic in the dual projective plane. Thus any marked point lies on at most two such lines and there are at most $n/2$ of them. For two reversing maps, $u,v>0$. Every qualifying line is tangent to the ellipse $(x-a)^2/u+(y-b)^2/v=1$ in this chart. Membership of four *given* marks still requires checking their pairings.

To prove the table, label the four positions on $\ell$. Each disjoint pairing is induced by one projective involution. For instance, after placing the first pair at zero and infinity, the other pair $p,q$ determines $x\mapsto pq/x$. Identical permutations give $kfk^{-1}=g$ by agreement at three positions. Matching their poles and residues gives the first row. Two different double transpositions commute and act differently. Thus $F$ and $k^{-1}Gk$, represented by trace-zero invertible matrices, commute projectively. The commutation scalar squares to one by determinants. If they commuted as matrices, the centralizer of $F$ would put the other matrix in $\mathrm{span}(I,F)$, and trace zero would make it a multiple of $F$. Indeed $w,Fw$ is a basis for some $w$, and a commuting matrix is determined by the image of $w$. Hence the two matrices anticommute. For trace-zero $2\times2$ matrices the anticommutator is their product trace times $I$. With $F$ represented by $\left(\begin{smallmatrix}a&u-a^2\\1&-a\end{smallmatrix}\right)$, and similarly for $G$, direct multiplication gives
$$
 m\,\mathrm{tr}(F k^{-1}Gk)=u m^2+v-(c+ma-b)^2.
$$
Homogenizing in $(m,c,1)$ gives a nonsingular form because $uv\ne0$. A pencil through a fixed marked point is a line in the dual plane, which meets this conic at most twice. Count four incidences per qualifying line.

An involution fixing $AB$ has the form $2a-x$ or $2b-y$. If both do, different pairings are impossible since the product of two distinct affine reflections is a nonzero translation. The same pairing forces $c=b-ma$. If exactly one fixes $AB$, equality of the pairings is impossible and the trace-zero condition for different pairings again gives $c=b-ma$ (use its affine center and the other map's pole). The qualifying lines then lie in a pencil through $(a,b)$. With $n$ marks this permits at most $(n-1)/3$ such complete lines if the common point is marked, or $n/4$ otherwise. For a fixed reversing $f$ and a marked $A$, at most two rays through $A$ are fixed, so the cap of four leaves at most six other marked choices of $B$ on an $f$-fixed baseline.

A rational example has 34 marks, cap four, and eight actual tangents of the unit circle. The vertical and horizontal views each use $z\mapsto1/z$ and choose different physical pairings on every one of the eight. For the 96-point relocated digit example the checker constructs all three pencil involutions at each view on all 48 designated lines. All $48\cdot9=432$ pairs satisfy the table. No fixed pair of maps occurs on two lines in these views. The same ordered cross ratio on every quadruple has therefore failed to produce a repeated pair of maps. [Exact fixtures](check_second_base_rows.py) · [Near-quadratic digit construction](../rail-cap-and-rebase/RelocationRate.md)

## 2. Six ordered transfers determine the only possible second base in the 79-point control

The base is $O=[0:0:1]$. The twelve root directions have slopes $1,\dots,12$. Let $\pi(t)=13-t$ with the two images of $1,2$ interchanged. For each $t$ put $x_t=37t^3+149t+131$ and $y_t=71t^5+103t^2+59$. The physical transfer is from $V_t=(x_t,t x_t)$ to $P_{\pi(t)}=(y_t/\pi(t),y_t)$. Their vertical and horizontal lines meet at the original pivot $(x_t,y_t)$. The original completion has 79 rational marks, global cap four, and exactly 38 four-point lines. [Prior construction and completion](../carrier-cycle-calibration/CarrierCycleCalibration.md)

At $O$ the reversing involution $t\mapsto13-t$ fits exactly ten of the twelve transfers. **At every other base, even over the complex numbers, any single projectivity fits at most five of the twelve.** A nonidentity involution at another base fits at most four. Among the 24 complete original four-point lines avoiding $O$, zero have two disjoint physical pairs both swapped by the calibrated root involution. A transfer here connects marks on different rays through $O$. A full-carrier pairing concerns all four marks on one original line.

Here is the exact finite certificate. A projectivity between directions of a pencil with center $B$ is represented by a nonsingular binary bilinear form defining its graph in the two-dimensional quotient by $B$. Its pullback is a rank-two $3\times3$ matrix $D$ with $DB=D^\mathsf{T}B=0$. A fitted pair satisfies $p^\mathsf{T}Dq=0$. Let
$$
 v(D)=(D_{23}-D_{32},\,D_{31}-D_{13},\,D_{12}-D_{21})^\mathsf{T}.
$$
If $v\ne0$, it spans the kernel of $D-D^\mathsf{T}$, so $B$ is proportional to $v$. In every case $D v(D)=0$ is necessary. We only use this implication.

For each of the $\binom{12}{6}=924$ choices, the checker certifies that its six linear equations have rank six. In the three free coordinates for $D$, the three entries of $D v(D)$ are quadratics. Multiply each by all six quadratic monomials. The resulting $18\times15$ quartic coefficient matrix has the following ranks.

| Six chosen edges | Subsets | Quartic rank |
|---|---:|---:|
| All obey $t\mapsto13-t$ | 210 | 14 |
| At least one misses it | 714 | 15 |

The lower bounds are exact over the rationals. For each subset an invertible pivot minor modulo the selected prime defines a rational nullspace chart whose denominators avoid that prime. Its reduction gives the computed free-column basis, so nonzero minors of the quartic matrix lift as well. Prime 1009 suffices in 922 cases and 10007 in the last two. Rank 15 rules out a nonzero common projective zero because some fourth power of a nonzero coordinate is nonzero. At rank 14 the known matrix
$$
 D_*=\begin{pmatrix}-13&1&0\\1&0&0\\0&0&0\end{pmatrix}
$$
gives the matching upper bound and the only projective solution. Any solution's quartic monomial vector is proportional to that of $D_*$ in the free coordinates. The ratios of $z_i^3z_j$ to $z_i^4$ recover all coordinate ratios where $z_i\ne0$. The radical of $D_*$ is $O$.

A nonidentity involution has a symmetric graph form, since $J F$ is symmetric for a trace-zero $2\times2$ representative $F$ and a nonsingular alternating form $J$. For all 792 five-edge choices the five linear equations on a symmetric matrix have rank five. For the 252 all-inlier choices the kernel is spanned by $D_*$. Each remaining choice gives one nonsingular symmetric matrix, which cannot have a pencil center. Finally, testing the three pairings of each of the 24 off-root carriers establishes the full-carrier count above. [Finite certificate](check_second_base_rows.py) · [Results and kernel receipt](second-base-row-cubics-verification.json)

The five-edge ceiling away from the root persists at arbitrary sizes. For any even $h\ge6$, take $h/2$ distinct free rational orbits of $t\mapsto13-t$, and choose the two radial mark parameters independently for every edge. All $h$ edges are now reciprocal at the root. For a given six-subset require linear rank six and quartic rank at least 14. This is a Zariski-open condition on a pivot chart, and has a witness for every pairing type. The ten inliers above contain six-subsets with each possible number $0,1,2,3$ of full orbits. Four orbits are completely present and two more supply singletons. Other orbit parameters can be assigned away from collisions. Thus each six-subset has a nonempty open set of good parameters. Finitely many nonempty opens in the common affine parameter space have a rational point in their intersection. Intersect also with the original construction's open conditions avoiding unintended triples, then add the private fourth marks. The known root solution gives rank at most 14, so every other base fits at most five. This scalable obstruction has only $3h+2$ complete lines among $6h+7$ marks.

## 3. Recovering a cubic or a harmonic homology from one row

Fix an original point $s$ and $r\ge3$ distinct lines through it. Select distinct original marks $u_i,x_i$ on each line, distinct also from $s$. Form one row per pair in the six-column matrix
$$
 d(u,x)=(u_1x_1,\ u_1x_2+u_2x_1,\ u_1x_3+u_3x_1,\ u_2x_2,\ u_2x_3+u_3x_2,\ u_3x_3).
$$
Scaling points rescales individual rows. A projective change induces an invertible linear transformation on symmetric forms, so the rank is intrinsic.

**Row criterion.** If the rank is at most four, there is either a nonzero homogeneous cubic through $s$ and all $2r$ selected endpoints, or a projective plane involution with center $s$ and a fixed line off $s$ that exchanges every $u_i,x_i$. The latter is a harmonic homology.

Choose two independent symmetric forms $M,N$ in the kernel. Put $q_M(P)=P^\mathsf{T}MP$, $l_M(P)=s^\mathsf{T}MP$, and
$$
 W=q_M l_N-q_N l_M .
$$
On an actual secant write $x=\alpha u+\beta s$ with $\alpha\beta\ne0$. The two equations $\alpha q_M(u)+\beta l_M(u)=\alpha q_N(u)+\beta l_N(u)=0$ give $W(u)=0$. Symmetry gives $W(x)=0$ and $W(s)=0$ directly. Hence a nonzero $W$ is the asserted cubic.

If $W$ is identically zero, place $s=[0:0:1]$ and write $q_M=q_0(X,Y)+2zL(X,Y)+e z^2$, with $l_M=L+e z$. The identity is the vanishing $z$-Wronskian of the two quadrics. Over $\mathbb R(X,Y)$ their ratio is constant in $z$. If either coefficient of $z^2$ is nonzero, comparison of the leading coefficients makes the ratio a real constant, contradicting independence. Hence both coefficients vanish. A nonzero binary quadric in the kernel would vanish on all $r\ge3$ distinct directions, impossible. Consequently the two linear forms $L,L'$ are independent. From $q_0 L'=q_0' L$ and coprimality, $q_0=LH,\ q_0'=L'H$ for one binary linear form $H$. Normalize the endpoints on each ray to $(X,Y,z_u)$ and $(X,Y,z_x)$. The two original dyad equations reduce to $z_u+z_x=-H(X,Y)$ since $L,L'$ have no common projective direction. All pairs are exchanged by
$$
 P\longmapsto P-2\sigma(P)s,\qquad \sigma(X,Y,z)=z+H(X,Y)/2,\qquad \sigma(s)=1.
$$
Its fixed axis is $\ker\sigma$. For more than $K$ input marks under cap $K$, this homology, when it exists, is unique. Two normalized axis forms giving the same mates must agree on the representatives of all those inputs, which span the plane's three-dimensional vector space.

Conversely, an irreducible cubic containing $s$ gives rank at most four on **any** such row of true secants. Its equation at $s=[0:0:1]$ is $A(X,Y)z^2+B(X,Y)z+C(X,Y)$ of binary degrees $1,2,3$. On the selected rays $A\ne0$, since two distinct points besides $s$ require a genuine quadratic or a line component. Vieta gives $A(z_u+z_x)=-B$ and $Az_uz_x=C$. Every syzygy $Aq_0-BL+eC=0$ supplies a symmetric form annihilating every selected dyad. The left side is a binary cubic, so this imposes at most four linear equations on six coefficients. This proves the converse. In the 44-point cubic control all eight tested rows have rank exactly four. Each row independently returns $Y^2Z-X^3+X^2Z$ up to scale, including the minority row with zero genuine rebased compositions.

**Using the fourth mark.** With cap four, suppose $r\ge9$ complete lines through $s$ carry $(s,u_i,x_i,y_i)$. If both matrices $d(u_i,x_i)$ and $d(u_i,y_i)$ have rank at most four, at least one output rule on this entire row is a harmonic homology. Otherwise both rules yield nonzero cubics. A union of three complex lines covers at most 12 real marks, whereas each cubic contains $1+2r$. A reducible cubic must therefore supply an irreducible conic and a line. If the line misses $s$, each ray must put a marked endpoint on it, allowing at most four rays. Hence the line contains $s$, and both endpoints lie on the conic on all but at most one ray. Two irreducible cubics share $s$ and all $u_i$, at least ten points, hence coincide by Bézout, giving four distinct collinear points on an irreducible cubic. A cubic and a conic share at least $r-1>6$ inputs. Two conics share at least $r-2>4$ inputs, hence coincide, putting $u_i,x_i,y_i$ on one conic on an unexceptional ray. All alternatives are impossible. Factorizations and intersections here can be taken over $\mathbb C$.

If both rules are homologies, their distinct normalized forms $\sigma,\tau$ give $(s,u_i;x_i,y_i)=\tau(u_i)/\sigma(u_i)$ (cross-ratio convention $(\infty,0;x,y)=y/x$). Each specified ratio then occurs on at most four of these lines, since the original inputs lie on $\ker(\tau-k\sigma)$ for that ratio $k$. In the 79-point control the two genuine twelve-line matrices at the root, using $V_t$ as input and $P_t$ or the private fourth as output, both have rank six. In the digit construction the second-station output and the input are exact point reflections about the first station. In a 352-point cap-four instance two first-station rows each have 70 lines. Their reflection outputs have rank four and their other outputs rank six. Neither control justifies imposing rank four on both outputs.

## 4. What forces compatible changes of row for Green #69?

Take two distinct homology centers $s,t$ reconstructed from actual rows. Write their normalized axis forms as $\sigma(s)=\tau(t)=1$. For each shared physical input $U$ off $st$, the two distinct actual outputs have join meeting $st$ at
$$
 J(U)=[\,\sigma(U)s-\tau(U)t\,].
$$
Indeed the difference of the two displayed-form output representatives is twice this vector. The output vectors are not on $st$, and genuine triples exclude fixed inputs. If $\sigma,\tau$ are independent, prescribing $J(U)=[p s+q t]$ places $U$ on the single line $\ker(q\sigma+p\tau)$. Thus **$K+1$ shared off-baseline columns with the same intersection force the two axes to coincide.** This test uses the observed marked output joins. Along any connected collection of row pairs passing the test, one common axis follows. Removing that axis supplies an affine chart. In that chart every corresponding row is the point reflection $U\mapsto 2s-U$, and a change from row $s$ to row $t$ acts by translation $2(t-s)$ wherever both actual cells exist.

The threshold is sharp at cap three. Two different axes in a 23-mark rational configuration give seven shared columns and join multiplicities $3,1,1,1,1$. Both row matrices have rank four and both reconstructed cubics vanish identically. In the 352-mark cap-four example all 35 shared columns off the baseline give one and the same join. [Fixtures for both sides of the test](check_second_base_rows.py)

A common-axis class cannot itself account for $\eta n^2$ original triples for fixed $\eta>0$, fixed $K$ and arbitrarily large $n$. In its actual affine chart, $2s=U+X$. True triples have all three points off the axis. The dense restricted sum table on the distinct sets of vector coordinates $U,X$ has at most $n$ sums, and each $(U,X)$ determines one $s$. Keeping high-degree inputs gives additive energy $\gg_\eta n^3$. BSG and Freiman in the torsion-free additive group give $\gg_\eta n$ of those original inputs inside a proper bounded-rank generalized progression of size $O_\eta(n)$. The longest side grows without bound. Partition along it and use one-dimensional Szemerédi in a positive-density fiber to obtain $K+1$ original input vectors in a nonconstant arithmetic progression. Those are $K+1$ collinear marks. Thus concentration onto a recovered common axis is incompatible with a fixed line cap at fixed positive density. [Restricted-sum localization](../rail-cap-and-rebase/RelocationRate.md) · [Green–Ruzsa on Freiman's theorem](https://doi.org/10.1112/jlms/jdl021)

There is also a positive result about the *same two partial row maps* on actual cells. Suppose $\eta n^2$ selected cells lie on rows rich in secants that produce irreducible cubics by the row criterion. Select at most one triple per line, with distinct input neighbors in each row. Discard rows with fewer than $\eta n/2$ cells. A surviving row supplies $\gg_\eta n^{10}$ ten-subsets of input marks. Averaging over at most $\binom n{10}$ subsets finds one shared by $\gg_\eta n$ surviving rows. Bézout identifies their cubics, putting $\gg_\eta n^2$ genuine triples on the same irreducible cubic. A single row with $r\gg n$ yielding a reducible nonzero cubic already gives Green's requested point concentration directly.

On the common irreducible cubic the chord group law gives $s+u+x=0$ with a flex as origin. Three distinct collinear marks are smooth. The real smooth group is $\mathbb R$ or $\mathbb R/\mathbb Z$, possibly with two components. Pigeonhole the components of each role and, on the circle, the carry in representatives in $[0,1)$. On a fixed positive proportion of cells this gives injective real scores in each role with output score equal to row score plus column score (translate and reverse the output score as needed). The group and the chart arose from the original incidence matrix. [Green–Tao, Section 2 and Theorem 2.5](https://arxiv.org/abs/1208.4714)

For completeness, any such dense real-score table supplies $\gg_\eta n^4$ ordered choices of base, pin, second row and starting column realizing the two row changes in both orders with four distinct physical outputs. The restricted-sum localization puts $\gg_\eta n^2$ cells in $P\times(z-P)$, with $P$ a proper bounded-rank progression of size $O_\eta(n)$. Reverse the digit intervals in the second factor so that both use the same generators. Encode the coordinate boxes in mixed radix with bases $8L_i$ for side lengths $L_i$. The injective codes have range $O_\eta(n)$. Put them in a prime field of order between eight and sixteen times the maximum code range, taking the range to include the box endpoints. It has order $\asymp_\eta n$. Equalities between two differences of codes lift coordinatewise, by no wraparound and no carries. Consequently equal code steps in the two factors give equal real score displacements.

The cyclic density lemma applied to the encoded occupied cells gives $\gg_\eta n^4$ tuples $(a,u,b,c)$ with $(a+\{0,b,c\})\times(u+\{0,b,c\})$ occupied and $b,c$ distinct and nonzero. Denote the corresponding real displacements by $d_b,d_c$. They are nonzero and distinct by row-score injectivity. For fixed $a,u,b$, at most one choice of the partner row gives $d_c=-d_b$. Discard those $O(n^3)$ choices. Starting with the output at $(a,u)$, the pin move and its partner give the physical outputs at scores $a'+u'+d_b$, $a'+u'+d_c$, and the same terminal at $a'+u'+d_b+d_c$, where $a',u'$ are the base real scores. The intermediate outputs occur also at the shifted columns of the *base* row. Injectivity of the output labels identifies the same point names on both legs. Each partial change of row is therefore defined where it is used. [Nine-cell density lemma](../rail-cap-and-rebase/RailCapAndRebase.md) · [Furstenberg–Katznelson](https://doi.org/10.1007/BF02790016)

## Remaining implication and verification

For Erdős the missing implication is that positive density and the global cap force a useful regularity on **whole original four-mark lines**. For example, $o(n)$ fixed two-base pairs of involutions accounting for a positive fraction of $\delta n^2$ original lines would contradict Section 1 by summing its $O(n)$ bound per pair (with the relevant bases avoided). A reversible matching on the transfers of one frame has no such consequence, even when every edge has a mate. The near-quadratic digit family has density tending to zero and tests the strength required of any extraction.

For Green the missing implication is to produce a rich row with a nonzero cubic from the original fixed-density, bounded-cap hypothesis, or to control many rows having independently varying axes. The cap bounds the multiplicity of each individual $J(U)$ when axes differ. It supplies no lower bound here on the number of equal joins. A further open step is to derive the row rank bound from a positive density of original triples. One may initially retain one ordered triple per qualifying line at a cost of at most $K(K-1)$ in the pair count. Choosing three disjoint point roles by random coloring also costs only a constant. Neither choice establishes the rank condition.

The projective classification, cubic factorization, Bézout arguments, generic extension and density conclusions above are paper proofs. The Python checker uses exact rational and prime-field arithmetic. Thirteen supporting Lean declarations verify the cubic identity on actual bilinear secants, Vieta and syzygy identities, the join relation on a spanning set of columns, the matrix and slope identities and translation composition. All passed kernel replay and an axiom audit with Lean 4.33.1. Neither original conjecture has a proof in this package. [Lean support](SecondBaseRowCubics.lean) · [Reproducible receipt](second-base-row-cubics-verification.json)

Run the fixtures from this directory with Python 3.

    python3 -B check_second_base_rows.py

The companion directories in the checkout or download supply the three original fixture helpers. To reproduce the Lean receipt, use the pinned formal-conjectures checkout with its Mathlib cache, the upstream checker data specified in the receipt, and the Lean toolchain on PATH.

    python3 audit_support.py --replay-only /path/to/formal-conjectures /path/to/checker /tmp/lean-replay.json SecondBaseRowCubics
