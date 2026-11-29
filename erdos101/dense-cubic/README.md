# Fourth points for dense subgraphs of cubic triples

Let $A,B,C$ be disjoint finite sets of smooth real points on one geometrically irreducible real projective plane cubic. Suppose $|A|,|B|\le m$, $|C|\le Km$ and at least $\delta m^2$ pairs $(a,b)\in A\times B$ have a third mark in $C$ on their line. Here $m\ge1$, $0<\delta\le1$ and $K>0$. Let $D$ be any finite set of real points off the cubic that meets all those lines. Then

| Type of cubic | Required number of distinct fourth points |
| --- | --- |
| Smooth or nodal | $\lvert D\rvert\ge c_{\delta,K}m^2$ |
| Cuspidal | $\lvert D\rvert\ge c_{\delta,K,\varepsilon}m^{2-\varepsilon}$ for every $\varepsilon>0$ |

In fact there is a subgraph with $\Omega_\delta(m^2)$ **original** edges, on which every off-cubic point meets at most $O_{\delta,K}(1)$ of the lines in the first two cases, or $O_{\delta,K,\varepsilon}(m^\varepsilon)$ in the last. The constants are uniform in the cubic and the fourth points. Bézout and disjointness of the three classes ensure that distinct selected pairs index distinct lines.

There is also a formulation without preassigned classes. If $m$ smooth marks on the cubic determine at least $\delta m^2$ distinct triple secants met by $D$, use two copies of the same set as the graph shores. Take all six ordered pairs on every selected line. The chord law again gives at most $m$ third marks. An extracted pair belongs to exactly one selected line, and any such line accounts for at most six pairs. The same lower bounds follow with $K=1$.

The earlier $O(n^{77/39})$ estimate already excludes a linear-sized fourth set. Substituting $n=|A|+|B|+|C|+|D|$ in that estimate yields $|D|=\Omega_{\delta,K}(m^{78/77})$ for sufficiently large $m$. The previous quadratic result required a complete grid and a third class of exactly $m$ marks. The improvement here is the coverage bound on a dense subgraph. Its additive input is a graph version of the classical Balog–Szemerédi–Gowers argument. [Earlier incidence estimate](../../research/erdos101/fourth-point/README.md) · [Saturated case and projection lemmas](../../green69/quadrangles/CubicGrid.md)

## Keeping the edges in the additive extraction

Work in any abelian group. Let $E\subseteq A\times B$ have $|E|\ge\delta m^2$, and suppose the sums of its edges lie in a set $S$ with $|S|\le Km$. Put $d=\delta/2$ and $g=d^3/128$. Discard left vertices of degree less than $dm$. At most $dm^2$ edges are lost. For sampling only, pad the right shore to size $m$ with isolated vertices.

Call an ordered pair of remaining left vertices bad if they have fewer than $gm$ common neighbors. For a uniform right vertex $b$, put $X=N(b)$ and let $T(X)$ count bad ordered pairs in $X^2$, including repeats. The surviving edge count gives $\mathbb E|X|\ge dm$. Each bad pair has probability at most $g$ of belonging to $X^2$, so $\mathbb E T(X)\le gm^2$. Some neighborhood therefore satisfies

$$
|X|-\frac{d}{2gm}T(X)\ge dm/2.
$$

In particular $|X|\ge dm/2$ and $T(X)\le(2gm/d)|X|\le(d/32)|X|^2$. Delete vertices from $X$ having more than $d|X|/8$ bad partners in $X$, giving $X'$ of size at least $3|X|/4$. Take $Y$ to consist of right vertices with at least $d|X|/2$ neighbors in the *original* $X$. All vertices of $X'$ still have degree at least $dm$ into the full right shore. Thus the **induced original edge count** satisfies

$$
e(X',Y)\ge dm|X'|-(d/2)m|X|\ge dm|X|/4\ge d^2m^2/8.
$$

For every $x\in X'$ and $y\in Y$, at least $d|X|/4$ neighbors $z\in X$ of $y$ form a good pair with $x$. Each gives at least $gm$ choices of a common neighbor $w$. Thus the pair has at least $d^2gm^2/8$ three-edge walks $x,w,z,y$. Given $x,y$, the labels $(x+w,z+w,z+y)$ determine $w,z$. Their alternating sum is $x+y$. Choosing one pair for each distinct endpoint sum therefore gives

$$
 |X'+Y|\le \frac{|S|^3}{d^2gm^2/8}\le Lm,\qquad L=1024K^3d^{-5}.
$$

Each shore has size at least $sm$ for $s=d^2/8$, since the opposite shore has size at most $m$. Plünnecke's inequality gives $|X'+X'|\le |X'+Y|^2/|Y|$ and $|Y+Y|\le |X'+Y|^2/|X'|$. Since $|X'|\,|Y|\ge e(X',Y)\ge sm^2$, both doubling constants are at most $L^2/s$. The Green–Ruzsa theorem puts each shore inside a proper coset progression of bounded dimension and size $O_{\delta,K}(m)$. Generate one subgroup $H$ from the steps of both progressions and their finite subgroups. Its torsion-free rank is $O_{\delta,K}(1)$, and the two shores lie in two translates of $H$. Their retained edges are precisely the ones counted above. For the graph argument compare Ben Green, *Additive Combinatorics*, Lemma 6.4.1 and its three-walk proof. [Green and Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198) · [Petridis on Plünnecke's inequality](https://arxiv.org/abs/1101.2532)

## Smooth and nodal cubics

The chord law puts the restricted sumset in $\kappa-C$ for a fixed $\kappa$. Apply the extraction to the selected edges. On a smooth cubic, projection from a real off-cubic center with a split three-point fiber has an irreducible residual correspondence of product degree four whose normalization has genus at least two. After translating its coordinates, the extracted pairs lie in $H\times H$. Uniform Mordell–Lang bounds their number by $c(2,4)^{1+2\operatorname{rank}H}$. A center with no split fiber covers none of the selected lines. [Proof of the projection statement](../../green69/quadrangles/CubicGrid.md) · [Gao, Ge and Kühne, Theorem 1.1](https://doi.org/10.5802/pmihes.26)

For a node, identify the complex smooth group with the multiplicative group. Projection gives a residual correspondence with bidegree $(2,2)$ and no torus coset component, as proved in the saturated case. The exclusion uses the fact that projection identifies the two branches of the node. After scaling the two coordinates, its torus equation $P(x,y)=0$ has support in $[0,2]^2$ and the selected pairs belong to $H^2$. Here $H$ can have positive rank, so a bound for roots of unity alone would be insufficient. [Nodal projection argument](../../green69/quadrangles/CubicGrid.md)

For each solution, partition the at most nine nonzero monomial terms of $P$ into minimal vanishing subsums. Fix such a partition. In each block divide by one term and move it to the other side. The other monomial ratios, with coefficients kept outside the unknowns, form a nondegenerate solution of a linear equation in a multiplicative group. The ratio tuple is the image of $H^2$ under a homomorphism, hence has rank at most $2\operatorname{rank}H$. The Evertse–Schlickewei–Schmidt theorem bounds its number of values uniformly in the coefficients. A block of size two fixes its one ratio directly. Multiplying the bounds for the finitely many blocks bounds the number of joint ratio tuples. [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

The within-block exponent differences span rank two for any partition realized by a solution. Otherwise their common kernel contains a one-dimensional subtorus. Translating it through that solution would preserve each block sum at zero and put an entire torus coset on the residual curve. Two independent differences now fix two monomial characters of $(x,y)$ once the ratios are specified. The corresponding power map on the two-dimensional complex torus has kernel of size the absolute determinant, at most eight since both rows lie in $[-2,2]^2$. There are only boundedly many partitions, giving $O_{\delta,K}(1)$ extracted pairs per center. Summing the two projection bounds over the fourth centers proves the first row of the table.

## The cusp

Move the real cusp to $[0:1:0]$ and its tangent to $Z=0$. Its equation has the form $cYZ^2+F_3(X,Z)=0$, where $c\ne0$ and the coefficient of $X^3$ is nonzero by irreducibility. This follows by expanding at the cusp and using the double tangent. Affine coordinate changes remove the quadratic, linear and constant terms from the resulting cubic graph and scale its leading coefficient, giving $y=x^3$. All smooth marks are now finite; the parameter is the additive coordinate since the three roots cut out by any triple secant sum to zero.

In this torsion-free group the extracted coset progressions are ordinary proper arithmetic progressions of bounded dimension, each with every side length $O_{\delta,K}(m)$. Here and below, arithmetic progressions of multiple dimensions mean generalized arithmetic progressions. For an affine fourth center $(u,v)$, a secant with parameters $a,b,-a-b$ gives
$$
(u-a)(u-b)(u+a+b)=u^3-v\ne0.
$$
For this fixed center, all three factors lie in one progression of bounded dimension and maximum side length $O_{\delta,K}(m)$. Indeed, write the original progressions with offsets $a_0,b_0$, take both lists of steps with signed coefficient intervals, and adjoin the three offsets $u-a_0,u-b_0,u+a_0+b_0$ with coefficients zero or one. Shifting signed intervals into nonnegative intervals gives the usual progression form.

Chang's factorization bound for a fixed nonzero complex number and a fixed number of factors in such a progression gives $O_{\delta,K,\varepsilon}(m^\varepsilon)$ ordered factorizations. Her bound is uniform in the generators and the target and does not require properness of this larger progression. The first two factors recover $a,b$. [Chang, Proposition 3 and Remark 1](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf)

For a point at infinity of slope $\sigma$, the secant condition is $a^2+ab+b^2=\sigma$. Distinct real $a,b$ give $\sigma>0$. Factor the left side as $(a-\omega b)(a-\bar\omega b)$ for a primitive cube root $\omega$. The ordered factors determine $a,b$ since $\omega\ne\bar\omega$. They both lie in a bounded-dimensional complex progression, using the first progression's steps, both scaled copies of the second progression's steps, and the two offsets. The same result with two factors applies. A vertical line has at most one finite point on this graph. This proves the second row, including all projective fourth centers.

## What remains open

These estimates require that the three classes already lie on the same irreducible cubic. Erdős #101 still needs a way to handle lines for which no such support has been identified. Desk note #319654 reports unrestricted fixed-cross-ratio constructions with $N^{2-o(1)}$ four-point lines. The exponent improvements here concern the fourth-point cost under the cubic hypothesis. [Erdős #101](https://lefttosolve.com/p/Erdos101.erdos_101)

For Green #69 the formal quadrangle implication on the fork requires concurrence of the three opposite connectors. The ten-point variant lists two curve-support leaves, the proved density-at-least-$4/25$ leaf and the remaining low-density leaf. None of those statements, the two parent reductions or the root gives the required quadrangle and concurrence as hypotheses. A deduction that a concurrent quadrangle must occur remains missing, and the finite rational fixture shows why the six side triples alone cannot supply it. [Exact implication and fixtures](../../green69/quadrangles/README.md) · [Live ten-point variant](https://lefttosolve.com/p/Green69.green_69.variants.elekes_szabo)

## Verification

Lean checks the full graph extraction through simultaneous small doubling in `DenseCubic.dense_pairs_small_doubling`. With $d=\delta/2$ it returns subsets, at least $d^2m^2/8$ edges in their intersection with the input graph, unrestricted sumset size at most $Lm$, and doubling at most $L^2/(d^2/8)$ on both shores. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. From the project's pinned Lean 4.33.1 formal-conjectures checkout, run `lake env lean /absolute/path/to/DensePairs.lean`. The coset-progression and cubic deductions above are paper proofs invoking the cited theorems. [Lean proof](DensePairs.lean)
