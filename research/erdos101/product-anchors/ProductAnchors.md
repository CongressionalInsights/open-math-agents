# How many four-point lines can two rounds of anchor reconstruction support?

There are arbitrarily large planar sets of $N$ targets and disjoint anchors such that

- no five points of their union are collinear,
- every target is witnessed by two distinct chords through four distinct anchors,
- there are at most $8\sqrt N$ anchors,
- two straightedge rounds starting with only $16N^{1/4}$ of those anchors recover **every** target, and
- the targets determine $N^{2-o(1)}$ four-point lines.

Here a straightedge round draws lines through known pairs and adjoins their finite intersections. Thus even two-round reconstruction from $16N^{1/4}$ seeds cannot imply an upper bound $O(N^{2-\varepsilon})$ for any fixed positive $\varepsilon$. For this product construction, the number of four-point lines divided by $N^2$ still tends to zero, uniformly over its base sets. The lower construction uses the Solymosi–Stojaković example. The uniform upper bound uses additive combinatorics. The case of arbitrary planar point sets remains open. [Erdős problem 101](https://www.erdosproblems.com/101)

## Constructing the anchors

Take any $m$-point set $A$ in a finite-dimensional real vector space with no five collinear, $m\ge4$. Use four separate copies of its ambient space as coordinate blocks. The target layer at tag zero is $V=A^4$, of size $N=m^4$. Tags are extra real coordinates.

Choose two independent tag axes $e_1,e_2$. For each $j=1,2$, put copies of the following points in the middle layer, allowing $a,b,c,d$ to range independently over $A$.

$$
  ((2a,2b,0,0),e_j),\qquad ((0,0,2c,2d),-e_j).
$$

Matching the left pair of blocks with the right gives midpoint $((a,b,c,d),0)$. The two joins for $j=1,2$ are distinct because their tag directions differ. This uses $4m^2$ middle anchors.

For each of the four middle layers with tag $t$, take two new private tag axes $f_{t,1}, f_{t,2}$. To generate its middle point with designated block entries $2a,2b$ (the same construction applies to the last two blocks), take the join from the point with just entry $4a$ in the first relevant block at tag $t+f_{t,i}$ to the point with just entry $4b$ in the second relevant block at tag $t-f_{t,i}$. Its midpoint is the desired middle point. The two choices of $i$ give distinct joins. These seeds occupy 16 layers of size $m$ each. Let $B$ be their union with the middle anchors. Then $|B|=4m^2+16m\le8m^2$.

On any line with varying tag, some tag coordinate varies injectively and takes only the values $-1,0,1$ on our configuration. That line contains at most three selected points. On a line with constant tag, some data block varies injectively. Its points in that layer project to a scaled copy of $A$ in the varying block, giving at most four. This proves no five in the full union. A line through two anchors consequently contains at most two targets.

Finally take a real linear projection to the plane preserving distinct points and every noncollinear triple of this finite union. Such projections exist. For every noncollinear triple the determinant of its two projected differences is a nonzero polynomial in the projection entries, since one can map those independent differences to the two coordinate axes. Point collisions can likewise be excluded. Avoiding finitely many proper polynomial zero sets suffices. The projection preserves all specified midpoint identities, the distinct witness lines, and the exact incidence count. All reconstructed intersections are finite.

## The nearly quadratic lower bound

Use base sets $A$ with $m^{2-o(1)}$ lines carrying four points in arithmetic progression. Here is the counting argument for this property of the Solymosi–Stojaković two-sphere construction. In the integer box $\{0,\ldots,M-1\}^d$, $M=2^d$, choose a squared-norm fibre $U$ of size at least $M^d/(dM^2+1)$. Among ordered distinct pairs $p,q\in U$, some positive squared distance $l$ occurs at least $|U|(|U|-1)/(dM^2)$ times. Form $A$ from $U$ and all $2p-q$ for those ordered pairs. These added points have squared norm $r+2l$ if $r$ is the squared norm on $U$. Each real line meets each of the two spheres in at most two points. The line for a chosen pair carries precisely the four-term progression $2p-q,p,q,2q-p$. At most two ordered pairs yield any one such line, since its two inner points are determined. The box containing $A$ has at most $(3M)^d$ lattice points. Taking logarithms, the line count has logarithm at least $2d\log M-O(d+\log d)$, while $\log m\le d\log M+O(d)$. This gives the asserted exponent as $d\to\infty$. [Solymosi and Stojaković](https://doi.org/10.1007/s00454-013-9526-9) · [Lean source for the base construction](https://github.com/Jwolf52/open-math-agents/blob/c20279342c6b3958160c30ea1865b7a8df503385/research/erdos101-rainbow/Spheres.lean)

Choose one orientation on each base progression. Given an ordered choice of four base progressions, take their four coordinatewise terms in $A^4$. They form a four-term progression on a target line. That line determines the four original lines by projection onto its blocks. Thus $L$ base progression lines give at least $L^4=N^{2-o(1)}$ target lines. For the project's rainbow formulation, color targets independently with four colors. In expectation $24/4^4$ of the lines are rainbow, so fix a coloring attaining at least that fraction. If there are $R$ such lines, remove first-color points incident with fewer than $R/(2N)$ of them from the color class and discard their lines, keeping the ambient target set fixed. This costs at most $R/2$ lines and does not change any surviving first-color degree, since a rainbow line has just one first-color point. This gives the degree and density hypotheses with $\eta_N=R/(2N^2)$ and fixed anchor budget $K=64$. The density can tend to zero.

## Why these examples still fall short of quadratic density

First, uniformly for finite no-five sets $A$ of size $m\to\infty$, their additive energy

$$
 E(A)=\#\{(a,b,c,d)\in A^4:a-b=c-d\}
$$

is $o(m^3)$. Otherwise the Balog–Szemerédi–Gowers theorem yields a subset of at least $c m$ elements with doubling constant at most $C$, where $c,C$ depend only on the assumed positive energy density. The torsion-free Freiman theorem puts that subset inside a proper generalized arithmetic progression of bounded rank and size $O_C(m)$. These theorems apply in the finitely generated torsion-free group spanned by the points. The subset has positive density in the progression. A longest side tends to infinity, and one fibre along that side has at least the overall density. Szemerédi's theorem on that integer interval gives a nonconstant five-term arithmetic progression. Properness makes its five images distinct, contradicting no five collinear. All bounds are independent of ambient dimension. [Tao and Vu, *Additive Combinatorics*](https://doi.org/10.1017/CBO9780511755149)

Consequently, uniformly for all real $s\ne0,1$, there are $o(m^2)$ ordered pairs $x,y\in A$ for which $(1-s)x+sy\in A$. Indeed if there are $H$ pairs, Cauchy–Schwarz on their at most $m$ distinct sums gives $H^2/m\le E((1-s)A,sA)$. Here mixed energy counts equal sums from two sets. It is at most the geometric mean of the individual energies by Cauchy–Schwarz applied to their difference multiplicities. Both individual energies equal $E(A)$, since scaling by a nonzero real is injective.

For distinct $s,t\notin\{0,1\}$, let $r(s,t)$ count ordered distinct $x,y\in A$ for which both $x+s(y-x)$ and $x+t(y-x)$ belong to $A$. The preceding uniform bound gives $\max r=o(m^2)$, interpreting the maximum as zero if there are no such pairs. Also $\sum r\le2m(m-1)$. Given $x,y$, their line has at most two other marked points, which have at most two orderings. Only finitely many shapes occur.

Now choose an ordered quadruple of distinct collinear points in $A^4$. Once its first two points are fixed, the affine parameters $s,t$ of the other two are the same in all varying blocks. If all four blocks vary, the count is at most

$$
  \sum_{s,t} r(s,t)^4
  \le (\max r)^3\sum r
  =o(m^8).
$$

For exactly $k=1,2,3$ varying blocks the count is at most $\binom4k m^{4-k}\sum r^k=O(m^{4+k})$, using $r\le m^2$. Summing gives $o(m^8)=o(N^2)$. Generic projection preserves this bound. It also applies to any subset of positive density in the product, with its own size as denominator. Extending the argument to arbitrary recovered configurations would require proving an analogous restriction on their affine parameters. Reconstruction alone supplies no independent coordinate blocks.

## Finite check

The [integer-coordinate check](check_product_anchors.py) uses $A=\{0,1,2,3\}$ and a fixed integer projection. It verifies every specified intersection, counts 520 four-point target lines on 256 targets, and checks all pair-determined lines of the 384-point union for the no-five condition. The asymptotic arguments above are paper proofs.

To reproduce the finite check from this directory, run `python3 check_product_anchors.py` with Python 3.9 or later and assertions enabled.
