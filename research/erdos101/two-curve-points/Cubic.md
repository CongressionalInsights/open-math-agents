# Compositions of secant correspondences on a cubic

Let $C$ be an absolutely irreducible real plane cubic, and let $B$ be its smooth projective normalization. Write $A$ for the smooth marked points of $C$, viewed on $B$, and $Q$ for the marks outside $C$. A real irreducible cubic is absolutely irreducible since any nonreal complex components would come in a conjugate pair, leaving a real factor. A line through the possible marked singularity accounts for $O(n)$ carriers. Work over $\mathbb C$ for degrees, ramification and multiplicity, then over $\mathbb R$ for incidences.

## A degree-two cover for each center

As in the [earlier cubic argument](../fourth-point/CubicCorrespondence.md), exclude centers on the at most nine smooth flex tangents or the at most two singular branch tangents. This excludes $O(1)$ centers by no-five collinear and costs $O(n)$ counted lines, since a secant through a fixed center is determined by any one of its marked points on the cubic. For each remaining $p$, projection from $p$ gives a finite map $f_p:B\to\mathbb P^1$ of degree three with simple branching. Indeed a ramification index of at least three would force one of the excluded lines, and two points of index two cannot share a degree-three fiber. The genus of $B$ is $g=0$ or $1$, so there are $2g+4$ branch fibers by Riemann–Hurwitz. Each has the form $a+2b$ with $a\ne b$.

Let $\Gamma_p\subset B^2$ be the closure of the pairs $(x,y)$ of distinct points in the same fiber of $f_p$. Its projections both have degree two. It is smooth and irreducible: at the pair $(a,b)$ from a branch fiber, the local equation is $z=w^2$, so a single component already uses both sheets of the first projection. At an off-diagonal pair, at least one of the two points is unramified for $f_p$, so the fiber-product equation is smooth there. At a diagonal limit point, the residual equation at simple ramification is $z=-w$, also smooth. In fact the branch locus $D_p$ of the first projection is exactly the set of companions $a$ in the branch fibers $a+2b$. At the other two points $(b,a)$ and $(b,b)$ of the correspondence above that fiber, projection to the first coordinate is unramified by those same local equations. Symmetry gives $D_p$ for the second projection as well. At most two points of $B$ map to singularities, so $D_p$ contains at least two smooth points of the original cubic.

## Recovering a center from possible branch points

For a smooth point $a\in C$, every center $p$ for which $a\in D_p$ lies on a line through $a$ tangent at another smooth point, or on the line through $a$ and the singular point if present. There are at most six tangency points on smooth $C$ from $a$, counted by intersecting $C$ with the polar of $a$, a degree-two curve. The polar is nonzero: a zero directional derivative in characteristic zero would make the cubic a homogeneous polynomial in only two variables, splitting it over $\mathbb C$. Irreducibility and degree then let us apply Bézout. Thus $a$ gives a list of at most seven candidate lines.

Lists for two distinct smooth companions $a,a'$ have no common candidate line. A line tangent at a smooth point other than $a$ uses two intersection multiplicities there and one at $a$. If it also contains $a'$ distinct from that tangency, its total multiplicity is at least four. If it contains $a'$ at the tangency, it cannot be tangent at a second point other than $a'$. A line through the singularity and $a$ also uses all three multiplicities and cannot contain another distinct smooth point. These arguments exclude all ways a line could belong to both lists.

It follows that given any set of $K$ points of $B$, the number of possible centers $p$ with $D_p$ contained in this set is at most $49\binom K2$. Choose two smooth companions and intersect the two lists of distinct candidate lines. In particular, for each fixed center, there are $O(1)$ other centers with the same branch locus.

## Composition and its multiplicity

For an ordered pair $p,q$ of remaining centers with $D_p\ne D_q$, form the fiber product of $\Gamma_q$ and $\Gamma_p$ over the coordinate $x$ to obtain triples $(x,y,z)$ with $(x,y)\in\Gamma_q$ and $(x,z)\in\Gamma_p$. The corresponding two degree-two function field extensions over $\mathbb C(B)$ are distinct, since their branch loci differ. They are linearly disjoint, giving an irreducible degree-four cover over $x$. The finite maps of smooth curves used in the fiber product are flat, so every component dominates the base and every fiber-product point lies on its reduced irreducible curve.

Let $H_{p,q}\subset B^2$ be the image in $(y,z)$. The map of curves to that image is birational. Generically $x$ is the unique intersection in the plane of the lines through $(q,y)$ and $(p,z)$. If both lines are the same, they must equal the line $pq$ and $y,z$ lie on it. There are only finitely many such points of $B$, whereas both $y,z$ vary. The normalization of $H_{p,q}$ can therefore be used to count the branching of either projection of this fiber product.

The projection onto $y$ factors as a cover of degree two to $\Gamma_q$, followed by its degree-two projection to $y$. Consequently its branch locus contains all of $D_q$, since ramification indices multiply. The first cover can branch only above the preimages in $\Gamma_q$ of $D_p$ under its projection to $x$. This follows from preservation of being unramified under base change away from those points. There are at most $2|D_p|$ points above $D_p$. Their images in $y$ together with $D_q$ give at most $18$ possible branch points in $y$. Symmetrically its branch locus in $z$ contains $D_p$ and has at most $18$ points. The preceding recovery bound applied to these two branch loci gives $O(1)$ ordered pairs $(p,q)$ per distinct curve $H_{p,q}$.

Each projection of $H_{p,q}$ has degree at most four, since each step of the secant relation makes at most two choices. Embed $B$ by degree one if rational and by degree three if smooth elliptic. In the Segre embedding of $B^2$ the curves $H_{p,q}$ have degree at most 24 by adding the pullbacks of the two hyperplane classes.

## Counting common inputs

Let $d(x)$ count the centers $p$ for which some distinct $z\in A$ has $(x,z)\in\Gamma_p$. Then $I=\sum_{x\in A}d(x)$ bounds the number of desired lines with at least two smooth marks on the cubic. For $p,q$ with equal branch locus and for $p=q$, there are $O(n)$ ordered pairs of centers, so their contribution to $\sum_x d(x)^2$ is $O(n^2)$.

For any other ordered pair, a common input $x\in A$ supplies some $(y,z)\in (A\times A)\cap H_{p,q}$. Apart from the at most three smooth marked points on the fixed line $pq$, no two inputs can supply the same pair, by the intersection argument above. Therefore $\sum_x d(x)^2$ is at most $O(n^2)$ plus a constant times the incidence count between $A\times A$ and the distinct curves $H_{p,q}$.

Apply a generic real linear projection to a plane, preserving distinct grid points, the incidences, and the distinctness of the curves. One may choose a center of codimension three missing each curve, the lines between listed points, and the joins of each nonincident listed point to each curve. To keep the curves distinct, include a witness point on each curve avoiding the other curves, as in the [earlier projection argument](../fourth-point/CubicCorrespondence.md). The projected plane curves are irreducible of degree at most 24. Bézout bounds pairwise intersections by 576, so 577 distinct points determine at most one curve. This supplies $k=577$ degrees of freedom for Pach–Sharir. For at most $n^2$ points and $n^2$ curves the theorem gives
$$
 O\left((n^2)^{k/(2k-1)}(n^2)^{(2k-2)/(2k-1)}+n^2\right)
 =O(n^{3-1/1153}).
$$
Finally $I^2\le |A|\sum_x d(x)^2$. This yields $I=O(n^{2-1/2306})$. The $O(n)$ exceptional lines fit the same bound. [Pach and Sharir](https://doi.org/10.1017/S0963548397003192)
