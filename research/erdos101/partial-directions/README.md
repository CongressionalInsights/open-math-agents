# Partial direction graphs with a planar endpoint

Let $U\subset\mathbb R^3$ have at most $Cn$ points and at most $K$ on any affine line. Let $D\subset\mathbb{RP}^2$ contain at most $Cn$ allowed directions, with at most $k$ on any projective line. Join distinct $a,b\in U$ if $[a-b]\in D$. For every affine plane $\Pi$, the number of allowed ordered pairs with an endpoint on $\Pi$ is $o_{C,K,k}(n^2)$, uniformly in $U,D,\Pi$. The same proof for pairs crossing from $\Pi$ to its outside works without a cap on projective lines in $D$.

This allows a dense edge family to be pruned of any bounded number of planar endpoint sets, including those chosen from the configurations. If a hypothetical dense graph is pruned to minimum degree $\Omega(n)$ by deleting low-degree vertices, the remaining vertex set has linear size and every affine plane contains $o(n)$ of its vertices. Indeed each of the surviving vertices in a plane contributes $\Omega(n)$ incidences to allowed pairs with a planar endpoint. The unrestricted graph bound would have to address this nonconcentrated case. A [geometric realization](Bicliques.md) shows why simply excluding a fixed complete bipartite graph cannot do this, even in the original row-pair lift.

## Linear directions and common neighbors

A single allowed direction contributes at most $(K-1)|U|$ ordered pairs, since for a fixed endpoint $a$ all the other endpoints in that direction are on the one affine line through $a$. Directions of segments lying in $\Pi$ belong to one projective line, so pairs with both endpoints in $\Pi$ cost $O_{C,K,k}(n)$.

For two distinct base points $a,b$, a common neighbor $w\notin ab$ specifies the plane $abw$. This plane's projective direction line contains both $[w-a]$ and $[w-b]$. At most $k^2$ such ordered choices are possible per plane, and each pair of directions gives at most one $w$ by intersecting rays through $a,b$. Collinear common neighbors contribute at most $K$. Thus $\Omega(n)$ common neighbors require $\Omega_k(n)$ distinct planes in the pencil, rather than concentrating in a few planes.

For three noncollinear base points, take coordinates placing them at $0,(1,0,0),(0,1,0)$. A common neighbor $(x,y,z)$ with $z\ne0$ contributes three directions which in the chart with last coordinate one are
$$
 (x/z,y/z),\qquad (x/z-1/z,y/z),\qquad (x/z,y/z-1/z).
$$
The line caps bound the number of these corners starting at a given direction by a constant, but this still allows linearly many common neighbors. The planar endpoint estimate below uses the additional fact that one whole endpoint class lies in a single plane.

## A fixed-plane inverse bound

Apply an affine change of coordinates sending $\Pi$ to $z=0$. Let $A\subset\mathbb R^2$ be its marks. Let $D_0\subset\mathbb R^2$ be the allowed directions not parallel to $\Pi$, in the chart $[q_x:q_y:1]$. Write a point outside $\Pi$ as $b=(b_\perp,z_b)$, where $z_b\ne0$. Its neighbors in $A$ are exactly the members of $A$ obtained by evaluating the map
$$
 q\longmapsto b_\perp-z_b q,\qquad q\in D_0.
$$
If the number of crossing pairs were at least $\delta n^2$ for fixed $\delta>0$, bounded class sizes would give $\gg_{\delta,C}n$ distinct points $b$, each realizing at least $c(\delta,C)n$ matches.

Choose a real linear functional $\ell$ on the horizontal plane which is injective on $A\cup D_0$, and for which the parameter points
$$
 (z_b,\ell(b_\perp))
$$
are all distinct. Also require it to preserve noncollinearity of every triple of $b$'s whose heights are not all equal. This is possible for triples of that type: if the projected determinant vanishes for every $\ell$, then
$$
 (z_{b_2}-z_{b_1})(b_{3,\perp}-b_{1,\perp})
 -(z_{b_3}-z_{b_1})(b_{2,\perp}-b_{1,\perp})=0 .
$$
Since at least two heights differ, this would make the original three points collinear. All the exclusions on $\ell$ are finitely many proper linear conditions. [Lean checks of the determinant and coordinate identities](PlaneProjection.lean)

We now have $\gg_{\delta,C}n$ distinct affine graphs
$$
 y=\ell(b_\perp)-z_b x
$$
with $\gg_{\delta,C}n$ incidences each in the Cartesian square of $\ell(A)\cup\ell(D_0)$. The side length of this square is $\Theta_{\delta,C}(n)$. The quantitative rich-line theorem of Petridis, Roche-Newton, Rudnev and Warren applies, with both the relative richness and the ratio of the number of graphs to the side length bounded below. It gives a linear-sized parallel or concurrent subfamily. [Theorem 2.3](https://arxiv.org/abs/1911.03401)

A concurrent family has distinct slopes, and its parameter points lie on a line with varying height. By the generic projection choice, every triple in that family is already collinear in space. The cap $K$ excludes this outcome for large $n$.

A parallel family has common height $z\ne0$. Its intercepts $b_\perp$ are distinct and belong to a set $B$ of size $O_C(n)$. Each of its linearly many members still supports linearly many original matches $(a,q)\in A\times D_0$ satisfying $a+zq=b_\perp$. If $M$ counts these matches, Cauchy–Schwarz and mixed additive energy give
$$
 M^2\le |B|E(A,zD_0)
      \le |B|\sqrt{E(A) E(D_0)} .
$$
Here $E(X)$ counts equal sums of two elements of $X$. The mixed-energy inequality follows by applying Cauchy–Schwarz to difference multiplicities, and a nonzero scalar preserves energy.

For any set of at most $Cn$ points with bounded affine line occupancy, $E(A)=o_{C,K}(n^3)$ uniformly. Indeed, energy at least a fixed multiple of $n^3$ would give a subset of size $\gg n$ with bounded doubling by Balog–Szemerédi–Gowers. The torsion-free Freiman theorem puts that subset at fixed positive density in a proper generalized arithmetic progression of bounded rank and size $O(n)$. A longest side tends to infinity and has a fiber with at least the overall density. Szemerédi's theorem finds $K+1$ terms on that fiber, giving distinct collinear marks. The steps are uniform in the coordinates and the generated additive group is torsion-free. The trivial bound $E(D_0)=O_C(n^3)$ suffices for the other factor. Thus $M=o(n^2)$, contradicting the many rich matches. [Tao and Vu, *Additive Combinatorics*](https://doi.org/10.1017/CBO9780511755149)

## Consequence for the live transversal branch

In the [opposite-vertex lift](../transversal-cones/README.md), the original planar set has $n$ marks and maximum occupancy $k$. For each fixed base mark $p$, there are at most $(k-2)n$ row-pair lifts with line cap $k(k-2)$. The allowed directions are marks of the original set in a projective chart and still have cap $k$. A marked complete quadrilateral with $p$ as one of its opposite vertices gives one allowed difference. The lift-pair labels determine the quadrilateral.

Consequently, even allowing a different family of boundedly many affine planes for each base $p$, the quadrilaterals with one of the row-pair lifts in such a plane number $o_k(n^3)$ for a fixed bound on the number of planes. The fixed-$p$ estimate is uniform, so summing over all $n$ choices of $p$ preserves the saving. For example this eliminates quadrilaterals incident to a row pair drawn from a bounded number of signed horizontal gap values in the chart, since the last lift coordinate is the reciprocal of that gap.

The exact transversal and noncollinear-witness children of [PR #47289](https://github.com/lefttosolve2/open-math-agents/pull/47289) remain open. No argument here provides a plane capturing a positive fraction of the allowed pairs, or bounds the unrestricted nonplanar direction graph. The incidence and energy estimates are paper arguments.
