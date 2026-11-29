# Both marking poles on a curve of fixed degree

**Theorem.** Let $X$ be a set of $n$ real planar points, with at most four on each line. Fix a projective algebraic plane curve $C$ of degree at most $d$. Count four-point lines admitting a marking involution that swaps their marks in pairs and has both distinct fixed points on $C$. There are $O_d(n^{25/13})$ such lines. The fixed points may be considered in the complex projective plane, and the cross-ratios can vary with the line. For a nonsingular conic the sharper bound is $n$. [Conic proof](FixedPoles.md)

A separate argument gives the stronger $O_d(n^{4/3})$ bound for the pole problem. The proof below applies to arbitrary bounded-degree partner curves assigned to marks. [Stronger bound for the cross-ratio relation](TwoCurveMarks.md)

## A curve of potential partners for each point

Fix one mark $p$. For a partner $q$, write $u,v$ for the two distinct fixed points of the marking involution. On the line $pq$ the points $p,q$ are harmonic conjugates with respect to $u,v$. Indeed, in the basis $u,v$ the involution acts as $(x:y)\mapsto(x:-y)$. Conversely, for a given line through $p$ and a given pair $u,v$ distinct from $p$, there is just one such $q$.

All possible partners of $p$ on carriers under consideration lie on some plane algebraic curve $H_p$ of degree at most $D(d)$. To see this, form the incidence set of a line through $p$, two distinct points $u,v$ of $C$ on that line, and the harmonic partner $q$ of $p$ on it. Restrict first to lines which are not components of $C$. Over each line the fiber has at most $d(d-1)$ elements by Bézout and uniqueness of the partner. The pencil of lines has dimension one, so the incidence set and the closure of its projection to $q$ have dimension at most one.

Here the degree bound is uniform in $p$ and the coefficients of $C$. In affine chart coordinates collinearity is a determinant equation. In any injective coordinate on a given projective line, harmonicity is the binary bracket equation $[u,p][v,q]+[u,q][v,p]=0$. There are finitely many standard chart and coordinate-projection choices. These equations, membership in $C$, and the open conditions on distinct points and eligible lines describe constructible sets of bounded complexity depending only on $d$. The condition that a line is contained in $C$ can be tested by vanishing of the $d+1$ coefficients of its binary restriction. Bézout bounds the degrees of the components of each such locally closed set's closure, and linear coordinate projection bounds the degree of its image closure by that of its source. Equivalently one can impose each affine nonvanishing condition $g\ne0$ by adding a variable $w$ with $wg=1$ before projecting. Cover isolated image points by individual lines and add the at most $d$ line components of $C$. This gives the claimed $H_p$. All degree bounds in this argument are over the complex numbers.

## Few four-point lines with partners on curves of bounded degree

The following counting argument applies to any assignment $p\mapsto H_p$ of plane curves of degree at most $D$ to the marks. Assume that for every mark $q$ on a counted carrier there is a different mark $p$ on that same carrier with $q\in H_p$. Harmonic partners satisfy this condition.

Set $M=n^{12/13}$. Call an irreducible complex component of any $H_p$ heavy if it contains at least $M$ marks. For sufficiently large $n$ there are at most $O(n/M)$ distinct heavy components. Otherwise select $m=\lceil2n/M\rceil$ of them. Their union contains at least $mM-D^2\binom m2>n$ marks by Bézout and inclusion–exclusion. No heavy component is a line, by the four-point cap. A nonreal complex line contains at most one real affine point.

For each $p$, fewer than or equal to $DM$ possible partners are outside the union of all heavy components, since $H_p$ has at most $D$ components. A carrier with any such mark is determined by one ordered pair $(p,q)$ of this kind. At most $DnM$ carriers are lost by retaining only those with all four marks on heavy components.

For a remaining carrier, assign each of its marks to one heavy component containing it. Some three marks have assigned components whose union is neither a line nor a cubic. In fact, if there are two different assigned components, choose a triple using both. Each component has degree at least two. If all four have the same component, a line intersects that component in four distinct points, so its degree is at least four. This also handles marks lying on multiple components.

Assign each marked point in the heavy union to just one containing heavy component, so the assigned sets are disjoint. Split each assigned set into blocks of at most $\lceil M\rceil$ points. There are at most $n/\lceil M\rceil$ full blocks and at most one additional block per heavy component, hence $O(n/M)$ blocks in all. For each ordered triple of blocks on eligible components, Theorem 6.1 of Raz, Sharir and de Zeeuw bounds the number of proper collinear triples by $O_D(M^{11/6})$. Each such triple determines its line. Summing over block triples gives
$$
 O_D\!\left(nM+(n/M)^3M^{11/6}\right)=O_D(n^{25/13}).
$$
Smaller $n$ can be absorbed in the constant. Applying this with the harmonic partner curves proves the theorem. The proof uses the published incidence theorem and the argument above on paper. [Raz, Sharir and de Zeeuw, Theorem 6.1 and Corollary 6.3](https://arxiv.org/abs/1504.05012)

Consequently, if $\delta n^2$ four-point lines existed for fixed $\delta>0$ along an unbounded sequence, every fixed-degree curve would miss at least one pole of all but $o(n^2)$ of those carriers, for any choice of marking on each line. This gives a restriction on the location of both poles. The unrestricted R7 configuration has no assumption placing them on a curve.

This restriction is already visible in concrete examples. Fix $r$, $d$, and $0<\varepsilon<1/13$. The prescribed-shape construction gives at least $n^{2-\varepsilon}$ lines of shape $r$. The fraction of these lines whose two poles can both lie on any one degree-$d$ curve is $O_d(n^{\varepsilon-1/13})$, tending to zero even when the curve is chosen after seeing the configuration. [Construction](PrescribedShapes.md)
