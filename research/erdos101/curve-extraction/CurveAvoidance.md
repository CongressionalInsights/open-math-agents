# How much curve concentration can nearly quadratic examples avoid?

For every function $g:\mathbb N\to\mathbb R$ tending to infinity, there are arbitrarily large planar configurations, indexed by $j\to\infty$, with these simultaneous properties. Writing $n_j$ for their sizes, no five are collinear, the number of four-point lines is at least $n_j^{2-o(1)}$, and **every** nonzero polynomial in two variables of degree at most $j$ vanishes on at most $g(n_j)$ of the points. The points can have integer coordinates. The [grid bound](README.md) also gives $o(n_j^2)$ four-point lines for this same sequence. Thus these examples test an inverse statement at nearly quadratic counts. They do not satisfy the fixed positive density needed for a counterexample to Erdős #101.

## A projection preserving both incidences and interpolation rank

Let $P$ be any finite set in $\mathbb R^D$ with at most $q$ values in each coordinate. Fix $d\ge1$ and $b=\binom{d+2}{2}$. One can choose an affine map to the plane, injective on $P$ and preserving every noncollinear triple, such that each degree-at-most-$d$ curve in its image contains at most $q^{b-2}$ marked points.

For any list of $b$ affinely independent source points, a suitable affine map sends them to the triangular grid $(i,j)$ of nonnegative integer pairs with $i+j\le d$. No nonzero polynomial of total degree at most $d$ vanishes on this grid. Restrict to $y=0$ to obtain a univariate polynomial with $d+1$ roots, hence a factor $y$; divide by $y$ and translate the remaining rows down by one to apply induction. The base case is a constant at a single point. Thus the evaluation determinant of the $b$ monomials on the $b$ projected points is a nonzero polynomial in the affine map's coefficients. Avoid its zero set for every such list. Also exclude point collisions and lost noncollinear triples by the corresponding nonzero polynomials (for each independent triple some affine map sends it to a triangle). There are finitely many conditions. Integer choices for the map are available because the integer lattice is Zariski dense.

If a nonempty subset of projected points lies on a curve of degree at most $d$, its preimage can therefore have affine dimension at most $b-2$. In an affine flat of dimension $r$, projection onto a suitable set of $r$ coordinate axes is injective, by choosing a nonsingular minor of a direction basis. The flat then contains at most $q^r$ points of $P$. This also covers $D<b-1$, when that rank bound is automatic. The polynomial argument allows real or complex curve coefficients. Curve degree and the curve's coefficients need not be fixed before choosing the projection; the determinant condition handles every curve of the specified degree at once.

## The two-sphere family, with the grid width chosen first

Fix integers $M\ge2$ and $D\ge2$. In the integer box $\{0,\ldots,M-1\}^D$ choose a common squared norm $r$ with a fiber $U$ of size $u\ge M^D/(DM^2+1)$. Among ordered distinct pairs $p,q\in U$, choose a positive squared distance $\ell$ occurring at least $u(u-1)/(DM^2)$ times, taking $D$ large enough that $u\ge2$. Include all of $U$ and all outer endpoints $2p-q$ arising from these pairs. The resulting set $P$ lies on the spheres of squared norms $r$ and $r+2\ell$, since $\|2p-q\|^2=r+2\ell$. Each line meets each sphere in at most two points. For each selected pair the four distinct points $2p-q,p,q,2q-p$ lie on one line. At most two selected ordered pairs produce the same line, since that line has only two points on the inner sphere. This is the two-sphere construction of Solymosi and Stojaković. [Original paper](https://doi.org/10.1007/s00454-013-9526-9)

Let $n=|P|$ and $L$ be its number of four-point lines. Each coordinate has at most $3M$ values, so

$$
 \frac{M^D}{DM^2+1}\le n\le(3M)^D,\qquad
 L\ge\frac{u(u-1)}{2DM^2}.
$$

For fixed $M$ and growing $D$, these bounds give
$\liminf \log L/\log n\ge 2\log M/\log(3M)$.
The right-hand side tends to two as $M\to\infty$. If instead $M=2^D$, then $\log n=\Theta(D^2)$ and $\log(3M)=O(D)$. The grid theorem yields $L=O(n^2/\log n)$ in that choice of parameters.

For the claimed slowly growing cap, choose $M_j\to\infty$ (for instance $M_j=j+2$) and put $b_j=\binom{j+2}{2}$. Holding $M_j,j$ fixed, take $D_j$ sufficiently large that all of the following hold:

- $n_j>n_{j-1}$ and $g(n_j)\ge(3M_j)^{b_j-2}$;
- $\log L_j/\log n_j\ge 2\log M_j/\log(3M_j)-1/j$;
- $\log(3M_j)/\log n_j\le1/j$.

These choices exist by the lower bound on $n$ and the preceding limit inferior (the first condition uses $g(n)\to\infty$). Project by the integer affine map for degree $j$. It preserves the points and precisely the collinear triples, hence all four-point lines and the no-five condition. The cap follows from the projection lemma and the upper density bound from the grid theorem.

In particular, taking $g(n)=\log\log(n+3)$ shows that a fixed-degree curve in this sequence can contain three points on at most $O((\log\log n)^2)$ of the four-point lines, by counting pairs on the curve. The construction gives no constant cap independent of $n$ for each degree, and no positive limiting density of four-point lines.
