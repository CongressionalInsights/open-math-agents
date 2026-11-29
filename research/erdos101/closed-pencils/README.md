# A connected common neighborhood closed under every selected pencil

Fix $k\ge2$ distinct projective anchors $a_1,\ldots,a_k$ in general position, meaning no three are collinear. For arbitrarily large $N$ there is a set $U$ of $N$ other points with these properties.

- $S=U\cup\{a_1,\ldots,a_k\}$ has no five collinear. For every $x\in U$ and every $i$, the line $a_i x$ contains exactly three points of $U$, including $x$, and no other anchor.
- The graph on $U$ joining points that share an anchor ray is connected. In particular all the partners stay inside the common neighborhood, even after requiring connectivity.
- For any fixed $d$, the construction can make every degree-at-most-$d$ plane curve contain at most $5\cdot 3^{k-2}(\binom{d+2}{2}-1)$ points of $U$.

This strengthens the common-neighborhood obstruction in the project discussion, which leaves open whether keeping partners and imposing connectedness force concentration. Each anchor in this construction has $N/3$ four-point lines. Every vertex of $U$ has only $k$, and the marked set has size $k$. Thus this addresses finite sampling of anchors in $\mathrm{R1.H1}$; it leaves the hypothesis of linearly many marked anchors intact. [Earlier obstruction and project discussion](https://lefttosolve.com/api/desk/board?problem=Erdos101.erdos_101.R1.H1&since=212139)

## What common-neighborhood sampling supplies

In $\mathrm{R1.H1}$, write $n=|S|$ and $m=|T|$. Through each marked $t\in T$ take its selected four-point lines. Each line gives three neighbors in $S\setminus\{t\}$, and the triples through any one $t$ are disjoint. The bipartite graph with marked anchors on the left and other positions on the right therefore has at least $3\tau nm$ edges. For $k$ independent uniform draws from $T$, the expected size of the common neighborhood is
$$
 \sum_{x\in S}\left(\frac{\deg_T(x)}{m}\right)^k \ge (3\tau)^k n.
$$
The probability that some draws coincide is at most $\binom{k}{2}/m$. The probability that distinct sampled anchors include a collinear triple is at most $2\binom{k}{3}/m$, since a fixed pair lies on a line with at most two further marked points. These bad outcomes contribute only $O_k(n/m)$ to the expectation. For fixed $k$ and $m\ge\tau n$, there are therefore $k$ anchors in general position with a common neighborhood of size at least $(3\tau)^k n-O_k(1/\tau)$.

Send the first two anchors to horizontal and vertical infinity by a projective map. At most four original points lie on their joining line and become infinite. All other sampled anchors remain finite. Each common neighbor then has three finite marks on each of its two coordinate lines and three marks apart from the anchor, including the common neighbor on each radial pencil, apart from rays meeting another removed point. For each anchor those exceptional rays number $O(1)$ because the removed set is bounded. The sampling controls which points are common neighbors. It gives no estimate on how many of a ray's other marks belong to the common neighborhood. The construction below satisfies the stronger property that all three are there for every ray.

## Building the connected neighborhood

Work in the chart in which
$a_1=[1:0:0]$ and $a_2=[0:1:0]$. Let $a_i=[A_i]$ for $3\le i\le k$, with each homogeneous vector $A_i$ normalized to have last coordinate one. The remaining anchors are finite by general position.

Take any simple connected 3-regular bipartite graph with $m$ vertices on each side. For example, join row $j$ to columns $j,j+1,j+2$ modulo $m$, for $m\ge3$. The edges with the first two offsets already connect the graph. Choose independent real variables $x_j$ for the rows and $y_\ell$ for the columns. For each edge $j\ell$ use the base point $p=(x_j,y_\ell)$, with homogeneous representative $P=(x_j,y_\ell,1)$. The base set $V$ has $3m$ points, with three points on each row or column. With a generic choice, these are its only collinear triples. In fact a triple sharing one row or column for two points and off it for the third is noncollinear. A triple with all rows and columns distinct has nonzero determinant as a polynomial in independent coordinate variables.

Choose the base coordinates also so no point lies on a line between two anchors and no base secant passes through a finite anchor. These are finitely many proper polynomial exclusions. For pairs on a single row or column require its coordinate to differ from that of the finite anchor. Pairs with both coordinates different have four independent variables and can avoid any fixed point.

Write $R=\{0,1,2\}^{k-2}$. For each $p\in V$ and $t\in R$, put a mark at
$$
 F(p,t)=\left[P+\sum_{i=3}^k\lambda_i t_i A_i\right].
$$
Choose positive generic coefficients $\lambda_i$. Every mark stays finite since its last coordinate is positive. The following determinant checks show all the required properties are simultaneous.

### Preserving distinctness and collinear triples

Distinct base points remain distinct generically by setting all coefficients to zero. When two labels have the same base point, a nonzero tag difference gives a nonzero first-order coefficient in their cross product because the base point differs from every anchor. Collisions with anchors are excluded already at zero coefficients.

The map is a restriction of a projective linear projection from the homogenized space of $(p,t)$, so preserves source collinearity. For a noncollinear source triple whose base points are noncollinear, the constant term of the projected determinant is nonzero. If the base points span a line, order them as $P,P+W,P+rW$ with $W\ne0$. For tags $s,t,u$, the coefficient of $\lambda_i$ is
$$
 ((u_i-s_i)-r(t_i-s_i))\det(P,W,A_i).
$$
Every second factor is nonzero by the base-secant exclusions. If all first factors vanish, the lifted triple was collinear, a contradiction.

If all three base points agree, put $b=t-s$ and $c=u-s$. The quadratic coefficient of $\lambda_i\lambda_j$, $i<j$, is
$$
 (b_i c_j-b_j c_i)\det(P,A_i,A_j).
$$
It follows by subtracting the first column of the determinant from the other two. By choice of $P$, the determinant factor is nonzero. Some minor of $(b,c)$ is nonzero for a noncollinear source triple. This excludes every false collinearity by finitely many polynomial conditions. No source line has four points: if a tag coordinate varies, it takes only three values, and with all tags constant a line has at most three base points.

### Which lines contain anchors

No line joining two anchors contains an output mark, by the constant term. For a finite anchor $a_i$, a pair with different base points generically avoids its pencil by the constant term. For the same base point, varying any tag $j\ne i$ makes the linear coefficient proportional to $\det(P,A_i,A_j)\ne0$, so precisely the triple varying the $i$-th tag is on the ray.

For an infinite anchor $a_h$, $h=1,2$, the constant term excludes any base pair with different positions off its row or column direction. Otherwise write the second base representative as $P+r A_h$, allowing $r=0$. The coefficient of $\lambda_i$ in the pencil determinant is $(t_i-s_i)\det(A_h,P,A_i)$, nonzero for differing tags. Equal tags with the appropriate base row or column do give the intended triple. Therefore every selected ray consists of exactly the anchor and its triple. It follows that there are exactly $kN/3$ four-point lines, and no five collinear.

Within every tag layer, the graph from the first two pencils is the line graph of the connected base bipartite graph. Varying a finite anchor's tag connects layers at each fixed base point. Hence the full common neighborhood is connected. [Lean checks of the determinant identities](PencilDeterminants.lean)

## Uniform curve cap

Put $B=\binom{d+2}{2}$. If a curve contains more than $5(B-1)$ marks in a single tag layer, their base edges have a matching of size $B$. Indeed, choosing an edge eliminates at most itself and four other edges meeting either endpoint. Fix any such $B$ labels in one tag layer with distinct rows and columns. At zero coefficients their $B$ images have independent coordinate variables. The determinant of evaluation of the $B$ monomials of degree at most $d$ is therefore a nonzero polynomial after clearing chart denominators. For example the coordinates can be specialized to the triangular grid $x,y\ge0,\ x+y\le d$ of integer pairs. That grid determines each degree-$d$ polynomial, by restricting to $y=0$, factoring out $y$ and inducting on the remaining rows. A generic choice satisfies the finitely many matching determinants, even together with every incidence exclusion above. Sum over the $3^{k-2}$ layers to get the stated cap, uniform over all curve coefficients.

An affine chart avoiding the finitely many marked projective points realizes the example in the real Euclidean plane, preserving collinearity and degree of each curve after homogenization. Returning to a Euclidean chart therefore leaves the obstruction valid for any fixed number of prescribed anchors, including finite anchors. The ratio of the degree-$d$ cap to $N$ is at most $5(\binom{d+2}{2}-1)/(3m)$ even if $k$ grows with $m$. The number of anchors can grow logarithmically in $N$ while this ratio tends to zero. In that regime the exact line count $kN/3$ is still subquadratic.

The [exact arithmetic fixture](check_fixture.py) verifies the ray partitions, connectivity and no-five condition with four anchors, 189 common neighbors and 252 four-point lines. The determinant identities were checked in Lean 4.33.1. The general construction and curve cap are paper proofs.

A separate [iteration using Green’s Problem 69](GreenIteration.md) quantifies why an unmarked extraction theorem would suffice despite the marked-target issue.
