# Four-point lines in projections of Cartesian grids

**Theorem.** Let $P$ be a set of $n\ge2$ points in a real vector space with fixed coordinates. Suppose no five are collinear and each coordinate takes at most $q\ge2$ distinct values on $P$. There is no restriction on the number of coordinates or their real values. The number $L$ of four-point lines satisfies

$$
 L\le 384 n^2\left(\frac{\log q}{\log n}\right)^2 .
$$

The same bound holds for any planar affine projection injective on $P$ that preserves noncollinearity of triples. Thus Erdős #101 holds for every sequence admitting such a representation with $\log q=o(\log n)$. For the usual two-sphere construction with side length $2^D$ in dimension $D$, this gives $O(n^2/\log n)$ for **all** its four-point lines. An unrestricted planar configuration need not come equipped with such a representation. In its given plane, every nonconstant affine functional has at least $n/4$ values as long as its fibers are lines.

There are also configurations in this class with $n^{2-o(1)}$ four-point lines for which the maximum number of points on any fixed-degree curve grows arbitrarily slowly. The [construction and quantifiers](CurveAvoidance.md) explain why an inverse theorem requiring polynomial-size curve concentration cannot use $n^{2-\varepsilon}$ as a substitute for fixed positive density.

The same estimate applies to a specified family of four-point lines in an arbitrary planar set if its points admit any injective encoding in such a grid that maps the four points of each selected line to collinear points. The encoding may introduce extra collinearities, and it can disregard every unselected line. Indeed, the proof uses only that distinct selected quadruples share at most one label and that the four encoded points of each quadruple are collinear. Thus preserving a fixed positive fraction of a hypothetical dense family with subpolynomial coordinate ranges would already suffice for a contradiction.

## A core on which quadratic evaluations have small rank

Put $\delta=L/n^2$, and assume $L>0$. Delete points incident with fewer than $L/(2n)$ remaining selected lines, discarding a line whenever any of its four points is deleted. Fewer than or equal to $L/2$ lines are lost in total. Write $s$ for the number of surviving points and $k$ for their minimum surviving line degree. Each surviving line contains six pairs unique to that line, so

$$
 s\ge\sqrt{6L},\qquad k\ge \delta n/2 .
$$

Let $V$ be the matrix evaluating all monomials of total degree at most two on the surviving points, one row per point. Write $h=\operatorname{rank}(V)$. For each surviving line choose an affine parameter and label its four distinct values $a,b,c,d$. Put $m(x,y,z)=(y-x)(z-x)(z-y)$. The four weights

$$
 (m(b,c,d),-m(a,c,d),m(a,b,d),-m(a,b,c))
$$

are all nonzero. Their dot product with the values of any quadratic in the line parameter is zero, by the alternating minors of the evaluation matrix with columns $1,t,t^2$. Every column of $V$ restricts to such a quadratic. Make a matrix $A$ with one row of these weights for every surviving line, padded by zeros at the other points. Thus $AV=0$. Each row has four nonzero entries, each column has at least $k$, and two columns share at most one row. The scalar case of the design-matrix rank theorem with parameters $(4,k,1)$ gives

$$
 h\le s-\operatorname{rank}(A)\le \frac{s}{1+k/3}\le\frac{6}{\delta}.
$$

This conclusion holds in every ambient dimension and uses no grid assumption. [Dvir, Garg, Oliveira and Solymosi, Theorem 1.4](https://arxiv.org/abs/1610.08923)

## How many grid points can have quadratic evaluation rank $h$?

For any nonempty finite set of $s$ points whose coordinates each take at most $q$ values, we claim $\log_q s\le4\sqrt h$. Order monomials by a degree-compatible monomial order. Keep a monomial if its evaluation vector is linearly independent of those of earlier monomials. The kept monomials form a finite downward-closed set $\mathcal B$. Indeed, any dependence of a skipped monomial on earlier ones can be multiplied by a monomial to give a dependence of its multiple on earlier ones. The evaluation vectors of all polynomials span the full function space on the points: for each target point multiply affine coordinate factors that vanish on the other points and are nonzero on that target, then normalize. Hence $|\mathcal B|=s$, and exactly $h$ kept monomials have degree at most two. For each coordinate the monic polynomial whose roots are its possible values vanishes on the set. Consequently every exponent in $\mathcal B$ is less than $q$.

Make a graph whose vertices are the kept variables, joining $i,j$ when $x_i x_j$ is kept. It has at most $h$ vertices and at most $h$ edges. The support of every nonconstant kept monomial is a clique by downward closure. Every subgraph has a vertex of degree at most $\sqrt{2h}$, since minimum degree $b$ would require at least $b(b+1)/2$ edges. By repeatedly removing such a vertex, order the graph so each vertex has at most $\sqrt{2h}$ later neighbors.

Charge a nonconstant monomial to its earliest variable in this order. Its exponent there has at most $q-1$ choices and each later neighbor's exponent has at most $q$ choices including zero. Thus

$$
 s\le 1+h(q-1)q^{\sqrt{2h}}
 \le (h+1) q^{1+\sqrt{2h}} .
$$

Since $\ln(1+h)\le\sqrt h$, $h\ge1$ and $q\ge2$, taking logarithms gives $\log_q s\le(1/\ln2+1+\sqrt 2)\sqrt h<4\sqrt h$.

If $L\ge n$, then $s\ge\sqrt n$. Combining the two estimates gives $\log_q n\le8\sqrt{6/\delta}$, which proves the theorem. If $L<n$, the asserted bound follows from $\ln n\le\sqrt n$ and $384(\ln 2)^2>1$.

## What this says about the remaining implication

In the original plane the quadratic evaluation matrix has only six columns. The bound $h\le6/\delta$ by itself cannot force these columns to be dependent or put a positive fraction of the points on a conic. A projection from many coordinates of small individual range gives the extra lower bound on $h$. No argument here constructs such a lift for an arbitrary dense configuration.

There is a concrete obstruction to constructing the encoding from pair counts alone. In the affine space over the field of four elements with $m$ coordinates, the $n=4^m$ points form exactly $n(n-1)/12$ affine lines of size four: each pair determines a line, and each line contains six pairs. These quadruples satisfy the same pairwise overlap rule. The proved bound shows that for any injective encoding in a real grid with $q=n^{o(1)}$, only $o(n^2)$ of them can remain collinear. An encoding for a hypothetical planar counterexample would therefore have to exploit its real realization or additional structure.

[Lean certificate](QuadraticRows.lean) for the quadratic relation, nonvanishing minors and affine coordinate products. The design-matrix theorem and the counting arguments above are paper proofs.
