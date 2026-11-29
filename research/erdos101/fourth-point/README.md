# Adding a fourth point to the lines of a cubic

**Proposition.** Mark at most $n$ real points on $y=x^3$ and at most $n$ real points off it. At most $O(n^{2-1/39})$ distinct lines contain three marked cubic points and at least one marked off-cubic point. All coordinates are arbitrary real numbers.

**Extension.** Let $S$ be a set of $n$ real planar points with no five collinear. Fix any algebraic curve $C$ of degree at most $d$. The number of four-point lines of $S$ with at least three of their four points on $C$ is $O_d(n^{2-1/39})$, uniformly in the choice of $C$. For an irreducible cubic the bound also holds without the no-five hypothesis, counting lines with at least one marked point off the cubic. The proof for general cubics and the deduction for bounded degree appear in the [geometry appendix](CubicCorrespondence.md).

The graph $y=x^3$ can already supply quadratically many three-point lines. The proposition bounds how many of those lines survive the requirement of a fourth marked point. Erdős #101 asks about all four-point lines. To finish it by this route, one would need to show, for example, that if at least $\delta n^2$ such lines occur, some curve of degree bounded in terms of $\delta$ carries at least three points on at least $c(\delta)n^2$ of them. That implication remains open here.

## The equation imposed by one off-cubic point

Write $P(a)=(a,a^3)$. For $a\ne b$, the secant through $P(a)$ and $P(b)$ has equation

$$
 y=(a^2+ab+b^2)x-ab(a+b).
$$

Its third abscissa, counted with multiplicity, is $-a-b$. Fix $p=(u,v)$ off the cubic. The secant goes through $p$ precisely when

$$
 (u-a)(u-b)(u+a+b)=u^3-v. \tag{1}
$$

Call the complex plane curve in $(a,b)$ defined by (1) $\Gamma_p$.

This cubic is irreducible over $\mathbb C$. Any factorization of a cubic would give a linear factor. Its leading linear form would have to divide $ab(a+b)$. The putative line therefore has constant $a$, constant $b$, or constant $a+b$. On each such line the left side of (1) is either a genuine quadratic or identically zero, whereas the right side is a nonzero constant. Also, no nonzero translation preserves $\Gamma_p$. Iterating one would give infinitely many collinear points of the cubic, forcing a line component.

## Secants between two sets with few differences

For finite nonempty abscissa sets $X,Y$, put $H=|X||Y|$. Suppose $|X-X|\le D|X|$ and $|Y-Y|\le D|Y|$. Let $r_p(X,Y)$ count ordered pairs in $X\times Y$ with distinct entries whose secant passes through $p$. Then

$$
 r_p(X,Y)\ll D^{4/3}H^{1/3}+D^2+1. \tag{2}
$$

Indeed, use the $H$ translated curves $\Gamma_p-s$, one for every $s\in X\times Y$, and the point set $(X-X)\times(Y-Y)$ of size $M\le D^2H$. Each original pair $e$ and shift $s$ gives the incidence of $e-s$ with $\Gamma_p-s$. This gives at least $Hr_p(X,Y)$ incidences since the translates are distinct. Two translates meet in at most nine complex points by Bézout. For two distinct grid points $z,z'$, the shifts of curves containing both belong to $(\Gamma_p-z)\cap(\Gamma_p-z')$, also of size at most nine. The planar incidence theorem for bounded-degree curves with two degrees of freedom gives $O((MH)^{2/3}+M+H)$ incidences. Dividing by $H$ gives (2). [Pach and Sharir, *On the number of incidences between points and curves*](https://doi.org/10.1017/S0963548397003192)

## Handling arbitrary abscissas

Here the argument works in any abelian group in which the three marked entries of a line satisfy $a+b+c=\kappa$ for a fixed $\kappa$, and (2) holds for the fourth points being counted. The cubic graph uses $\kappa=0$.

Let $A$ be the marked group elements, $|A|\le n$. Denote by $E(R)$ the number of ordered quadruples in $R^4$ with equal pair sums. Fix $0<\lambda\le1$. Starting with $R=A$, repeatedly remove a set $B_i$ while $E(R)>\lambda n^3$. At each removal apply Theorem 1.2 of Reiher and Schoen with $K=|R|^3/E(R)\le\lambda^{-1}$ and $\varepsilon=1/4$. It gives

$$
 |B_i|\ge\tfrac34\sqrt{E(R)/|R|}\ge\tfrac12\sqrt\lambda\,n,
 \qquad |B_i-B_i|\ll\lambda^{-4}|B_i|.
$$

Thus there are $t\le2\lambda^{-1/2}$ disjoint pieces, their total size is at most $n$, and $E(R)\le\lambda n^3$ for the final remainder. [Reiher and Schoen, *Note on the theorem of Balog, Szemerédi, and Gowers*](https://arxiv.org/abs/2308.10245)

For any counted line with two of its cubic entries in $R$, the sum of those two entries belongs to $\kappa-A$. Each distinct pair determines only one line. Writing $r_{R+R}(s)$ for the number of ordered representations of $s$, Cauchy–Schwarz bounds the number of such lines by

$$
 \sum_{s\in\kappa-A}r_{R+R}(s)\le\sqrt{|A|E(R)}\le\lambda^{1/2}n^2.
$$

Every remaining line has two entries in pieces $B_i,B_j$, possibly the same piece. Sum (2) over the at most $n$ choices of $p$ and over all ordered piece pairs. This upper bound may count a line several times. Hölder gives

$$
 \sum_{i,j}(|B_i||B_j|)^{1/3}
 =\left(\sum_i |B_i|^{1/3}\right)^2
 \le t^{4/3} n^{2/3}.
$$

Substitution of $D\ll\lambda^{-4}$ and $t\ll\lambda^{-1/2}$ bounds the total, including the remainder, by

$$
 O\!\left(\lambda^{1/2}n^2+\lambda^{-6}n^{5/3}+\lambda^{-9}n\right).
$$

Take $\lambda=n^{-2/39}$. The first two terms have exponent $77/39$, and the third has exponent $57/39$. This proves the proposition.

## Verification

The [Lean certificate](FourthPoint.lean) proves the secant determinant identity, the fourth-point equivalence and the distinct-triple sum criterion over a field. It uses Lean 4.33.1 and its standard library. The incidence estimate, energy decomposition and geometry appendix are paper proofs. The [exact arithmetic check](check_fourth_point.py) exercises the geometric counting step on rational samples.
